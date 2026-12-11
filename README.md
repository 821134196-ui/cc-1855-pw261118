# TwoLaneMerger —— 双路可靠交付合并器的 Lean 4 形式化

一个仅依赖 Lean 4 核心库（无 mathlib、无第三方包）的形式化项目：建模两条
独立编号的可靠交付路（A/B）如何合并到唯一、可能忙闲交替的下游输出，
处理数据、累计确认与取消，并证明取消不阻断健康路、已确认前缀绝不重发、
内部状态始终有界（每路在途 ≤ 64）。

## 1. 模型设计（证明与可执行检查共用同一份定义）

所有输入/状态/转移只定义一次，证明（`Proofs.lean`）与可执行回放
（`Checks.lean`）都直接引用，不存在第二套“可执行版”模型。

| 文件 | 内容 |
| --- | --- |
| `TwoLaneMerger/Basic.lean` | 共享输入定义：`Lane`、`MsgId`、`Event`、`Reject`、`Effect`、`windowCap = 64` |
| `TwoLaneMerger/Model.lean` | 状态机：`LaneSt`/`State`、`onData`/`pump`/`onAck`/`onCancel`/`onTick`/`step`/`run`，命题版与 Bool 版不变量，活性原语 `readyTicks`/`pumpN` |
| `TwoLaneMerger/Proofs.lean` | 全部定理（核心库 tactic：`omega`/`simp`/`cases`/`obtain`/`calc`） |
| `TwoLaneMerger/Checks.lean` | 可执行回放程序（`checks`），19 项布尔检查 |

### 单路状态 `LaneSt`

- `nextIn`：下一个期望接收序号（已接收前缀右边界）
- `nextDel`：下一个待交付序号（已交付前缀右边界）
- `nextAck`：累计确认边界，已确认 `[0, nextAck)`
- `queue`：按序缓冲的在途 `(seq, payload)`，其序号恒为区间 `[nextDel, nextIn)`
- `canceled`：是否已取消

### 关键语义

1. **窗口有界**：`queue.length ≥ 64` 时新数据以 `windowFull` 拒收；不变量
   `laneInv` 保证每路队列长度恒 ≤ 64，状态中没有任何随历史增长的表。
2. **累计确认只认已交付前缀**：合法确认满足 `nextAck < n ≤ nextDel`，
   否则以 `ackOutOfRange` 拒收且状态不变。
3. **取消即解除所有等待**：首次取消时把 `nextIn`、`nextDel` 一并推进到
   `nextAck` 并清空队列，`nextAck` 保持不变——已确认前缀仍然有效
   （不回退、不重发），未确认在途全部丢弃。取消后该路不再持有任何
   “等待确认”的内部状态，因此接收端不可能死等一个永远不会到达的确认；
   另一路逐字段不变，继续独立推进。
4. **输出忙闲**：`tick false` 时整体不交付、状态不变；`tick true` 时
   公平轮转，对 A、B 各尝试交付一次。

## 2. 证明主线（`Proofs.lean`）

1. **不变量等价**：`laneInv_iff_b`、`stateInv_iff_b`——命题版不变量与
   可执行 Bool 版逐分量等价，检查程序求值的就是被证明的那个不变量。
2. **保持性**：`onData_preserves`、`pump_preserves`、`onAck_preserves`、
   `onCancel_preserves`、`step_preserves`、`run_preserves`——任意事件流
   的任意前缀都落在不变量内（`traceInv_holds` / `traceInvB_holds`）。
3. **已确认前缀不重发**：
   - `pump_seq_not_acked`：每次交付的序号 ≥ `nextAck`；
   - `queue_seqs_ge_ack`：队列序号恒在确认边界之后；
   - `nextAck_mono_step`：确认边界在任何转移下单调不减。
4. **取消隔离与两种调度次序**：`cancel_leaves_other`（取消只写本路）、
   `cancel_commutes_other`（同拍“取消 l1”与“l2 事件”在两种次序下对 l2
   的终态完全一致）、`cancel_clears_pending`。
5. **有界活性**：`pumpN_length` 与 `readyTicks_lane` 把状态级就绪拍桥接到
   单路排空公式 `length' = length - k`；`liveness_drains_in_cap` 证明
   持续 64 个就绪拍后任意满窗必然排空。活性不依赖无限期停摆健康路，
   也不积累无限历史——状态只有定长窗口。
6. **迟到事件与同号区分**：`late_ack_ignored`、`late_data_ignored`
   （拒收且状态不变）、`same_seq_distinct_lane`（`MsgId(A,n) ≠ MsgId(B,n)`，
   同序号由路号区分）。

## 3. 可执行回放（`Checks.lean`，`lake exe checks`）

回放脚本严格按题目场景构造，两路均从 0 编号：

1. A 路收 8 条、全部交付、累计确认 `[0,5)` 后取消 A；
2. B 路恰好填满 64 条，第 65 条被 `windowFull` 拒收；
3. 输出连续 3 拍忙：无效果、状态逐字段不变、在途仍为 64；
4. 输出恢复抽走 10 条后，把同拍的“取消 A”与“B 路数据 64”按
   **两种调度次序**各重放一遍，断言两路终态完全一致；
5. 持续 64 个就绪拍排空 B 路并继续接收第 66 条（健康路前进）；
6. 向已取消的 A 路送迟到确认（`ackAfterCancel`）与迟到数据
   （`laneCanceled`），均拒收且状态不变；
7. 同序号 0 的 A/B 消息标识不等（路号区分）；
8. 每个事件前缀都用 `stateInvB` 求值，并显式检查队列长度恒 ≤ 64。

当前实际运行结果：**19/19 checks passed**。

## 4. 验证命令

### Windows（PowerShell 或 cmd）

先安装 elan（Lean 版本管理器）。在 PowerShell 中执行：

```powershell
# 安装 elan（按提示完成；会自动加入 PATH，重开终端后生效）
curl -O --location https://raw.githubusercontent.com/leanprover/elan/master/elan-init.ps1
powershell -ExecutionPolicy Bypass -File elan-init.ps1
```

或使用官方 Windows 安装器 `elan-x86_64-pc-windows-msvc.exe`
（https://github.com/leanprover/elan/releases ）。安装后在项目根目录
（含 `lean-toolchain` 的目录，内容固定为 `4.19.0`，elan 会自动选用
对应工具链）执行：

```powershell
lake build
lake exe checks
```

预期：构建无错误；检查程序打印 19 行 `[PASS] ...`，末行
`ALL CHECKS PASSED`，退出码 0。

### Linux / macOS

```bash
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh
lake build
lake exe checks
```

本仓库已在 Lean 4.19.0 / Lake 5.0.0 环境下实际验证：
`lake build` 成功（无错误、无警告），`lake exe checks` 输出
`19/19 checks passed`、退出码 0。

## 5. 目录约定

- `lakefile.toml`：库 `TwoLaneMerger` + 可执行目标 `checks`；
- `lean-toolchain`：固定 `4.19.0`；
- `.lake/` 为构建产物，已在 `.gitignore` 中忽略；
  `lake-manifest.json` 作为锁定文件保留（本项目无外部依赖）。
