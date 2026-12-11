/-
TwoLaneMerger.Checks

可执行回放检查（`lake exe checks`）。

本文件不重新定义任何输入类型或转移规则：事件 Event、效果 Effect、
状态 State、转移 step/run、不变量 stateInvB 全部来自 Basic / Model，
与 Proofs.lean 中的形式化证明共用同一份模型定义。

回放脚本（两路各自从 0 开始编号）：
  1. A 路收 8 条数据并全部交付，累计确认前缀 [0,5)，再取消 A；
  2. B 路恰好填满 64 条在途，第 65 条被 windowFull 拒收；
  3. 输出连续 3 拍忙（tick false）：不交付、状态不变；
  4. 输出恢复，先抽走 10 条，再把同拍的“取消 A”与“B 路数据 64”
     按两种调度次序各重放一遍，比较两路终态是否完全一致；
  5. 持续 64 个就绪拍后排空 B 路并继续接收（健康路不被阻断）；
  6. 向已取消的 A 路送迟到确认与迟到数据，均被拒收且状态不变；
  7. 同序号的 A/B 消息标识因路号不同而永不相等；
  8. 每个事件前缀都用 stateInvB 求值（含在途 ≤ 64 的有界性）。
-/

import TwoLaneMerger.Proofs

namespace TwoLaneMerger

/-! ### 通用可执行辅助函数 -/

/-- 回放过程中每一步之前的状态（含初始状态），用于逐前缀检查。 -/
def scanStates : State → List Event → List State
  | s, []       => [s]
  | s, e :: es  => s :: scanStates (step s e).1 es

/-- 事件流的每个前缀（含初始态）都满足可执行状态不变量。 -/
def prefixesOK (es : List Event) : Bool :=
  (scanStates initState es).all stateInvB

/-- 显式有界性：每个前缀上两路队列长度都不超过 windowCap（64）。 -/
def statesBounded (es : List Event) : Bool :=
  (scanStates initState es).all fun s =>
    s.laneA.queue.length ≤ windowCap && s.laneB.queue.length ≤ windowCap

/-- 列表无重复元素（用于“任何消息至多交付一次”）。 -/
def noDup [BEq α] : List α → Bool
  | []      => true
  | x :: xs => !xs.contains x && noDup xs

/-- 效果列表中某条 MsgId 的交付记录（按出现顺序）。 -/
def deliveredIds : List Effect → List MsgId
  | Effect.delivered id _ :: rest => id :: deliveredIds rest
  | _ :: rest                     => deliveredIds rest
  | []                            => []

/-- 指定路被交付过的全部序号（按交付顺序）。 -/
def deliveredSeqs (lane : Lane) : List Effect → List Nat
  | Effect.delivered id _ :: rest =>
      if id.lane == lane then
        id.seq :: deliveredSeqs lane rest
      else deliveredSeqs lane rest
  | _ :: rest => deliveredSeqs lane rest
  | []        => []

/-- 生成某一路上序号 [start, start+count) 的 count 条数据事件。 -/
def dataN (lane : Lane) (start count payloadBase : Nat) : List Event :=
  (List.range count).map fun i =>
    Event.data lane (start + i) (payloadBase + i)

/-! ### 回放脚本的各阶段 -/

/-- A 路：8 条数据 → 8 个就绪拍交付 → 累计确认 [0,5)。 -/
def aPhase : List Event :=
  dataN Lane.A 0 8 100 ++
  List.replicate 8 (Event.tick true) ++
  [Event.ack Lane.A 5]

/-- B 路恰好填满 64 条在途。 -/
def bFill : List Event := dataN Lane.B 0 64 200

/-- 第 65 条：窗口已满，应被拒收。 -/
def bFull : List Event := [Event.data Lane.B 64 264]

/-- 输出连续 3 拍忙。 -/
def busy3 : List Event := List.replicate 3 (Event.tick false)

/-- 输出恢复后的 10 个就绪拍：B 路先抽走 10 条。 -/
def drain10 : List Event := List.replicate 10 (Event.tick true)

/-- 同拍事件，次序一：先取消 A，再收 B 的第 65 条（此时 B 已有空位）。 -/
def sameCycle1 : List Event :=
  [Event.cancel Lane.A, Event.data Lane.B 64 264]

/-- 同拍事件，次序二：先收 B 的数据，再取消 A。 -/
def sameCycle2 : List Event :=
  [Event.data Lane.B 64 264, Event.cancel Lane.A]

/-- 输出持续接收：64 个就绪拍，足以排空任意满窗。 -/
def recover64 : List Event := List.replicate windowCap (Event.tick true)

/-- 排空后 B 路继续接收下一条（健康路持续前进）。 -/
def bAdvance : List Event := [Event.data Lane.B 65 265]

/-- 针对已取消 A 路的迟到确认与迟到数据。 -/
def lateToA : List Event :=
  [Event.ack Lane.A 6, Event.data Lane.A 9 999]

/-- 两种次序共用的前缀与后缀。 -/
def commonPrefix : List Event :=
  aPhase ++ bFill ++ bFull ++ busy3 ++ drain10

def commonSuffix : List Event :=
  recover64 ++ bAdvance ++ lateToA

def order1 : List Event := commonPrefix ++ sameCycle1 ++ commonSuffix
def order2 : List Event := commonPrefix ++ sameCycle2 ++ commonSuffix

/-! ### 全部布尔检查 -/

def checkResults : List (String × Bool) :=
  -- 两种次序各自回放
  let r1 := run initState order1
  let r2 := run initState order2
  let s1 := r1.1
  let s2 := r2.1
  let efs1 := r1.2
  -- 输出忙之前的状态（B 恰好满窗 64）
  let sBeforeBusy := (run initState (aPhase ++ bFill ++ bFull)).1
  let busyRun := run sBeforeBusy busy3
  -- 迟到事件之前的状态
  let preLateEvents := commonPrefix ++ sameCycle1 ++ recover64 ++ bAdvance
  let sBeforeLate := (run initState preLateEvents).1
  let lateRun := run sBeforeLate lateToA
  -- 满窗状态下持续 64 个就绪拍（有界活性的可执行实例）
  let sFull := (run initState (aPhase ++ bFill)).1
  let sDrained := readyTicks sFull windowCap
  [
    ("两种次序的每个前缀都满足 stateInvB（含窗口 ≤ 64）",
      prefixesOK order1 && prefixesOK order2),
    ("两个回放全程状态有界：队列长度恒 ≤ 64，无无限历史",
      statesBounded order1 && statesBounded order2),
    ("两种调度次序终态完全一致（同拍事件可交换）",
      s1 == s2),
    ("B 路填满后第 65 条被 windowFull 拒收",
      efs1.contains (Effect.rejected ⟨Lane.B, 64⟩ Reject.windowFull)),
    ("输出忙的 3 拍不产生任何交付且状态逐字段不变",
      busyRun.2 == [] && busyRun.1 == sBeforeBusy),
    ("忙期间 B 路在途仍为恰好 64 条（不丢不增）",
      busyRun.1.laneB.queue.length == 64),
    ("A 路取消后：canceled=true，已确认前缀 nextAck=5 保留",
      s1.laneA.canceled == true && s1.laneA.nextAck == 5),
    ("A 路取消后边界收到 nextAck 且队列为空，不再死等确认",
      s1.laneA.nextIn == 5 && s1.laneA.nextDel == 5 &&
        s1.laneA.queue == []),
    ("健康 B 路持续前进：nextIn=66、nextDel=65，未被 A 的取消阻断",
      s1.laneB.nextIn == 66 && s1.laneB.nextDel == 65 &&
        s1.laneB.canceled == false),
    ("B 路最终只剩最新 1 条在途，状态始终有界",
      s1.laneB.queue.length == 1),
    ("满窗 B 路在 64 个就绪拍内排空（有界活性可执行实例）",
      sDrained.laneB.queue == []),
    ("任何 MsgId 至多交付一次（全局无重复交付）",
      noDup (deliveredIds efs1)),
    ("A 路交付序号恰为 [0,8)，已确认前缀绝不重发、取消后无追加交付",
      deliveredSeqs Lane.A efs1 == List.range' 0 8),
    ("B 路交付序号恰为 [0,65)，同路严格按序",
      deliveredSeqs Lane.B efs1 == List.range' 0 65),
    ("同序号 0 的 A/B 数据都被接收，且消息标识因路号不同而不等",
      efs1.contains (Effect.accepted ⟨Lane.A, 0⟩ 100) &&
      efs1.contains (Effect.accepted ⟨Lane.B, 0⟩ 200) &&
      (MsgId.mk Lane.A 0 != MsgId.mk Lane.B 0)),
    ("A 路前缀累计确认产生 acked A 5 效果",
      efs1.contains (Effect.acked Lane.A 5)),
    ("迟到确认被 ackAfterCancel 拒收",
      lateRun.2.contains (Effect.rejected ⟨Lane.A, 6⟩ Reject.ackAfterCancel)),
    ("取消路上的迟到数据被 laneCanceled 拒收",
      lateRun.2.contains (Effect.rejected ⟨Lane.A, 9⟩ Reject.laneCanceled)),
    ("迟到事件完全不改变状态（拒收无副作用）",
      lateRun.1 == sBeforeLate)
  ]

end TwoLaneMerger

/-- 可执行入口必须位于顶层（命名空间内的 main 不会被链接器识别）。 -/
def main : IO UInt32 := do
  let results := TwoLaneMerger.checkResults
  for (name, ok) in results do
    IO.println s!"[{if ok then "PASS" else "FAIL"}] {name}"
  let failed := results.filter (!·.2)
  IO.println ""
  IO.println s!"{results.length - failed.length}/{results.length} checks passed"
  if failed.isEmpty then
    IO.println "ALL CHECKS PASSED"
    pure 0
  else
    IO.println "SOME CHECKS FAILED"
    pure 1
