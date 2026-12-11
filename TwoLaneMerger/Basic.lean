/-
TwoLaneMerger.Basic

共享输入定义：本文件中的事件 / 效果 / 状态类型同时被
  * 形式化证明（TwoLaneMerger.Proofs）
  * 可执行回放检查（TwoLaneMerger.Checks）
使用，不允许为检验单独再写一份“可执行版”输入模型。

模型背景
========
一个合并器接收两条独立路（Lane.A / Lane.B）上的可靠交付数据流，
每一路各自从 0 开始编号；合并器按“同路有序”的规则把消息交给
唯一的下游输出，消费者忙时输出暂不可用。每路最多允许 64 条
在途（已收但尚未累计确认）。某一路可以被取消；取消后：
  * 该路已确认前缀仍然有效（不回退、不重发）；
  * 未确认的在途消息被丢弃，等待该路确认的合并器状态被一并解除，
    因此接收端不会再“死等”一个永远不会到达的确认；
  * 另一路完全不受影响，在输出持续可用时继续前进。
-/

namespace TwoLaneMerger

/-- 两条独立编号域的路。同序号消息用路号区分，不会碰撞。 -/
inductive Lane where
  | A : Lane
  | B : Lane
deriving DecidableEq, Repr, BEq

/-- 全局每路在途窗口上限：64 条。 -/
def windowCap : Nat := 64

/-- 带路号的消息标识：序号在各自路内独立编号。 -/
structure MsgId where
  lane : Lane
  seq  : Nat
deriving DecidableEq, Repr, BEq

/--
合并器的输入事件（按拍到达的调度流）。
  Data   : 某路送来一条序号为 seq 的数据（seq 必须等于该路下一个期望号）
  Ack    : 某路对 [0, n) 前缀的累计确认
  Cancel : 取消某一路
  Tick   : 一拍推进；ready 表示这一拍输出是否能接收
-/
inductive Event where
  | data   (lane : Lane) (seq : Nat) (payload : Nat) : Event
  | ack    (lane : Lane) (n : Nat)                     : Event
  | cancel (lane : Lane)                               : Event
  | tick   (ready : Bool)                              : Event
deriving Repr

/-- 输入被拒收的原因，仅用于可观察效果，不改变状态。 -/
inductive Reject where
  | laneCanceled      : Reject
  | seqOutOfOrder     : Reject
  | windowFull        : Reject
  | ackAfterCancel    : Reject
  | ackOutOfRange     : Reject
deriving DecidableEq, Repr, BEq

/-- 合并器对单个事件产生的可观察效果。 -/
inductive Effect where
  | accepted     (id : MsgId) (payload : Nat) : Effect
  | rejected     (id : MsgId) (why : Reject)  : Effect
  | delivered    (id : MsgId) (payload : Nat) : Effect
  | acked        (lane : Lane) (n : Nat)      : Effect
  | canceled     (lane : Lane)                : Effect
deriving DecidableEq, Repr, BEq

end TwoLaneMerger
