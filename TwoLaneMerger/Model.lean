/-
TwoLaneMerger.Model

合并器的状态机定义（与 Basic.lean 的输入定义共用同一版类型）。

每一路的状态 LaneSt：
  nextIn   下一个期望接收的序号（已接收前缀的右边界）
  nextDel  下一个可交付给输出的序号（已交付前缀的右边界）
  nextAck  已累计确认前缀的右边界，已确认 [0, nextAck)
  queue    按序缓冲的在途消息 (seq, payload)
  canceled 该路是否已取消

关键设计（对应题目“接收端卡在等一个不会来的确认”）：
取消时把 nextIn 与 nextDel 一并推进到 nextAck 之后并清空在途队列，
因此不存在任何继续等待已取消路确认的内部状态；取消是一次性、
非阻塞的，另一路的推进不依赖被取消路的任何后续事件。

状态是有界的：每路 queue 长度恒 ≤ windowCap（64），没有任何
随历史无限增长的内部表；交付历史只存在于测试端，不属于合并器。
-/

import TwoLaneMerger.Basic

namespace TwoLaneMerger

/-- 单路状态。 -/
structure LaneSt where
  nextIn   : Nat
  nextDel  : Nat
  nextAck  : Nat
  queue    : List (Nat × Nat)
  canceled : Bool
deriving DecidableEq, Repr, BEq

/-- 某一路从零开始编号的初始状态。 -/
def initLane : LaneSt :=
  ⟨0, 0, 0, [], false⟩

/-- 合并器整体状态：两路 + 输出本拍是否可用（仅 Tick 读取）。 -/
structure State where
  laneA : LaneSt
  laneB : LaneSt
deriving DecidableEq, Repr, BEq

def initState : State := ⟨initLane, initLane⟩

/-- 按路取单路状态。 -/
def State.lane (s : State) : Lane → LaneSt
  | Lane.A => s.laneA
  | Lane.B => s.laneB

/-- 更新某一路，返回整体状态。 -/
def State.setLane (s : State) (l : Lane) (l' : LaneSt) : State :=
  match l with
  | Lane.A => ⟨l', s.laneB⟩
  | Lane.B => ⟨s.laneA, l'⟩

/-- 接收一条数据。返回 (新路状态, 效果)。 -/
def onData (l : LaneSt) (lane : Lane) (seq payload : Nat) :
    LaneSt × Effect :=
  if l.canceled then
    (l, Effect.rejected ⟨lane, seq⟩ Reject.laneCanceled)
  else if seq != l.nextIn then
    (l, Effect.rejected ⟨lane, seq⟩ Reject.seqOutOfOrder)
  else if l.queue.length ≥ windowCap then
    (l, Effect.rejected ⟨lane, seq⟩ Reject.windowFull)
  else
    ( { l with
        nextIn := l.nextIn + 1
        queue  := l.queue ++ [(seq, payload)] }
    , Effect.accepted ⟨lane, seq⟩ payload )

/--
若该路队首正好是下一个待交付消息，则交付它。
返回 (新路状态, 可选效果)。纯函数，不读取输出忙闲（由 onTick 门控）。
-/
def pump (l : LaneSt) (lane : Lane) : LaneSt × Option Effect :=
  match l.queue with
  | [] => (l, none)
  | (seq, payload) :: q' =>
    ( { l with nextDel := l.nextDel + 1, queue := q' }
    , some (Effect.delivered ⟨lane, seq⟩ payload) )

/--
处理累计确认 n（确认 [0, n)）。
合法确认必须满足 nextAck < n ≤ nextDel：只能确认已经交付给输出的前缀，
且确认边界不回退、不超过已接收边界 nextIn。其余情况一律拒收且不改状态。
-/
def onAck (l : LaneSt) (lane : Lane) (n : Nat) : LaneSt × Effect :=
  if l.canceled then
    (l, Effect.rejected ⟨lane, n⟩ Reject.ackAfterCancel)
  else if n ≤ l.nextAck || l.nextDel < n then
    (l, Effect.rejected ⟨lane, n⟩ Reject.ackOutOfRange)
  else
    ( { l with nextAck := n }, Effect.acked lane n )

/--
取消某一路：保留已确认前缀（nextAck 不变），丢弃其余在途消息，
把接收/交付边界推进到已确认前缀之后，置 canceled。
已确认前缀仍然有效；此后该路不再持有任何等待确认的状态。
-/
def onCancel (l : LaneSt) (lane : Lane) : LaneSt × Effect :=
  if l.canceled then
    (l, Effect.canceled lane)
  else
    ( { l with
        canceled := true
        nextIn   := l.nextAck
        nextDel  := l.nextAck
        queue    := [] }
    , Effect.canceled lane )

/--
一拍推进。输出可用（ready = true）时，对两路各尝试交付一次，
两路相互独立、公平轮转（先 A 后 B；B 的推进不以 A 未取消为前提）。
输出忙（ready = false）时整体不交付，两路状态都保持不变。
-/
def onTick (s : State) (ready : Bool) : State × List Effect :=
  if not ready then
    (s, [])
  else
    let (la', ea) := pump s.laneA Lane.A
    let s1        := s.setLane Lane.A la'
    let (lb', eb) := pump s1.laneB Lane.B
    (s1.setLane Lane.B lb', ea.toList ++ eb.toList)

/-- 单事件状态转移：返回 (新状态, 本事件产生的全部效果)。 -/
def step (s : State) : Event → State × List Effect
  | Event.data lane seq payload =>
      let (l', e) := onData (s.lane lane) lane seq payload
      (s.setLane lane l', [e])
  | Event.ack lane n =>
      let (l', e) := onAck (s.lane lane) lane n
      (s.setLane lane l', [e])
  | Event.cancel lane =>
      let (l', e) := onCancel (s.lane lane) lane
      (s.setLane lane l', [e])
  | Event.tick ready =>
      onTick s ready

/-- 按事件列表回放：返回最终状态与全部按序效果。 -/
def run : State → List Event → State × List Effect
  | s, [] => (s, [])
  | s, e :: es =>
      let (s', efs)  := step s e
      let (s'', rest) := run s' es
      (s'', efs ++ rest)

/--
连续 k 个“输出可用”拍（每拍一个 Event.tick true）。
用于活性论证：持续接收的输出能在有界拍数内排空在途队列。
状态有界——该函数不引入任何随历史增长的内部表。
-/
def readyTicks : State → Nat → State
  | s, 0     => s
  | s, k + 1 => readyTicks (onTick s true).1 k

/-- 单路版本：连续 k 次 pump（输出持续可用时该路的演化）。 -/
def pumpN : LaneSt → Nat → LaneSt
  | l, 0     => l
  | l, k + 1 => pumpN (pump l Lane.A).1 k

/-- pump 的状态输出与 lane 参数无关（lane 只出现在效果里）。 -/
theorem pump_fst_lane_indep (l : LaneSt) (l1 l2 : Lane) :
    (pump l l1).1 = (pump l l2).1 := by
  cases h : l.queue with
  | nil => simp [pump, h]
  | cons _ _ => simp [pump, h]

/-- 一个就绪拍后，指定路的单路状态恰好等于对它做一次 pump。 -/
theorem onTick_lane_eq_pump (s : State) (lane : Lane) :
    (onTick s true).1.lane lane = (pump (s.lane lane) Lane.A).1 := by
  cases lane with
  | A => simp [onTick, State.lane, State.setLane]
  | B =>
    simp only [onTick, State.lane, State.setLane]
    exact pump_fst_lane_indep s.laneB Lane.B Lane.A

/-- 就绪拍对某一路的作用等于对该路状态做 pumpN。 -/
theorem readyTicks_lane (s : State) (lane : Lane) (k : Nat) :
    (readyTicks s k).lane lane = pumpN (s.lane lane) k := by
  induction k generalizing s with
  | zero => simp [readyTicks, pumpN, State.lane]
  | succ k ih =>
    calc (readyTicks s (k + 1)).lane lane
        = (readyTicks (onTick s true).1 k).lane lane := by simp [readyTicks]
      _ = pumpN ((onTick s true).1.lane lane) k := ih (onTick s true).1
      _ = pumpN (pump (s.lane lane) Lane.A).1 k := by
        rw [onTick_lane_eq_pump s lane]
      _ = pumpN (s.lane lane) (k + 1) := by simp [pumpN]

/-- 单路 pumpN 的队列长度：初始长度减 k（不足截断为 0）。 -/
theorem pumpN_length :
    ∀ (l : LaneSt) (k : Nat), (pumpN l k).queue.length = l.queue.length - k := by
  intro l k
  induction k generalizing l with
  | zero => simp [pumpN]
  | succ k ih =>
    calc (pumpN l (k + 1)).queue.length
        = (pumpN (pump l Lane.A).1 k).queue.length := by rfl
      _ = (pump l Lane.A).1.queue.length - k := ih (pump l Lane.A).1
      _ = l.queue.length - (k + 1) := by
        cases h : l.queue with
        | nil => simp [pump, h]
        | cons _ _ => simp [pump, h, List.length_cons] <;> omega

/-- 两条路互不相同（用于同号消息用路号区分的论证）。 -/
theorem Lane.other_ne : ∀ (l1 l2 : Lane), l1 ≠ l2 →
    (l1 = Lane.A ∧ l2 = Lane.B) ∨ (l1 = Lane.B ∧ l2 = Lane.A)
  | Lane.A, Lane.B, _ => Or.inl ⟨rfl, rfl⟩
  | Lane.B, Lane.A, _ => Or.inr ⟨rfl, rfl⟩
  | Lane.A, Lane.A, h => False.elim (h rfl)
  | Lane.B, Lane.B, h => False.elim (h rfl)

/-- 不同路的两个消息标识即使序号相同也不相等（路号区分）。 -/
theorem MsgId.distinct_lane (l1 l2 : Lane) (h : l1 ≠ l2) (n m : Nat) :
    (⟨l1, n⟩ : MsgId) ≠ ⟨l2, m⟩ := by
  intro heq
  exact h (congrArg MsgId.lane heq)

/-! ### 不变量（命题版与可执行 Bool 版，二者等价，检验复用同一状态定义） -/

/--
单路不变量：
  (1) 已确认 ⊆ 已交付 ⊆ 已接收；
  (2) 队列序号恰好是 [nextDel, nextIn) 这一段，保证同路严格按序、
      且队列中永远不包含已确认（已确认前缀）的序号；
  (3) 在途有界：队列长度 ≤ 64；
  (4) 取消后内部不再留有等待确认的在途消息。
-/
def laneInv (l : LaneSt) : Prop :=
  l.nextAck ≤ l.nextDel ∧
  l.nextDel ≤ l.nextIn ∧
  l.queue.length = l.nextIn - l.nextDel ∧
  l.queue.map Prod.fst = List.range' l.nextDel (l.nextIn - l.nextDel) ∧
  l.queue.length ≤ windowCap ∧
  (l.canceled → l.nextIn = l.nextAck ∧ l.nextDel = l.nextAck ∧ l.queue = [])

/-- laneInv 的可执行 Bool 版本（Checks 中对每个前缀直接求值）。 -/
def laneInvB (l : LaneSt) : Bool :=
  (l.nextAck ≤ l.nextDel) &&
  (l.nextDel ≤ l.nextIn) &&
  (l.queue.length == l.nextIn - l.nextDel) &&
  (l.queue.map Prod.fst == List.range' l.nextDel (l.nextIn - l.nextDel)) &&
  (l.queue.length ≤ windowCap) &&
  (!l.canceled || (l.nextIn == l.nextAck && l.nextDel == l.nextAck && l.queue == []))

/-- 整体状态不变量：两路各自满足单路不变量。 -/
def stateInv (s : State) : Prop :=
  laneInv s.laneA ∧ laneInv s.laneB

/-- 可执行的整体状态不变量。 -/
def stateInvB (s : State) : Bool :=
  laneInvB s.laneA && laneInvB s.laneB

/-- 从初始状态回放任意事件流，每一步都满足状态不变量（命题版）。 -/
def traceInv (es : List Event) : Prop :=
  stateInv (run initState es).1

/-- 可执行的回放不变量：对最终状态求值（前缀版见 Checks.prefixesOK）。 -/
def traceInvB (es : List Event) : Bool :=
  stateInvB (run initState es).1

end TwoLaneMerger
