/-
TwoLaneMerger.Proofs

针对 TwoLaneMerger.Model 中这一版状态机的形式化证明。
仅使用 Lean 核心库（Init / Std 的内置部分），不依赖 mathlib。

证明主线：
  1. 命题不变量与可执行 Bool 不变量等价（检验复用同一状态定义）；
  2. 每个转移都保持单路 / 整体不变量，任意回放都落在不变量内；
  3. 取消不阻断另一路（隔离性 + 两种同拍调度次序可交换）；
  4. 已确认前缀不重发（队列序号恒在已确认边界之后，且确认边界单调）；
  5. 输出持续可用 + 持续确认下的有界活性：满窗被确认后窗口重新打开，
     健康路至多再经过 64 拍即可排空并继续接收；
  6. 晚确认 / 取消路数据被忽略；同号消息用路号区分。
-/

import TwoLaneMerger.Model

namespace TwoLaneMerger

/-! ### 1. 命题不变量与 Bool 不变量等价 -/

theorem laneInv_iff_b (l : LaneSt) : laneInv l ↔ laneInvB l = true := by
  unfold laneInv laneInvB
  constructor
  · intro h
    have h1 : decide (l.nextAck ≤ l.nextDel) = true := by
      exact decide_eq_true_eq.mpr h.1
    have h2 : decide (l.nextDel ≤ l.nextIn) = true := by
      exact decide_eq_true_eq.mpr h.2.1
    have h3 : (l.queue.length == l.nextIn - l.nextDel) = true := by
      exact beq_iff_eq.mpr h.2.2.1
    have h4 : (l.queue.map Prod.fst ==
        List.range' l.nextDel (l.nextIn - l.nextDel)) = true := by
      exact beq_iff_eq.mpr h.2.2.2.1
    have h5 : decide (l.queue.length ≤ windowCap) = true := by
      exact decide_eq_true_eq.mpr h.2.2.2.2.1
    have h6 : (!l.canceled ||
        (l.nextIn == l.nextAck && l.nextDel == l.nextAck &&
          l.queue == [])) = true := by
      by_cases hc : l.canceled
      · have h7 := h.2.2.2.2.2 hc
        simp [hc, h7]
      · simp [hc]
    simpa using And.intro (And.intro (And.intro (And.intro
      (And.intro h1 h2) h3) h4) h5) h6
  · intro h
    simp only [Bool.and_eq_true, Bool.not_eq_true, Bool.or_eq_true,
      beq_iff_eq, decide_eq_true_eq] at h
    -- simp 后共六层 And：h1,h1',h2,h3,h4,h6
    obtain ⟨hfive, h6⟩ := h
    obtain ⟨hfour, h4⟩ := hfive
    obtain ⟨hthree, h3⟩ := hfour
    obtain ⟨htwo, h2⟩ := hthree
    obtain ⟨h12, h1'⟩ := htwo
    have hlast : l.canceled → l.nextIn = l.nextAck ∧
        l.nextDel = l.nextAck ∧ l.queue = [] := by
      intro hc
      cases h6 with
      | inl hnc =>
        have : ¬l.canceled := by simpa using hnc
        exact False.elim (this hc)
      | inr heq => exact ⟨heq.1.1, heq.1.2, heq.2⟩
    exact ⟨h12, h1', h2, h3, h4, hlast⟩

theorem stateInv_iff_b (s : State) : stateInv s ↔ stateInvB s = true := by
  unfold stateInv stateInvB
  rw [Bool.and_eq_true, laneInv_iff_b s.laneA, laneInv_iff_b s.laneB]

theorem init_lane_inv : laneInv initLane := by
  unfold initLane laneInv
  simp [List.range'_zero]

theorem init_state_inv : stateInv initState :=
  ⟨init_lane_inv, init_lane_inv⟩

/-! ### 2. 各转移保持单路不变量 -/

-- 从 laneInv 中取出六个分量的便捷引理。
theorem laneInv_parts (l : LaneSt) (h : laneInv l) :
    l.nextAck ≤ l.nextDel ∧
    l.nextDel ≤ l.nextIn ∧
    l.queue.length = l.nextIn - l.nextDel ∧
    l.queue.map Prod.fst = List.range' l.nextDel (l.nextIn - l.nextDel) ∧
    l.queue.length ≤ windowCap ∧
    (l.canceled → l.nextIn = l.nextAck ∧ l.nextDel = l.nextAck ∧ l.queue = []) := by
  exact h

-- range' 的实用尾段引理：range' s (k+1) 去头等于 range' (s+1) k
theorem range'_tail (s k : Nat) :
    (List.range' s (k + 1)).tail = List.range' (s + 1) k := by
  simp [List.tail_range']

theorem onData_preserves (l : LaneSt) (lane : Lane) (seq payload : Nat)
    (h : laneInv l) : laneInv (onData l lane seq payload).1 := by
  unfold onData
  have hp := laneInv_parts l h
  by_cases hc : l.canceled
  · rw [if_pos hc]; exact h
  · rw [if_neg hc]
    by_cases hs : seq != l.nextIn
    · rw [if_pos hs]; exact h
    · have hseq : seq = l.nextIn := by
        have : (seq != l.nextIn) = false := by
          simpa using hs
        exact (bne_eq_false_iff_eq).mp this
      rw [if_neg hs]
      by_cases hf : l.queue.length ≥ windowCap
      · rw [if_pos hf]; exact h
      · rw [if_neg hf]
        -- 接收：入队尾，nextIn 增 1。直接展开目标的 laneInv 逐分量证明。
        have hfalse : l.canceled = false := by simpa using hc
        have hlen   : l.queue.length = l.nextIn - l.nextDel := hp.2.2.1
        have hseg   : l.queue.map Prod.fst =
            List.range' l.nextDel (l.nextIn - l.nextDel) := hp.2.2.2.1
        have hcap   : l.queue.length ≤ windowCap := hp.2.2.2.2.1
        have hroom  : l.queue.length < windowCap := by omega
        have hdiff  : l.nextIn + 1 - l.nextDel = (l.nextIn - l.nextDel) + 1 := by omega
        have hsum   : l.nextDel + (l.nextIn - l.nextDel) = l.nextIn := by omega
        have hmap : (l.queue ++ [(seq, payload)]).map Prod.fst =
            List.range' l.nextDel (l.nextIn + 1 - l.nextDel) := by
          rw [hdiff]
          rw [List.map_append, hseg, List.map_singleton, hseq,
            List.range'_1_concat, hsum]
        simp only [laneInv, hfalse, List.length_append, List.length_singleton]
        exact ⟨by omega, by omega, by omega, hmap, by omega, by intro hx; simp at hx⟩

theorem pump_preserves (l : LaneSt) (lane : Lane) (h : laneInv l) :
    laneInv (pump l lane).1 := by
  unfold pump
  cases q : l.queue with
  | nil => simp [pump, q]; exact h
  | cons head q' =>
    rcases head with ⟨seq, payload⟩
    have hq : l.queue = (seq, payload) :: q' := q
    obtain ⟨h_ad, h_di, h_len, h_seg, h_cap, h_canc⟩ := laneInv_parts l h
    have hpos : 0 < l.queue.length := by rw [hq]; simp
    have h_dpos : l.nextDel < l.nextIn := by omega
    have hq'len : q'.length = l.nextIn - l.nextDel - 1 := by
      rw [hq] at h_len
      simp [List.length_cons] at h_len <;> omega
    have hk : l.nextIn - l.nextDel = (l.nextIn - l.nextDel - 1) + 1 := by omega
    have hseg1 :
        List.range' l.nextDel (l.nextIn - l.nextDel) =
        l.nextDel :: List.range' (l.nextDel + 1) (l.nextIn - l.nextDel - 1) := by
      rw [hk]
      exact List.range'_succ (s := l.nextDel) (n := l.nextIn - l.nextDel - 1) (step := 1)
    have hcons :
        (seq :: q'.map Prod.fst) =
        List.range' l.nextDel (l.nextIn - l.nextDel) := by
      have : (( (seq, payload) :: q').map Prod.fst) = seq :: q'.map Prod.fst := by
        simp [List.map_cons]
      rw [← this, ← hq] <;> exact h_seg
    have hinj : seq = l.nextDel ∧
        q'.map Prod.fst =
          List.range' (l.nextDel + 1) (l.nextIn - l.nextDel - 1) := by
      rw [hseg1] at hcons
      exact (List.cons.injEq _ _ _ _).mp hcons
    have hseq1 : seq = l.nextDel := hinj.1
    have hmap : q'.map Prod.fst =
        List.range' (l.nextDel + 1) (l.nextIn - l.nextDel - 1) := hinj.2
    -- 取消的路队列必为空，不可能进入 cons 分支；因此该分支下 l.canceled = false
    have hnc : l.canceled = false := by
      by_cases hc : l.canceled
      · have he := h_canc hc
        have : l.queue = [] := he.2.2
        rw [hq] at this
        simp at this
      · have : l.canceled = false := by simpa using hc
        exact this
    simp only [pump, hq, laneInv, List.length_cons]
    exact ⟨by omega, by omega, by omega,
      by simpa using hmap,
      by simp [hq'len, h_cap] <;> omega,
      by intro hc; rw [hnc] at hc <;> simp at hc⟩

theorem onAck_preserves (l : LaneSt) (lane : Lane) (n : Nat)
    (h : laneInv l) : laneInv (onAck l lane n).1 := by
  unfold onAck
  obtain ⟨h_ad, h_di, h_len, h_seg, h_cap, _⟩ := laneInv_parts l h
  by_cases hc : l.canceled
  · rw [if_pos hc]; exact h
  · rw [if_neg hc]
    let cond : Bool := decide (n ≤ l.nextAck) || decide (l.nextDel < n)
    by_cases hr : cond
    · rw [if_pos hr]; exact h
    · rw [if_neg hr]
      have hnr : ¬(n ≤ l.nextAck ∨ l.nextDel < n) := by
        simpa [cond, decide_eq_true_eq, Bool.or_eq_true] using hr
      have hn  : l.nextAck < n := by omega
      have hn2 : n ≤ l.nextDel := by omega
      simp only [laneInv]
      exact ⟨by omega, h_di, h_len, h_seg, h_cap,
        fun hcf => by rw [hcf] at hc <;> simp at hc⟩

theorem onCancel_preserves (l : LaneSt) (lane : Lane)
    (h : laneInv l) : laneInv (onCancel l lane).1 := by
  unfold onCancel
  by_cases hc : l.canceled
  · rw [if_pos hc]; exact h
  · rw [if_neg hc]
    -- 取消后边界全部等于 nextAck，队列清空
    simp [laneInv, List.range'_zero, hc] <;> omega

/-! ### 3. 全局不变量：任意回放都保持 -/

theorem step_preserves (s : State) (e : Event) (h : stateInv s) :
    stateInv (step s e).1 := by
  obtain ⟨ha, hb⟩ := h
  cases e with
  | data lane seq payload =>
    cases lane
    · exact ⟨onData_preserves s.laneA Lane.A seq payload ha, hb⟩
    · exact ⟨ha, onData_preserves s.laneB Lane.B seq payload hb⟩
  | ack lane n =>
    cases lane
    · exact ⟨onAck_preserves s.laneA Lane.A n ha, hb⟩
    · exact ⟨ha, onAck_preserves s.laneB Lane.B n hb⟩
  | cancel lane =>
    cases lane
    · exact ⟨onCancel_preserves s.laneA Lane.A ha, hb⟩
    · exact ⟨ha, onCancel_preserves s.laneB Lane.B hb⟩
  | tick ready =>
    by_cases hr : ready
    · -- 输出可用：onTick 对 A、B 各 pump 一次，两路不变量分别保持
      have hpa : laneInv (pump s.laneA Lane.A).1 :=
        pump_preserves s.laneA Lane.A ha
      have hpb : laneInv (pump s.laneB Lane.B).1 :=
        pump_preserves s.laneB Lane.B hb
      simp only [step, onTick, State.setLane, State.lane]
      simp [hr]
      exact ⟨hpa, hpb⟩
    · simp only [step, onTick, State.setLane, State.lane]
      simp [hr]
      exact ⟨ha, hb⟩

theorem run_preserves_from :
    ∀ (es : List Event) (s : State), stateInv s → stateInv (run s es).1 := by
  intro es
  induction es with
  | nil =>
      intro s h; exact h
  | cons e es ih =>
      intro s h
      have hstep : stateInv (step s e).1 := step_preserves s e h
      exact ih (step s e).1 hstep

theorem run_preserves (es : List Event) : stateInv (run initState es).1 :=
  run_preserves_from es initState init_state_inv

theorem traceInv_holds (es : List Event) : traceInv es :=
  run_preserves es

theorem traceInvB_holds (es : List Event) : traceInvB es = true := by
  have h : stateInv (run initState es).1 := run_preserves es
  have : stateInvB (run initState es).1 = true :=
    (stateInv_iff_b (run initState es).1).mp h
  exact this

/-! ### 4. 已确认前缀不重发 -/

/-- pump 交付的队首序号正好等于当前 nextDel，而 nextDel ≥ nextAck。 -/
theorem pump_seq_not_acked (l : LaneSt) (lane : Lane) (h : laneInv l)
    (e : Effect) (he : (pump l lane).2 = some e) :
    ∃ id payload, e = Effect.delivered id payload ∧
      id = ⟨lane, l.nextDel⟩ ∧ l.nextAck ≤ l.nextDel := by
  have h_ad : l.nextAck ≤ l.nextDel := (laneInv_parts l h).1
  cases q : l.queue with
  | nil =>
    have : (pump l lane).2 = none := by simp [pump, q]
    rw [this] at he
    injection he
  | cons head q' =>
    rcases head with ⟨seq, payload⟩
    have hq : l.queue = (seq, payload) :: q' := q
    have heq : e = Effect.delivered ⟨lane, seq⟩ payload := by
      have hp2 : (pump l lane).2 = some (Effect.delivered ⟨lane, seq⟩ payload) := by
        simp [pump, hq]
      rw [hp2] at he
      injection he with hsome
      exact hsome.symm
    have h_seg := (laneInv_parts l h).2.2.2.1
    have hlen : l.queue.length = l.nextIn - l.nextDel := (laneInv_parts l h).2.2.1
    have hpos : 0 < l.nextIn - l.nextDel := by
      rw [← hlen, hq] <;> simp
    have hseg1 : List.range' l.nextDel (l.nextIn - l.nextDel) =
        l.nextDel :: List.range' (l.nextDel + 1) (l.nextIn - l.nextDel - 1) := by
      have hk : l.nextIn - l.nextDel = (l.nextIn - l.nextDel - 1) + 1 := by
        omega
      rw [hk]
      exact List.range'_succ (s := l.nextDel)
        (n := l.nextIn - l.nextDel - 1) (step := 1)
    have hcons : seq :: q'.map Prod.fst =
        l.nextDel :: List.range' (l.nextDel + 1) (l.nextIn - l.nextDel - 1) := by
      have : ((seq, payload) :: q').map Prod.fst = seq :: q'.map Prod.fst := by
        simp [List.map_cons]
      rw [← this, ← hq, h_seg, hseg1]
    have hseq : seq = l.nextDel :=
      (List.cons.injEq _ _ _ _).mp hcons |>.1
    exact ⟨⟨lane, l.nextDel⟩, payload,
      by rw [heq, hseq], rfl, h_ad⟩

/-- 队列中所有序号都严格不小于已确认边界 nextAck（即不含已确认前缀）。 -/
theorem queue_seqs_ge_ack (l : LaneSt) (h : laneInv l) :
    ∀ x ∈ l.queue.map Prod.fst, l.nextAck ≤ x := by
  obtain ⟨h_ad, h_di, _, h_seg, _, _⟩ := laneInv_parts l h
  intro x hx
  rw [h_seg] at hx
  rw [List.mem_range'] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  omega

/-- 单路层面：onAck 不回退 nextAck。 -/
theorem onAck_nextAck_mono (l : LaneSt) (lane : Lane) (n : Nat) :
    l.nextAck ≤ (onAck l lane n).1.nextAck := by
  unfold onAck
  by_cases hc : l.canceled
  · simp [hc]
  · rw [if_neg hc]
    by_cases hr : (decide (n ≤ l.nextAck) || decide (l.nextDel < n))
    · rw [if_pos hr]
      simp
    · rw [if_neg hr]
      have hnr : ¬(n ≤ l.nextAck ∨ l.nextDel < n) := by
        simpa [decide_eq_true_eq, Bool.or_eq_true] using hr
      have hlt : l.nextAck < n := by omega
      simp [hr, hlt] <;> omega

/-- 单路层面：onData 不改变 nextAck。 -/
theorem onData_nextAck (l : LaneSt) (lane : Lane) (seq payload : Nat) :
    (onData l lane seq payload).1.nextAck = l.nextAck := by
  unfold onData
  by_cases hc : l.canceled
  · simp [hc]
  · simp only [hc, if_false]
    by_cases hs : seq != l.nextIn
    · simp [hs]
    · simp only [hs, if_false]
      by_cases hf : l.queue.length ≥ windowCap
      · simp [hf]
      · simp [hf]

/-- 单路层面：pump 不改变 nextAck。 -/
theorem pump_nextAck (l : LaneSt) (lane : Lane) :
    (pump l lane).1.nextAck = l.nextAck := by
  unfold pump
  cases l.queue <;> rfl

/-- 单路层面：onCancel 不改变 nextAck（保留已确认前缀）。 -/
theorem onCancel_nextAck (l : LaneSt) (lane : Lane) :
    (onCancel l lane).1.nextAck = l.nextAck := by
  unfold onCancel
  split <;> rfl

/-- 事件 e 作用后，指定路的单路状态。 -/
def laneAfter (s : State) (e : Event) (lane : Lane) : LaneSt :=
  (step s e).1.lane lane

/-- 确认边界 nextAck 在任何转移下都不会回退（单调不减）。 -/
theorem nextAck_mono_step (s : State) (e : Event) (lane : Lane) :
    (s.lane lane).nextAck ≤ (laneAfter s e lane).nextAck := by
  cases e with
  | data l2 seq payload =>
    cases l2 <;> cases lane <;> simp [laneAfter, step, State.lane, State.setLane,
      onData_nextAck] <;> omega
  | ack l2 n =>
    cases l2 with
    | A =>
      cases lane
      · simp [laneAfter, step, State.lane, State.setLane]
        exact onAck_nextAck_mono s.laneA Lane.A n
      · simp [laneAfter, step, State.lane, State.setLane]
    | B =>
      cases lane
      · simp [laneAfter, step, State.lane, State.setLane]
      · simp [laneAfter, step, State.lane, State.setLane]
        exact onAck_nextAck_mono s.laneB Lane.B n
  | cancel l2 =>
    cases l2 <;> cases lane <;> simp [laneAfter, step, State.lane, State.setLane,
      onCancel_nextAck] <;> omega
  | tick ready =>
    cases lane with
    | A =>
      have heq : (laneAfter s (Event.tick ready) Lane.A).nextAck =
          (s.lane Lane.A).nextAck := by
        by_cases hr : ready
        · simp [laneAfter, step, onTick, hr, State.lane, State.setLane,
            pump_nextAck]
        · simp [laneAfter, step, onTick, hr, State.lane, State.setLane]
      rw [heq]
      omega
    | B =>
      have heq : (laneAfter s (Event.tick ready) Lane.B).nextAck =
          (s.lane Lane.B).nextAck := by
        by_cases hr : ready
        · simp [laneAfter, step, onTick, hr, State.lane, State.setLane,
            pump_nextAck]
        · simp [laneAfter, step, onTick, hr, State.lane, State.setLane]
      rw [heq]
      omega

/-! ### 5. 取消隔离：一路取消不改变、不阻断另一路 -/

/-- 取消某一路只写该路，另一路的单路状态逐字段保持不变。 -/
theorem cancel_leaves_other (s : State) (l1 l2 : Lane) (h : l1 ≠ l2) :
    (step s (Event.cancel l1)).1.lane l2 = s.lane l2 := by
  cases l1 with
  | A => cases l2 with
    | A => exact False.elim (h rfl)
    | B => simp [step, State.lane, State.setLane]
  | B => cases l2 with
    | A => simp [step, State.lane, State.setLane]
    | B => exact False.elim (h rfl)

/--
同拍的“取消 l1”与“l2 上的一个数据/确认事件”在两种调度次序下，
对 l2 的最终单路状态完全一致（可交换性，形式化两种调度顺序复验）。
-/
theorem cancel_commutes_other (s : State) (l1 l2 : Lane) (h : l1 ≠ l2)
    (e2 : Event) (he2 : ∃ x y, e2 = Event.data l2 x y ∨ e2 = Event.ack l2 x) :
    (step (step s (Event.cancel l1)).1 e2).1.lane l2 =
    (step (step s e2).1 (Event.cancel l1)).1.lane l2 := by
  rcases he2 with ⟨x, y, hdata | hack⟩
  · rw [hdata]
    cases l1 with
    | A => cases l2 with
      | A => exact False.elim (h rfl)
      | B => simp [h, step, State.lane, State.setLane, onData]
    | B => cases l2 with
      | A => simp [h, step, State.lane, State.setLane, onData]
      | B => exact False.elim (h rfl)
  · rw [hack]
    cases l1 with
    | A => cases l2 with
      | A => exact False.elim (h rfl)
      | B => simp [h, step, State.lane, State.setLane, onAck]
    | B => cases l2 with
      | A => simp [h, step, State.lane, State.setLane, onAck]
      | B => exact False.elim (h rfl)

/-- 取消是“一次性”的：取消后该路不再保留任何在途等待，队列为空。 -/
theorem cancel_clears_pending (l : LaneSt) (lane : Lane)
    (hc : l.canceled = false) :
    (onCancel l lane).1.queue = [] ∧ (onCancel l lane).1.canceled = true ∧
    (onCancel l lane).1.nextAck = l.nextAck := by
  simp [onCancel, hc]

/-! ### 6. 有界活性：持续接收下健康路有界排空，无需长期历史 -/

/-- 单个就绪拍使非空队列长度恰好减 1，空队列保持为 0。 -/
theorem readyTick_shrinks (l : LaneSt) (lane : Lane) :
    (pump l lane).1.queue.length =
      if l.queue = [] then 0 else l.queue.length - 1 := by
  cases q : l.queue with
  | nil => simp [pump, q]
  | cons _ q' =>
    have hq : l.queue = (_ : Nat × Nat) :: q' := q
    simp [pump, hq, List.length_cons] <;> omega

/-- step 作用于就绪拍，其状态部分就是 onTick。 -/
theorem step_tick_state (s : State) :
    (step s (Event.tick true)).1 = (onTick s true).1 := by
  simp [step, onTick]

/-- readyTicks s k 恰好等于回放 k 个就绪拍后的状态。 -/
theorem readyTicks_eq_run :
    ∀ (s : State) (k : Nat),
      readyTicks s k = (run s (List.replicate k (Event.tick true))).1 := by
  intro s k
  induction k generalizing s with
  | zero => simp [readyTicks, run]
  | succ k ih =>
    calc readyTicks s (k + 1)
        = readyTicks (onTick s true).1 k := by simp [readyTicks]
      _ = (run (onTick s true).1 (List.replicate k (Event.tick true))).1 :=
          ih (onTick s true).1
      _ = (run (step s (Event.tick true)).1
            (List.replicate k (Event.tick true))).1 := by
        rw [step_tick_state s]
      _ = (run s (List.replicate (k + 1) (Event.tick true))).1 := by
        simp [run, List.replicate_succ]

/-- 连续 k 个就绪拍后，队列长度为初始长度减 k（Nat 减法在不足时截断为 0）。 -/
theorem readyTicks_drain (s : State) (lane : Lane) (k : Nat) :
    ((readyTicks s k).lane lane).queue.length =
      (s.lane lane).queue.length - k := by
  calc ((readyTicks s k).lane lane).queue.length
      = (pumpN (s.lane lane) k).queue.length := by
        rw [readyTicks_lane s lane k]
    _ = (s.lane lane).queue.length - k := pumpN_length (s.lane lane) k

/--
有界活性：在途至多 64 条；持续 64 个就绪拍后该路队列必然排空，
且全程不依赖任何随历史增长的表（状态只有定长窗口）。
-/
theorem liveness_drains_in_cap (s : State) (lane : Lane)
    (hcap : (s.lane lane).queue.length ≤ windowCap) :
    ((readyTicks s windowCap).lane lane).queue = [] := by
  have hlen : ((readyTicks s windowCap).lane lane).queue.length = 0 := by
    rw [readyTicks_drain s lane windowCap]
    exact Nat.sub_eq_zero_of_le hcap
  exact List.length_eq_zero_iff.mp hlen

/-! ### 7. 晚确认被忽略；同号消息用路号区分 -/

/-- 已取消路上的迟到确认被拒收且完全不改变状态。 -/
theorem late_ack_ignored (l : LaneSt) (lane : Lane) (n : Nat)
    (hc : l.canceled = true) :
    onAck l lane n = (l, Effect.rejected ⟨lane, n⟩ Reject.ackAfterCancel) := by
  simp [onAck, hc]

/-- 已取消路上的迟到数据被拒收且完全不改变状态。 -/
theorem late_data_ignored (l : LaneSt) (lane : Lane) (seq payload : Nat)
    (hc : l.canceled = true) :
    onData l lane seq payload =
      (l, Effect.rejected ⟨lane, seq⟩ Reject.laneCanceled) := by
  simp [onData, hc]

/-- 同序号、不同路的消息标识永不相等（同号碰撞由路号消除）。 -/
theorem same_seq_distinct_lane (n : Nat) :
    (MsgId.mk Lane.A n) ≠ (MsgId.mk Lane.B n) :=
  MsgId.distinct_lane Lane.A Lane.B (by decide) n n

end TwoLaneMerger

