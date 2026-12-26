import Kernels.MegaMoeEightGpus.GateL2
import Kernels.MegaMoeEightGpus.TaskLow

/-!
# What a scheduler has got, and what it tells

`W.won t i` lists the tasks of the good tickets that a lane has heard before record `i`: of the shared expert's first products, then of the experts', then of the shared expert's second ones. Where it tells a task in turn `n` that is the last of `n + 1` (`stands_at`); where it tells the end it has got `n`, and no counter has any left for it. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Arith Look

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- The blocks that loop `m` goes by. -/
def blksOf (k : Job) (C : Calls) (m : Nat) : Nat := if m = 1 then expertBlks k C else sharedBlks k
/-- The task of a ticket of loop `m`: its kind, block and slice. -/
def taskOf (m : Nat) (x : Draw) : Nat × Nat × Nat := ((if m = 1 then 0 else 2) + if x.1 then 2 else 1, x.2.2 / wide_ x.1, sliceOf x.1 x.2.1 x.2.2)

theorem dom84 : domOk 1184 [(2626, 3245)] = true := by decide +kernel
theorem dom93' : domOk 3093 [(3118, 3245)] = true := by decide +kernel
theorem dom15 : domOk 3215 [(3216, 3245)] = true := by decide +kernel
theorem calm0 : ((List.range 619).all fun j => quiet 0 (2626 + j)) = true ∧ ((List.range 127).all fun j => quiet 1 (3118 + j)) = true ∧ ((List.range 30).all fun j => quiet 2 (3215 + j)) = true := by decide +kernel
theorem end_text : predT 3215 = [3121, 3188] ∧ (cutOf 3215).isSome = true ∧ headOf 3121 = 3118 := by decide +kernel
theorem go_edges : (140708, some (Term.lit 0)) ∈ edge 2941 3093 ∧ (140708, some (Term.var (ans 3092 5))) ∈ edge 3092 3093 ∧ (Instr.dsts (line 3092).2)[5]? = some 2300 := by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

namespace World
variable {t : Thread k}

/-- **The tasks that a lane has got.** -/
def won (W : World k C) (t : Thread k) (i : Nat) : List (Nat × Nat × Nat) :=
  (goods (sharedBlks k) (W.tickets t 0 i)).map (taskOf 0) ++ ((goods (expertBlks k C) (W.tickets t 1 i)).map (taskOf 1) ++ (goods (sharedBlks k) (W.tickets t 2 i)).map (taskOf 2))
/-- The turns ended are those of the three loops. -/
theorem tn_is {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) : W.tn t i = cnt (W.st t) 1210 i + cnt (W.st t) 3117 i + cnt (W.st t) 3214 i := by
  have h0 : cnt (W.st t) 2714 i = 0 := by
    by_contra h
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h
    obtain ⟨j, j1, j2, -⟩ := (W.way t).last_visit hn
    exact dead (show j ≤ _ by omega) (hp.mono j1.le) (by rw [show W.pc t j = 2714 from j2]; decide)
  have : W.tn t i = _ := turns_eq (st := W.st t) (i := i) (show schedTurns.Nodup by decide)
  rw [this]
  simp only [schedTurns, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0]; omega

/-- A loop not begun: nothing heard, no turn ended. -/
theorem no_loop {m K H : Nat} {a : List (Nat × Nat × Int)} {D : List (Nat × Nat)} (hm : m < 3) (hH : loopHead m = H) (h0 : ∀ q < tlen, potOk (tab a) [(H, 1)] q = true) (hD : domOk H D = true) (hK : within D K = true ∧ K < tlen) {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hl : W.pc t i < tlen) (ha : tab a (W.pc t i) = some 0) :
    W.tickets t m i = [] ∧ cnt (W.st t) K i = 0 := by
  have T := W.way t
  have h1 := T.pot h0 hi (a := 0) hl ha
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1
  have h2 : cnt (W.st t) H i = 0 := by omega
  refine ⟨none_yet hm hi hp (by rw [hH]; exact h2), ?_⟩
  by_contra h0
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
  obtain ⟨j, m1, m2, -⟩ := T.last_visit hn
  have := T.dom hD (show j ≤ _ by omega) (by rw [m2]; exact hK.1) (by rw [m2]; exact hK.2)
  have := T.cnt_mono (K := H) m1.le
  omega

/-- What stays from record `j` on to `i`, through lines that tell nothing of loop `m` and end no turn of it. -/
theorem stays {m K j i a n : Nat} (hq : ((List.range n).all fun x => quiet m (a + x)) = true) (hK : K < a) (h : j ≤ i) (hr : ∀ y, j ≤ y → y < i → a ≤ W.pc t y ∧ W.pc t y < a + n) : W.tickets t m i = W.tickets t m j ∧ cnt (W.st t) K i = cnt (W.st t) K j :=
  ⟨tickets_same h fun y b c => quiet_in hq (hr y b c).1 (hr y b c).2, Look.cnt_same h fun y b c => by have := (hr y b c).1; change W.pc t y ≠ _; omega⟩

theorem inn {a b p : Nat} : within [(a, b)] p = true ↔ a ≤ p ∧ p < b := by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]

/-- **Behind the shared expert's first loop** that has got its last ticket. -/
theorem after0 {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 2626 ≤ W.pc t i ∧ W.pc t i < 3245) : Takes (sharedBlks k) (home t) false false (W.tickets t 0 i) ∧ (goods (sharedBlks k) (W.tickets t 0 i)).length = cnt (W.st t) 1210 i := by
  obtain ⟨j, j1, j2, j3⟩ := (W.way t).since_dom dom84 hi (inn.2 h) (by change W.pc t i < _; unfold tlen; omega)
  have j2 : W.pc t j = 1184 := j2
  have hj : j < (W.runs t).length := by omega
  have hr : ∀ y, j + 1 ≤ y → y ≤ i → 2626 ≤ W.pc t y ∧ W.pc t y < 3245 := fun y a b => inn.1 (j3 y a b)
  have hq : W.pc t (j + 1) = 2626 := by
    have h1 := ((W.way t).goes (i := j) hj).resolve_left fun h1 => by
      have h2 := hr (j + 1) le_rfl (by omega)
      have h1 : W.pc t (j + 1) = (env k t).code.length := h1
      rcases (W.way t).code.cases with ⟨h', -⟩ | ⟨h', -⟩ <;> omega
    have h3 : Warp.succs 1184 (line 1184).1 (line 1184).2 = [1185, 2626] ∨ Warp.succs 1184 (line 1184).1 (line 1184).2 = [2626, 1185] := by decide +kernel
    have h4 := h1.1
    rw [show (W.st t j).pc = 1184 from j2] at h4
    have h5 := hr (j + 1) le_rfl (by omega)
    have h4 : W.pc t (j + 1) ∈ Warp.succs 1184 (line 1184).1 (line 1184).2 := h4
    rcases h3 with h3 | h3 <;> rw [h3] at h4 <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h4 <;> omega
  obtain ⟨e1, e2⟩ := sharedA.left fitA hj (hp.mono (by omega)) j2 hq (by decide)
  obtain ⟨s1, s2⟩ := stays (t := t) (W := W) (K := 1210) calm0.1 (by decide) (show j + 1 ≤ i by omega) fun y a b => by have := hr y a b.le; omega
  rw [s1, s2]; exact ⟨e1, e2⟩
/-- **Behind the experts' loop.** -/
theorem after1 (S : Sums W) {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 3118 ≤ W.pc t i ∧ W.pc t i < 3245) : LeftE W t (expertBlks k C) i := by
  obtain ⟨j, j1, j2, j3⟩ := (W.way t).since_dom dom93' hi (inn.2 h) (by change W.pc t i < _; unfold tlen; omega)
  have j2 : W.pc t j = 3093 := j2
  have hj : j < (W.runs t).length := by omega
  have hr : ∀ y, j + 1 ≤ y → y ≤ i → 3118 ≤ W.pc t y ∧ W.pc t y < 3245 := fun y a b => inn.1 (j3 y a b)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (not_first W (t := t) (i := j) (by rw [j2]; decide))
  have hn : n < (W.runs t).length := by omega
  have hpn : W.Past t (n + 1) := hp.mono (by omega)
  obtain ⟨r, l1, l2⟩ := brOk_is loop_brs.2.2.2
  have hb : W.ρ t (n + 1) 140708 ≠ 0 := (took_br hj j2 l1 l2).1 fun h1 => by have h3 := (hr (n + 1 + 1) le_rfl (by omega)).1; have h1 : W.pc t (n + 1 + 1) = 3094 := h1; omega
  rcases turn_at (fitE S t) (fun y _ h1 h2 => began (fitE S t) y (by omega) h1 h2) hn hpn j2 with ⟨h1, -⟩ | ⟨-, -, h2⟩
  · exfalso
    have hpr := came_from W hn j2 (by decide) (by decide) heads93.2.1
    rw [heads93.1] at hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with h | h | h
    · exact hb (edge_far W hn h j2 rfl go_edges.1 rfl)
    · exact h1 h
    · refine hb ?_
      rw [edge_own W hn h j2 go_edges.2.1 (by decide) go_edges.2.2, spin_regs hn (hpn.mono (Nat.le_succ n)) h (2300, 0) (by simp)]; rfl
  · obtain ⟨s1, s2⟩ := stays (t := t) (W := W) (K := 1210) (m := 1) (a := 3093) (n := 152) calm1.2.1 (by decide) (show n + 1 ≤ i by omega) fun y a b => by
      rcases Nat.lt_or_eq_of_le a with h | h
      · have := hr y h b.le; omega
      · rw [← h, j2]; decide
    unfold LeftE at *; rw [s1]
    refine ⟨h2.1, h2.2.trans (Eq.symm ?_)⟩
    exact Look.cnt_same (show n + 1 ≤ i by omega) fun y a b => by
      change W.pc t y ≠ _
      rcases Nat.lt_or_eq_of_le a with h | h
      · have := hr y h b.le; omega
      · rw [← h, j2]; decide
/-- **Behind the last loop.** -/
theorem after2 {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 3215 ≤ W.pc t i ∧ W.pc t i < 3245) : Takes (sharedBlks k) (home t) true false (W.tickets t 2 i) ∧ (goods (sharedBlks k) (W.tickets t 2 i)).length = cnt (W.st t) 3214 i := by
  have at15 : ∀ j ≤ (W.runs t).length, W.Past t j → W.pc t j = 3215 → Takes (sharedBlks k) (home t) true false (W.tickets t 2 j) ∧ (goods (sharedBlks k) (W.tickets t 2 j)).length = cnt (W.st t) 3214 j := fun j hj hpj hpc => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (not_first W (t := t) (i := j) (by rw [hpc]; decide))
    have hpr := came_from W (show n < _ by omega) hpc (by decide) (by decide) end_text.2.1
    rw [end_text.1] at hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with h | h
    · have := goes_last hj (hpj.mono (Nat.le_succ n)) h
      rw [show W.pc t (n + 1) = 3215 from hpc] at this; cases this
    · exact sharedD.left fitD hj hpj h hpc (by decide)
  rcases Nat.lt_or_eq_of_le h.1 with h1 | h1
  · obtain ⟨j, j1, j2, j3⟩ := (W.way t).since_dom dom15 hi (inn.2 ⟨h1, h.2⟩) (by change W.pc t i < _; unfold tlen; omega)
    have j2 : W.pc t j = 3215 := j2
    obtain ⟨e1, e2⟩ := at15 j (by omega) (hp.mono j1.le) j2
    obtain ⟨s1, s2⟩ := stays (t := t) (W := W) (K := 3214) calm0.2.2 (by decide) (show j ≤ i by omega) fun y a b => by
      rcases Nat.lt_or_eq_of_le a with h | h
      · have h5 : 3216 ≤ W.pc t y ∧ W.pc t y < 3245 := inn.1 (j3 y h b.le); omega
      · rw [← h, j2]; decide
    rw [s1, s2]; exact ⟨e1, e2⟩
  · exact at15 i hi hp h1.symm

/-! ## What is told -/

/-- **The words of a task**, as numbers: 0 the kind, 1 the expert, 2 the tile among the expert's, 3 the slice, 4 the tile, 5 its rows, 6 and 7 the matrix's rows and columns. -/
structure Words (k : Job) (C : Calls) (kd b s : Nat) (f : Nat → Nat) : Prop where
  kind : f 0 = kd
  slice : f 3 = s
  tile : f 4 = b
  experts : kd = 1 ∨ kd = 2 → CutAt k C b (f 1) (f 2) (f 5)
  shared : kd = 3 ∨ kd = 4 → f 1 = 0 ∧ f 2 = b ∧ f 5 = min (k.rows - 192 * b) 192
  sizes : (kd = 1 ∨ kd = 3 → f 6 = 6144 ∧ f 7 = 7168) ∧ (kd = 2 ∨ kd = 4 → f 6 = 7168 ∧ f 7 = 3072)
theorem cut_one {b e q r e' q' r' : Nat} (h : CutAt k C b e q r) (h' : CutAt k C b e' q' r') : e = e' ∧ q = q' ∧ r = r' := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  obtain ⟨b1, b2, b3, b4⟩ := h'
  obtain ⟨rfl, rfl⟩ := block_one (N := rowsFor k C) a2 b2 (by unfold blocksTo at a3 b3; omega)
  exact ⟨rfl, rfl, by rw [a4, b4]⟩
/-- A task has one set of words. -/
theorem Words.one {kd b s : Nat} {f g : Nat → Nat} (h : Words k C kd b s f) (h' : Words k C kd b s g) (hk : kd = 1 ∨ kd = 2 ∨ kd = 3 ∨ kd = 4) : ∀ x < 8, f x = g x := by
  have e0 := h.kind.trans h'.kind.symm; have e3 := h.slice.trans h'.slice.symm; have e4 := h.tile.trans h'.tile.symm
  have e125 : f 1 = g 1 ∧ f 2 = g 2 ∧ f 5 = g 5 := by
    rcases hk with hk | hk | hk | hk
    · exact cut_one (h.experts (.inl hk)) (h'.experts (.inl hk))
    · exact cut_one (h.experts (.inr hk)) (h'.experts (.inr hk))
    · have a := h.shared (.inl hk); have b := h'.shared (.inl hk); omega
    · have a := h.shared (.inr hk); have b := h'.shared (.inr hk); omega
  have e67 : f 6 = g 6 ∧ f 7 = g 7 := by
    rcases hk with hk | hk | hk | hk
    · have a := h.sizes.1 (.inl hk); have b := h'.sizes.1 (.inl hk); omega
    · have a := h.sizes.2 (.inl hk); have b := h'.sizes.2 (.inl hk); omega
    · have a := h.sizes.1 (.inr hk); have b := h'.sizes.1 (.inr hk); omega
    · have a := h.sizes.2 (.inr hk); have b := h'.sizes.2 (.inr hk); omega
  intro x hx
  interval_cases x <;> omega
/-- The words of table row `T`, at a record. -/
def wordsAt (W : World k C) (t : Thread k) (i : Nat) (T : List Term) (x : Nat) : Nat := (T[x]?.getD (.lit 0)).eval (W.ρ t i) % 2 ^ 32
end World
end Lachesis.MegaMoeEightGpus
