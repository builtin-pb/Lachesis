import Kernels.MegaMoeEightGpus.Task5

/-!
# A scheduler's lane goes through its loops as the arithmetic has it

`ArithGate.lean` says how lists of tickets grow. Here: what a lane has heard in the shared expert's two loops grows by `Takes` (`Shared.at_`), and each turn that it has ended had one good ticket. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Arith Look

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem Look.cnt_same {st : Nat → State} {K i j : Nat} (hij : i ≤ j) (h : ∀ m, i ≤ m → m < j → (st m).pc ≠ K) : cnt st K j = cnt st K i := by
  induction j with
  | zero => rw [show i = 0 by omega]
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le hij with h1 | h1
    · simp only [cnt, ih (by omega) fun m a b => h m a (by omega)]; rw [ite_eq_right (h j (by omega) (by omega)), Nat.add_zero]
    · rw [h1]
/-- The good ones of the tickets heard. -/
def goods (B : Nat) (l : List Draw) : List Draw := l.filter fun x => decide (x.2.2 < Arith.lim B x.1)
theorem goods_append (B : Nat) (l d : List Draw) : goods B (l ++ d) = goods B l ++ goods B d := List.filter_append ..
/-- **A claim adds its ticket to the good ones**, or none. -/
theorem Asked.good {B h : Nat} {two : Bool} {d : List Draw} {g : Option (Nat × Nat)} (A : Asked (Arith.lim B two) (2 * Arith.lim B two < 148) h two d g) : goods B d = g.toList.map fun x => (two, x.1, x.2) := by
  cases A with
  | home h1 => simp [goods, h1]
  | away h1 h2 h3 => simp [goods, h3, Nat.not_lt.2 h1]
  | none h1 h2 => simp [goods, Nat.not_lt.2 h1]
  | both h1 h2 h3 => simp [goods, Nat.not_lt.2 h1, Nat.not_lt.2 h3]

theorem hears_loops : ∀ p ∈ shuffles, (quiet 0 p = false → within [(1132, 1211)] p = true) ∧ (quiet 1 p = false → within [(2785, 3245)] p = true) ∧ (quiet 2 p = false → within [(3127, 3215)] p = true ∨ within [(2628, 2715)] p = true) := by decide
theorem quiet_else {m p : Nat} (h : p ∉ shuffles) : quiet m p = true := by
  unfold quiet
  cases hx : hears 0 p with
  | none => rfl
  | some x => exact absurd (hears_in hx) h

namespace World
/-- The head of each loop. -/
def loopHead (m : Nat) : Nat := if m = 0 then 1131 else if m = 1 then 2784 else 3126
/-- **Before a loop's first turn nothing is heard in it.** -/
theorem none_yet {t : Thread k} {m : Nat} (hm : m < 3) {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : cnt (W.st t) (loopHead m) i = 0) : W.tickets t m i = [] := by
  have : ∀ x < i, quiet m (W.pc t x) = true := fun x hx => by
    by_contra hq
    have hq : quiet m (W.pc t x) = false := by simpa using hq
    have hs : W.pc t x ∈ shuffles := by by_contra h; rw [quiet_else h] at hq; cases hq
    obtain ⟨a0, a1, a2⟩ := hears_loops _ hs
    have hl := (shuffles_ok _ hs).1
    have key : ∀ {D}, domOk (loopHead m) D = true → within D (W.pc t x) = true → False := fun h1 h2 => by
      have h3 := (W.way t).dom h1 (show x ≤ _ by omega) h2 hl
      have h4 := (W.way t).cnt_mono (K := loopHead m) hx.le
      omega
    interval_cases m
    · exact key (by decide +kernel : domOk 1131 [(1132, 1211)] = true) (a0 hq)
    · exact key scD (a1 hq)
    · rcases a2 hq with h | h
      · exact key sdD h
      · exact dead (show x ≤ _ by omega) (hp.mono hx.le) h
  rw [tickets_same (Nat.zero_le i) fun x _ hx => this x hx]; rfl

/-- A loop of the shared expert's: its claim, the jump behind it, the lines of its turn, the turn's last line, the line before the loop. -/
structure Shared (c : Cl) (Kon u : Nat) (D : List (Nat × Nat)) (K e : Nat) : Prop where
  on : c.On Kon u D
  head : c.h0 = loopHead c.m ∧ c.m < 3 ∧ (cutOf c.h0).isSome = true ∧ predT c.h0 = [e, K]
  last : within D K = true ∧ K < tlen ∧ Warp.succs K (line K).1 (line K).2 = [c.h0] ∧ within D c.h0 = false
  calm : ∀ p, c.q ≤ p ∧ p ≤ Kon ∨ within D p = true → quiet c.m p = true
  clear : (∀ p, c.h0 ≤ p → p < c.q → p ≠ K) ∧ (∀ p, c.q ≤ p → p ≤ Kon → p ≠ K)
  dom : ∃ D', domOk c.h0 D' = true ∧ within D' K = true
  first : ∃ a, (∀ q < tlen, potOk (tab a) [(c.h0, 1)] q = true) ∧ tab a e = some 0 ∧ e < tlen ∧ e ≠ c.h0
theorem sharedA : Shared clA 1184 2626 [(1185, 1211)] 1210 1130 where
  on := onA
  head := ⟨rfl, by decide, by decide +kernel, by decide +kernel⟩
  last := ⟨by decide, by decide, by decide +kernel, by decide⟩
  calm p h := by
    have : 1184 ≤ p ∧ p < 1211 := by
      rcases h with h | h
      · exact ⟨h.1, by omega⟩
      · simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h; omega
    exact quiet_in still_behind.2.2.1 this.1 (by omega)
  clear := ⟨fun p _ h => by have h : p < 1184 := h; omega, fun p _ h => by omega⟩
  dom := ⟨[(1132, 1211)], by decide +kernel, by decide⟩
  first := ⟨_, sa0, by decide, by decide, by decide⟩
theorem sharedD : Shared clD 3188 3215 [(3189, 3215)] 3214 3125 where
  on := onD
  head := ⟨rfl, by decide, by decide +kernel, by decide +kernel⟩
  last := ⟨by decide, by decide, by decide +kernel, by decide⟩
  calm p h := by
    have : 3188 ≤ p ∧ p < 3215 := by
      rcases h with h | h
      · exact ⟨h.1, by omega⟩
      · simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h; omega
    exact quiet_in still_behind.2.2.2 this.1 (by omega)
  clear := ⟨fun p _ h => by have h : p < 3188 := h; omega, fun p _ h => by omega⟩
  dom := ⟨[(3127, 3215)], by decide +kernel, by decide⟩
  first := ⟨_, sd0, by decide, by decide, by decide⟩

variable {c : Cl} {Kon u : Nat} {D : List (Nat × Nat)} {K e : Nat} {t : Thread k} {B : Nat}
/-- **What a lane has heard when a turn of the loop begins**: good tickets, one for each turn ended, and it goes on. -/
def Began (W : World k C) (c : Cl) (t : Thread k) (B K i : Nat) : Prop := Takes B (home t) c.two true (W.tickets t c.m i) ∧ (goods B (W.tickets t c.m i)).length = cnt (W.st t) K i

/-- What a turn has added, from the claim's end on. -/
theorem Shared.turn (X : Shared c Kon u D K e) (F : c.Fit W t (Arith.lim B c.two) (2 * Arith.lim B c.two < 148)) {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hl : W.pc t i < tlen) (hin : within D (W.pc t i) = true) :
    ∃ i0 d x a l, i0 < i ∧ W.pc t i0 = c.h0 ∧ W.tickets t c.m i = W.tickets t c.m i0 ++ d ∧ d = l ++ [(c.two, x, a)] ∧ Asked (Arith.lim B c.two) (2 * Arith.lim B c.two < 148) (home t) c.two d (some (x, a)) ∧ cnt (W.st t) K i = cnt (W.st t) K i0 ∧ W.ρ t i c.bl = a / wide_ c.two ∧ W.ρ t i c.sl = sliceOf c.two x a := by
  obtain ⟨i0, n, x, a, h1, h2, h3, h4, h5⟩ := F.behind X.on hi hp hl hin
  obtain ⟨d, h6, h7⟩ := h2.asks
  obtain ⟨⟨l, h8⟩, -⟩ := h7.last
  obtain ⟨f1, f2, f3⟩ := h2.from_
  refine ⟨i0, d, x, a, l, by omega, f2, ?_, h8, h7, ?_, h4, h5⟩
  · rw [tickets_same h1.le fun y a b => X.calm _ (h3 y a b.le), h6]
  · refine Look.cnt_same (by omega) fun m m1 m2 m3 => ?_
    have m3 : W.pc t m = K := m3
    by_cases hmn : m < n
    · obtain ⟨b1, b2⟩ := f3 m m1 hmn
      exact X.clear.1 _ b1 b2 m3
    · rcases h3 m (by omega) m2.le with ⟨b1, b2⟩ | b
      · exact X.clear.2 _ b1 b2 m3
      · -- behind the turn's last line comes the loop's head
        have h9 := ((W.way t).goes (i := m) (by omega)).resolve_left fun h => by
          rcases Nat.lt_or_eq_of_le (show m + 1 ≤ i from m2) with h10 | h10
          · exact (W.way t).goes_len (by omega) h
          · rw [h10] at h
            have h : W.pc t i = (env k t).code.length := h
            unfold tlen at hl
            rcases (W.way t).code.cases with ⟨h', -⟩ | ⟨h', -⟩ <;> omega
        rw [show (W.st t m).pc = K from m3, X.last.2.2.1, List.mem_singleton] at h9
        rcases h3 (m + 1) (by omega) m2 with ⟨b1, b2⟩ | b
        · have h10 : W.pc t (m + 1) = c.h0 := h9.1
          have := F.text.ord; omega
        · rw [show W.pc t (m + 1) = c.h0 from h9.1, X.last.2.2.2] at b; cases b

/-- **When a turn of the loop begins.** -/
theorem Shared.at_ (X : Shared c Kon u D K e) (F : c.Fit W t (Arith.lim B c.two) (2 * Arith.lim B c.two < 148)) : ∀ i ≤ (W.runs t).length, W.Past t i → W.pc t i = c.h0 → Began W c t B K i := by
  have T := W.way t
  have o := F.text.ord
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi hp hpc
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (not_first W (t := t) (i := i) (by rw [hpc]; omega))
    have hpr := came_from W (show j < _ by omega) hpc (by omega) (by omega) X.head.2.2.1
    rw [X.head.2.2.2] at hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with h | h
    · -- the first
      obtain ⟨a, p1, p2, p3, p4⟩ := X.first
      have h1 := T.pot p1 (show j ≤ _ by omega) (a := 0) (by rw [show (W.st t j).pc = e from h]; exact p3) (by rw [show (W.st t j).pc = e from h]; exact p2)
      simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1
      have h2 : cnt (W.st t) c.h0 (j + 1) = 0 := by
        simp only [cnt]; rw [ite_eq_right (by rw [show (W.st t j).pc = e from h]; exact p4)]; omega
      have h3 : cnt (W.st t) K (j + 1) = 0 := by
        by_contra h0
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
        obtain ⟨m, m1, m2, -⟩ := T.last_visit hn
        obtain ⟨D', d1, d2⟩ := X.dom
        have := T.dom d1 (show m ≤ _ by omega) (by rw [m2]; exact d2) (by rw [m2]; exact X.last.2.1)
        have := T.cnt_mono (K := c.h0) m1.le
        omega
      have h4 := none_yet X.head.2.1 hi hp (by rw [← X.head.1]; exact h2)
      unfold Began; rw [h4, h3]; exact ⟨.start, rfl⟩
    · obtain ⟨i0, d, x, a, l, i1, i2, i3, i4, i5, i6, -⟩ := X.turn F (show j ≤ _ by omega) (hp.mono (by omega)) (by rw [h]; exact X.last.2.1) (by rw [h]; exact X.last.1)
      obtain ⟨g1, g2⟩ := ih i0 (by omega) (by omega) (hp.mono (by omega)) i2
      have h1 : W.tickets t c.m (j + 1) = W.tickets t c.m i0 ++ d := by
        rw [tickets_same (Nat.le_succ j) fun y a b => by rw [show y = j by omega, h]; exact X.calm _ (.inr X.last.1), i3]
      have h2 : cnt (W.st t) K (j + 1) = cnt (W.st t) K i0 + 1 := by simp only [cnt]; rw [ite_eq_left (show (W.st t j).pc = K from h), i6]
      unfold Began
      rw [h1, h2, goods_append, List.length_append, g2, i5.good]
      exact ⟨.more g1 i5.turn, rfl⟩

/-- **Where a turn tells its task**: the ticket is the last good one, and the turns before had each one. -/
theorem Shared.telling (X : Shared c Kon u D K e) (F : c.Fit W t (Arith.lim B c.two) (2 * Arith.lim B c.two < 148)) {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hl : W.pc t i < tlen) (hin : within D (W.pc t i) = true) :
    ∃ l x a, goods B (W.tickets t c.m i) = l ++ [(c.two, x, a)] ∧ l.length = cnt (W.st t) K i ∧ x < 2 ∧ a < Arith.lim B c.two ∧ W.ρ t i c.bl = a / wide_ c.two ∧ W.ρ t i c.sl = sliceOf c.two x a ∧ Takes B (home t) c.two true (W.tickets t c.m i) := by
  obtain ⟨i0, d, x, a, l, i1, i2, i3, i4, i5, i6, i7, i8⟩ := X.turn F hi hp hl hin
  obtain ⟨g1, g2⟩ := X.at_ F i0 (by omega) (hp.mono (by omega)) i2
  have := home_lt t
  exact ⟨goods B (W.tickets t c.m i0), x, a, by rw [i3, goods_append, i5.good]; rfl, by rw [g2, i6], by rcases i5.last.2.2 with h | h <;> omega, i5.last.2.1, i7, i8, by rw [i3]; exact .more g1 i5.turn⟩

/-- **When the loop is left** its last claim has got none. -/
theorem Shared.left (X : Shared c Kon u D K e) (F : c.Fit W t (Arith.lim B c.two) (2 * Arith.lim B c.two < 148)) {j : Nat} (hj : j < (W.runs t).length) (hp : W.Past t (j + 1)) (h1 : W.pc t j = Kon) (h2 : W.pc t (j + 1) = u) (hu : u ≠ Kon + 1) :
    Takes B (home t) c.two false (W.tickets t c.m (j + 1)) ∧ (goods B (W.tickets t c.m (j + 1))).length = cnt (W.st t) K (j + 1) := by
  have T := W.way t
  obtain ⟨o1, o2, o3⟩ := X.on.line
  obtain ⟨g1, g2, g3, g4⟩ := to_head W hj.le h1 (by unfold len; unfold tlen at o3; omega)
  rw [o2] at g1 g2 g3 g4
  have hn : j - (Kon - c.q) ≤ j := by omega
  generalize hn0 : j - (Kon - c.q) = n at *
  obtain ⟨r, l1, l2⟩ := brOk_is X.on.jump
  have h3 := (took_br hj h1 l1 l2).1 (by rw [h2]; exact hu)
  have h4 : W.ρ t j c.f = W.ρ t n c.f := g4 _ (.inl X.on.big.1)
  have h3 : W.ρ t j c.f ≠ 0 := h3
  obtain ⟨i0, h | h⟩ := F.ends (hn.trans hj.le) (hp.mono (by omega)) g2
  · obtain ⟨x, a, h⟩ := h
    rw [h4, h.flag] at h3; exact absurd rfl h3
  · obtain ⟨d, h6, h7⟩ := h.asks
    obtain ⟨f1, f2, f3⟩ := h.from_
    obtain ⟨b1, b2⟩ := X.at_ F i0 (by omega) (hp.mono (by omega)) f2
    have e1 : W.tickets t c.m (j + 1) = W.tickets t c.m i0 ++ d := by
      rw [tickets_same (show n ≤ j + 1 by omega) fun y a b => X.calm _ (.inl (by rw [g3 y a (by omega)]; omega)), h6]
    have e2 : cnt (W.st t) K (j + 1) = cnt (W.st t) K i0 := Look.cnt_same (by omega) fun m m1 m2 m3 => by
      have m3 : W.pc t m = K := m3
      by_cases hmn : m < n
      · obtain ⟨b1, b2⟩ := f3 m m1 hmn; exact X.clear.1 _ b1 b2 m3
      · have := g3 m (by omega) (by omega); exact X.clear.2 (W.pc t m) (by omega) (by omega) m3
    rw [e1, e2, goods_append, List.length_append, b2, h7.good]
    exact ⟨.more b1 h7.turn, rfl⟩
end World
end Lachesis.MegaMoeEightGpus
