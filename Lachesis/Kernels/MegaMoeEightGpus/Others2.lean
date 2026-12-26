import Kernels.MegaMoeEightGpus.Others1

/-! # How often whoever stands at a wait has been where: the tables -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- As `potR`, for a thread that never goes the ways `X`. -/
def potX (X : List (Nat × Nat)) (δ : Nat → Option Int) (w : List (Nat × Int)) (m q : Nat) : Bool := match δ q with
  | none => true
  | some b => bif Nat.beq q 0 then decide (b = 0) && w.all (fun (K, _) => Nat.blt K tlen) else (match cutOf q with | some _ => predT q | none => [q - 1]).all fun p => (match δ p with
    | some a => decide (b = a + wt w p)
    | none => false) || !(Nat.blt p 24 || !Nat.beq (Nat.land (Nat.land (roleAt p) (roleAt q)) m) 0) || X.any fun x => Nat.beq x.1 p && Nat.beq x.2 q
/-- Where a thread may stand for good: the lines that wait, and the exit. -/
def standLs : List Nat := [119, 146, 278, 319, 440, 491, 512, 530, 588, 623, 658, 753, 784, 851, 981, 1044, 1050, 1054, 1076, 1082, 1086, 1137, 1221, 1233, 1243, 1253, 1263, 1273, 1283, 1286, 1342, 1348, 1387, 1395, 1459, 1520, 1585, 1636, 1711, 1770, 1831, 1892, 1984, 2099, 2138, 2181, 2280, 2389, 2392, 2402, 2432, 2462, 2490, 2519, 2546, 2573, 2600, 2639, 2721, 2743, 2791, 3089, 3092, 3132, 3243, 3247, 3278, 3436, 3458, 3487, 3903, 4027, 4452, 4574, 5004, 5126, 5160, 5323, 5463, 5505, 5645, 5691, 5765, 5771, 5774, 5777, 5784, 5787, 5803, 5857, 6060, 6485, 6486]
theorem stand_ls : ((List.range len).all fun p => !waitK (line p).2 || standLs.any (Nat.beq p)) = true ∧ 6486 ∈ standLs := by decide +kernel
/-- The table says of each line where a thread of a role of `m` may stand for good, but those of `L`, that it has been at line `K`, or that it is `K`. -/
def aheadOk (m : Nat) (l : List (Nat × Nat × Int)) (K : Nat) (L : List Nat) : Bool :=
  !L.any (Nat.beq 6486) && standLs.all fun p => L.any (Nat.beq p) || decide (tab l p = some (if p = K then 0 else 1)) || Nat.beq (Nat.land (roleAt p) m) 0
/-- A table of visits, right for the roles of `m`: its ranges are in order, their starts and the heads in them fit what goes before, and no line that counts is inside one. -/
def tabX (m : Nat) (X : List (Nat × Nat)) (l : List (Nat × Nat × Int)) (w : List (Nat × Int)) : Bool :=
  l.Pairwise (fun x y => x.2.1 ≤ y.1) && l.all fun (a, b, _) => potX X (tab l) w m a && (w.all fun x => !(Nat.ble a x.1 && Nat.blt (x.1 + 1) b)) && headList.all fun q => !(Nat.blt a q && Nat.blt q b) || potX X (tab l) w m q
theorem tab_in : ∀ {l : List (Nat × Nat × Int)} {q : Nat} {x : Int}, tab l q = some x → ∃ a b, (a, b, x) ∈ l ∧ a ≤ q ∧ q < b
  | (a, b, y) :: l, q, x, h => by
    unfold tab at h
    cases hc : (Nat.ble a q && Nat.blt q b) with
    | true => rw [hc] at h; cases h; simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at hc; exact ⟨a, b, .head _, hc⟩
    | false => rw [hc] at h; obtain ⟨a', b', h1, h2⟩ := tab_in h; exact ⟨a', b', .tail _ h1, h2⟩
theorem tab_eq : ∀ {l : List (Nat × Nat × Int)}, l.Pairwise (fun x y => x.2.1 ≤ y.1) → ∀ {a b q : Nat} {x : Int}, (a, b, x) ∈ l → a ≤ q → q < b → tab l q = some x
  | (a', b', y) :: l, h, a, b, q, x, hm, h1, h2 => by
    rw [List.pairwise_cons] at h
    unfold tab
    rcases List.mem_cons.1 hm with he | hm
    · obtain ⟨rfl, rfl, rfl⟩ : a = a' ∧ b = b' ∧ x = y := by simpa using he
      rw [show (Nat.ble a q && Nat.blt q b) = true by simp [ble_dec, blt_dec, h1, h2]]; rfl
    · have := h.1 _ hm
      rw [show (Nat.ble a' q && Nat.blt q b') = false by simp only [ble_dec, blt_dec, Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; simp only at this; omega]
      exact tab_eq h.2 hm h1 h2
theorem wt_zero : ∀ {w : List (Nat × Int)} {p : Nat}, (∀ x ∈ w, x.1 ≠ p) → wt w p = 0
  | [], _, _ => rfl
  | (K, a) :: w, p, h => by
    unfold wt
    rw [show Nat.beq K p = false by rw [beq_dec]; exact decide_eq_false (h _ (.head _))]
    exact wt_zero fun x hx => h x (.tail _ hx)
theorem tabX_all {m : Nat} {X : List (Nat × Nat)} {l : List (Nat × Nat × Int)} {w : List (Nat × Int)} (h : tabX m X l w = true) (q : Nat) (hq : q < tlen) : potX X (tab l) w m q = true := by
  cases ht : tab l q with
  | none => unfold potX; rw [ht]
  | some x =>
    obtain ⟨a, b, h1, h2, h3⟩ := tab_in ht
    unfold tabX at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    have h4 := List.all_eq_true.1 h.2 _ h1
    simp only [Bool.and_eq_true, List.all_eq_true] at h4
    obtain ⟨⟨h4, h5⟩, h6⟩ := h4
    rcases Nat.lt_or_eq_of_le h2 with h2 | rfl
    swap
    · exact h4
    cases hc : (cutOf q).isNone with
    | false =>
      have h7 : q ∈ headList := by
        have := List.all_eq_true.1 heads_all _ (List.mem_range.2 (Nat.lt_trans hq (by decide : tlen < len)))
        rw [hc] at this; simpa using this
      have := h6 q h7
      simpa [blt_dec, h2, h3] using this
    | true =>
      unfold potX
      rw [ht, Option.isNone_iff_eq_none.1 hc]
      have h8 : tab l (q - 1) = some x := tab_eq h.1 h1 (by omega) (by omega)
      have h9 : wt w (q - 1) = 0 := wt_zero fun y hy he => by
        have := h5 y hy
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, ble_dec, blt_dec, decide_eq_false_iff_not] at this
        omega
      simp only [List.all_cons, List.all_nil, h8, h9, Int.add_zero, decide_true, Bool.true_or, Bool.and_self]
      rw [show Nat.beq q 0 = false by rw [beq_dec]; exact decide_eq_false (by omega)]; rfl

variable {k : Job} {C : Calls} {W : World k C} {t : Thread k} {i j K n : Nat}
namespace World
/-- The thread never goes the ways `X`. -/
def Shuns (W : World k C) (t : Thread k) (X : List (Nat × Nat)) : Prop := ∀ x ∈ X, ∀ i < (W.runs t).length, W.Past t i → W.pc t i = x.1 → W.pc t (i + 1) = x.2 → False
theorem shuns_nil : W.Shuns t [] := fun _ h => by cases h

/-- **The weighed visits of a thread** of a role of `m` are what the table says. -/
theorem potX_at {X : List (Nat × Nat)} {δ : Nat → Option Int} {w : List (Nat × Int)} {m : Nat} (ok : ∀ q < tlen, potX X δ w m q = true) (hm : m.testBit (2 * wp t + rk t) = true) (hX : W.Shuns t X) :
    ∀ {i}, i ≤ (W.runs t).length → W.Past t i → ∀ {a}, W.pc t i < tlen → δ (W.pc t i) = some a → weigh (W.st t) w i = a := by
  have T := W.way t
  intro i
  induction i with
  | zero =>
    intro hi _ a hl h
    have hp : W.pc t 0 = 0 := by have h1 : W.pc t 0 = _ := T.pc0; have := T.code.cases; unfold tlen at hl; omega
    have := ok _ hl
    unfold potX at this
    rw [h, hp] at this
    simp only [Nat.beq_refl, Bool.cond_true, Bool.and_eq_true, decide_eq_true_eq] at this
    rw [this.1]; exact zero_weigh fun K _ => rfl
  | succ i ih =>
    intro hi hp a hl h
    have h1 := ok (W.pc t (i + 1)) hl
    unfold potX at h1
    rw [h] at h1
    simp only at h1
    cases h0 : Nat.beq (W.pc t (i + 1)) 0 with
    | true =>
      rw [h0, Bool.cond_true, Bool.and_eq_true, decide_eq_true_eq] at h1
      rw [h1.1]
      rw [Nat.beq_eq] at h0
      have hs : skip (env k t) = i + 1 := by
        have h3 := T.skip_le hi hl
        by_contra h4
        rcases T.goes (i := i) (by omega) with h2 | ⟨h2, -⟩
        · have := T.code.cases; have h2 : W.pc t (i + 1) = _ := h2; omega
        · have := predT_ok (T.lt_text (i := i) (by omega) (by omega)) h2 (by rw [show (W.st t (i + 1)).pc = 0 from h0]; rfl)
          rw [show (W.st t (i + 1)).pc = 0 from h0] at this; exact absurd this (by rw [show predT 0 = [] by decide +kernel]; simp)
      refine zero_weigh fun K hK => T.cnt_skip ?_ hs.ge hi
      obtain ⟨⟨K, b⟩, h5, rfl⟩ := List.mem_map.1 hK
      simpa [blt_dec] using List.all_eq_true.1 h1.2 _ h5
    | false =>
    obtain ⟨hsk, hc⟩ := T.came (i := i) (by omega) hl (fun h => by rw [show W.pc t (i + 1) = 0 from h] at h0; cases h0)
    rw [h0, Bool.cond_false, List.all_eq_true] at h1
    have hl' : W.pc t i < tlen := T.lt_text hsk (by omega)
    have h4 := h1 _ hc
    rw [Bool.or_eq_true, Bool.or_eq_true] at h4
    rcases h4 with (h4 | h4) | h4
    · split at h4
      · rename_i b hb
        rw [decide_eq_true_eq] at h4
        rw [weigh_succ, ih (by omega) (hp.mono (by omega)) hl' hb, h4]
      · cases h4
    · exfalso
      rw [Bool.not_eq_true', Bool.or_eq_false_iff, blt_dec, decide_eq_false_iff_not, Bool.not_eq_false', Nat.beq_eq] at h4
      have h24 : 24 ≤ W.pc t i := Nat.le_of_not_lt h4.1
      have h24' : 24 ≤ W.pc t (i + 1) := T.past23 (i := i) hsk (by omega) h24 (Nat.le_succ i) hi
      have r1 := (fit (W := W) (t := t) (i := i) (by omega) (hp.mono (by omega)) ⟨h24, hl'⟩).2
      have r2 := (fit (W := W) (t := t) hi hp ⟨h24', hl⟩).2
      have := congrArg (Nat.testBit · (2 * wp t + rk t)) h4.2
      rw [show Nat.land (Nat.land (roleAt (W.st t i).pc) (roleAt (W.pc t (i + 1)))) m = (roleAt (W.st t i).pc &&& roleAt (W.pc t (i + 1))) &&& m from rfl] at this
      simp only [Nat.testBit_and, r1, r2, hm, Nat.zero_testBit] at this
      exact absurd this (by simp)
    · exfalso
      obtain ⟨x, h5, h6⟩ := List.any_eq_true.1 h4
      rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h6
      exact hX x h5 i (by omega) (hp.mono (by omega)) h6.1.symm h6.2.symm

theorem cnt_at {X : List (Nat × Nat)} {l : List (Nat × Nat × Int)} {m a : Nat} (ok : tabX m X l [(K, 1)] = true) (hm : m.testBit (2 * wp t + rk t) = true) (hX : W.Shuns t X) (hi : i < (W.runs t).length) (hp : W.Past t i) (h : tab l (W.pc t i) = some (a : Int)) (hl : W.pc t i < 6503 := by omega) : cnt (W.st t) K i = a := by
  have := potX_at (tabX_all ok) hm hX hi.le hp hl h
  simp [weigh] at this; omega

/-- **Whoever stands for good** elsewhere than at the waits `L` has been at line `K`, or is there. -/
theorem stand_ahead {X : List (Nat × Nat)} {l : List (Nat × Nat × Int)} {m : Nat} {L : List Nat} (ok : (tabX m X l [(K, 1)] && aheadOk m l K L) = true) (hm : m.testBit (2 * wp t + rk t) = true) (hX : W.Shuns t X) (hs : W.Stands t i) (hL : W.Rests t i → W.pc t i ∉ L) :
    0 < cnt (W.st t) K i ∨ W.pc t i = K ∧ cnt (W.st t) K i = 0 := by
  unfold aheadOk at ok
  rw [Bool.and_eq_true, Bool.and_eq_true] at ok
  obtain ⟨s1, s2⟩ := stand_ls
  have hw : W.Rests t i → waitK (line (W.pc t i)).2 = true := fun ⟨_, _, h, hno⟩ => (h.wait hno).1
  have hp : W.pc t i ∈ standLs := by
    rcases hs with h | h
    · have := List.all_eq_true.1 s1 _ (List.mem_range.2 ((W.way t).pc_lt (Stands.lt (.inl h))))
      rw [show waitK (line (W.st t i).pc).2 = true from hw h] at this
      simpa [Nat.beq_eq] using this
    · rw [h.2.2]; exact s2
  have h24 : 24 ≤ W.pc t i ∧ W.pc t i < 6503 := (by decide : ∀ p ∈ standLs, 24 ≤ p ∧ p < 6503) _ hp
  have h1 := List.all_eq_true.1 ok.2.2 _ hp
  rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with (h1 | h1) | h1
  · exfalso
    obtain ⟨x, h2, h3⟩ := List.any_eq_true.1 h1
    rw [Nat.beq_eq] at h3
    rcases hs with h | h
    · exact hL h (h3 ▸ h2)
    · have h4 := ok.2.1
      rw [show W.pc t i = 6486 from h.2.2] at h1
      rw [h1] at h4; cases h4
  · split at h1
    · rename_i h2; exact .inr ⟨h2, cnt_at (a := 0) ok.1 hm hX hs.lt hs.past h1 h24.2⟩
    · exact .inl (by rw [cnt_at (a := 1) ok.1 hm hX hs.lt hs.past h1 h24.2]; exact Nat.one_pos)
  · exfalso
    have r1 := role hs.lt hs.past h24
    have := congrArg (Nat.testBit · (2 * wp t + rk t)) (Nat.beq_eq.symm ▸ h1 : Nat.land (roleAt (W.pc t i)) m = 0)
    rw [show Nat.land (roleAt (W.pc t i)) m = roleAt (W.pc t i) &&& m from rfl] at this
    simp only [Nat.testBit_and, r1, hm, Nat.zero_testBit] at this
    exact absurd this (by simp)
end World
end Lachesis.MegaMoeEightGpus
