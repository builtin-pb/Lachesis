import Kernels.MegaMoeEightGpus.OwnCross

/-! # The turns in which a warp pulls rows

A warp pulls one row at a time, in lines 544 to 781. Its turns are counted by line 777, where its lanes meet at the end of one. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- The visits before of the line that ends a turn. -/
abbrev trn {k : Job} {C : Calls} (W : World k C) (t : Thread k) (i : Nat) : Nat := cnt (W.st t) 777 i

/-- Lines that one lane comes to, and where it was elected: the copy into the warp's place and its arrival; the wait and the copy out; the addition to the tile's count. -/
def loneLs : List (Nat × Nat) := [(680, 662), (681, 662), (753, 726), (757, 726), (776, 765)]
theorem lones_ok : (loneLs.all fun (p, K) => soleOk K p && straightOk K p && together K && sharedVar (ans K 0) && Nat.blt (K + 1) p && (line K).2.mask.isSome && !(Nat.ble K 777 && Nat.blt 777 p) && Nat.blt K tlen) = true := by decide +kernel

theorem p662 : ∀ q < tlen, potOk (tab [(0, 663, 0), (663, 778, 1), (778, 792, 0), (6487, 6492, 0)]) [(662, 1), (777, -1)] q = true := tab_ok (by decide +kernel)
theorem p726 : ∀ q < tlen, potOk (tab [(0, 727, 0), (727, 778, 1), (778, 792, 0), (6487, 6492, 0)]) [(726, 1), (777, -1)] q = true := tab_ok (by decide +kernel)
theorem p765 : ∀ q < tlen, potOk (tab [(0, 766, 0), (766, 778, 1), (778, 792, 0), (6487, 6492, 0)]) [(765, 1), (777, -1)] q = true := tab_ok (by decide +kernel)
/-- Only the first four warps come there. -/
theorem pull_role : ((List.range 238).all fun j => Nat.beq (roleAt (544 + j) / 2 ^ 8) 0) = true := by decide +kernel

variable {k : Job} {C : Calls} {W : World k C}

theorem Way.cnt_same {e : Env Nat Loc} {rs : List Rec} {z : State} {st : Nat → State} {ρ : Nat → Valuation} (_ : Way e rs z st ρ) {K j i : Nat} (h : j ≤ i) (hn : ∀ m, j ≤ m → m < i → (st m).pc ≠ K) : cnt st K j = cnt st K i := by
  induction i with
  | zero => rw [show j = 0 by omega]
  | succ i ih =>
    rcases Nat.lt_or_eq_of_le h with h1 | rfl
    · simp only [cnt, hn i (by omega) (by omega), ite_false, Nat.add_zero]
      exact ih (by omega) fun m h2 h3 => hn m h2 (by omega)
    · rfl

namespace World
theorem pull_warp {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 544 ≤ W.pc t i ∧ W.pc t i < 782) : wp t < 4 := by
  have h1 := role hi hp (by omega)
  have h2 := List.all_eq_true.1 pull_role (W.pc t i - 544) (List.mem_range.2 (by omega))
  rw [show 544 + (W.pc t i - 544) = W.pc t i by omega, Nat.beq_eq] at h2
  by_contra h3
  have h4 : roleAt (W.pc t i) < 2 ^ 8 := by omega
  rw [Nat.testBit_lt_two_pow (h4.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))] at h1; cases h1

/-- Where the lane that stands at one of these lines was elected, and in which turn. -/
theorem lone_at {t : Thread k} {i p K : Nat} (hx : (p, K) ∈ loneLs) (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) :
    K < p ∧ p - K ≤ i ∧ W.pc t (i - (p - K)) = K ∧ W.ρ t (i - (p - K) + 1) (ans K 0) = ln t ∧ trn W t (i - (p - K)) = trn W t i ∧ cnt (W.st t) K (i - (p - K)) = trn W t i := by
  have h := List.all_eq_true.1 lones_ok _ hx
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, blt_dec, ble_dec, decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  obtain ⟨a1, a2, a3, -, a5, -⟩ := sole hi hpc (W.clean hp) h1
  have T := W.way t
  have hj : i - (p - K) ≤ (W.runs t).length := by omega
  have e1 : trn W t (i - (p - K)) = trn W t i := T.cnt_same (Nat.sub_le ..) fun m m1 m2 hm => by
    have hh : headOf p ≤ K := by
      unfold soleOk at h1; split at h1
      · simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h1; exact h1.1.1.2
      · cases h1
    have hpl : p < len := by rw [← hpc]; exact T.pc_lt hi
    obtain ⟨-, b1, -⟩ := T.at_ (q := K + (m - (i - (p - K)))) hi.le hpc hpl (by omega) (by omega)
    rw [show i - (p - (K + (m - (i - (p - K))))) = m by omega, hm] at b1
    omega
  refine ⟨a1, a2, a3, a5, e1, ?_⟩
  rw [← e1]
  have pot : ∀ {δ : Nat → Option Int}, (∀ q < tlen, potOk δ [(K, 1), (777, -1)] q = true) → δ K = some 0 → cnt (W.st t) K (i - (p - K)) = trn W t (i - (p - K)) := fun h h' => by
    have := T.pot h hj (by rw [show (W.st t _).pc = K from a3]; exact h8) (by rw [show (W.st t _).pc = K from a3]; exact h')
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; unfold trn; omega
  clear h1 h2 h3 h4 h5 h6 h7 a1 a2 a5 e1 hpc
  simp only [loneLs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact pot p662 (by decide)
  · exact pot p662 (by decide)
  · exact pot p726 (by decide)
  · exact pot p726 (by decide)
  · exact pot p765 (by decide)

/-- Mates elected at one line for the same time are one lane, there once. -/
theorem elected_one {t u : Thread k} (hm : Mate t u) {K i j : Nat} (tK : together K = true) (sK : sharedVar (ans K 0) = true) (hK : ∃ x c m, line K = (none, .elect x c m)) (hi : i < (W.runs t).length) (hj : j < (W.runs u).length) (hp : W.Past t (i + 1)) (hp' : W.Past u (j + 1)) (h1 : W.pc t i = K) (h2 : W.pc u j = K)
    (hc : cnt (W.st t) K i = cnt (W.st u) K j) (e1 : W.ρ t (i + 1) (ans K 0) = ln t) (e2 : W.ρ u (j + 1) (ans K 0) = ln u) : t = u ∧ i = j := by
  obtain ⟨x, c, m, hl⟩ := hK
  have hkm : (line K).2.mask.isSome := by rw [hl]; rfl
  have hme := same_visit hm tK hkm hi hj hp hp' h1 h2 hc
  obtain ⟨-, -, h6⟩ := (prem W).alike hm hi hj (hp.mono (Nat.le_succ i)) (hp'.mono (Nat.le_succ j)) (W.clean hp) (W.clean hp') (by rw [h1]; exact hkm) (by rw [h2]; exact hkm) trivial hme
  rw [h1] at h6
  have h7 := h6 0 x (by rw [hl]; rfl) sK
  have h8 := (W.way t).gave hi (k := 0) (r := x) (by rw [show (W.st t i).pc = K from h1, hl]; rfl) (by decide)
  have h9 := (W.way u).gave hj (k := 0) (r := x) (by rw [show (W.st u j).pc = K from h2, hl]; rfl) (by decide)
  rw [show (W.st t i).pc = K from h1, h7] at h8
  rw [show (W.st u j).pc = K from h2] at h9
  obtain rfl := hm.eq (e1.symm.trans (h8.trans (h9.symm.trans e2)))
  exact ⟨rfl, (W.way t).visit_eq h1 h2 hc⟩

theorem sole_elect {K p : Nat} (ok : soleOk K p = true) : ∃ x c m, line K = (none, .elect x c m) := by
  obtain ⟨x, c, _, m, _, h, -⟩ := sole_lines ok; exact ⟨x, c, m, h⟩

/-- **One lane of a warp comes to such a line in a turn, and once.** -/
theorem lone_one {t u : Thread k} (hm : Mate t u) {i j p K : Nat} (hx : (p, K) ∈ loneLs) (hi : i < (W.runs t).length) (hj : j < (W.runs u).length) (hp : W.Past t i) (hp' : W.Past u j) (h1 : W.pc t i = p) (h2 : W.pc u j = p) (hn : trn W t i = trn W u j) : t = u ∧ i = j := by
  obtain ⟨a1, a2, a3, a4, -, a6⟩ := lone_at hx hi hp h1
  obtain ⟨b1, b2, b3, b4, -, b6⟩ := lone_at hx hj hp' h2
  have h := List.all_eq_true.1 lones_ok _ hx
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨c1, -⟩, c3⟩, c4⟩, -⟩, -⟩, -⟩, -⟩ := h
  obtain ⟨rfl, h3⟩ := elected_one hm c3 c4 (sole_elect c1) (by omega) (by omega) (hp.mono (by omega)) (hp'.mono (by omega)) a3 b3 (a6.trans (hn.trans b6.symm)) a4 b4
  exact ⟨rfl, by omega⟩
end World
end Lachesis.MegaMoeEightGpus
