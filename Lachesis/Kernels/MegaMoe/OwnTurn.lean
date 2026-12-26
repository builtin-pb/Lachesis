import Kernels.MegaMoe.OwnCross
import Kernels.MegaMoe.Late

/-! # The turns in which a warp pulls rows

A warp pulls two rows at a time in lines 685 to 846, and a last one alone in lines 423 to 574. Its turns are counted by line 846. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- The visits before of the line that ends a turn. -/
abbrev trn {k : KLaunch} {d : KDecoded} {C : Call} (W : World k d C) (t : Thread k) (i : Nat) : Nat := cnt (W.st t) 846 i

/-- Lines that one lane comes to, and where it was elected; the first of a last row, the others of two rows. -/
def lone1 : List (Nat × Nat) := [(438, 429), (457, 451), (533, 526), (537, 526), (551, 545)]
def lone2 : List (Nat × Nat) := [(700, 691), (716, 707), (727, 721), (800, 793), (804, 793), (819, 812), (823, 812)]
theorem lones_ok : ((lone1 ++ lone2).all fun (p, K) => soleOk K p && straightOk K p && together K && Nat.blt (K + 1) p && (line K).2.mask.isSome && !(Nat.ble K 846 && Nat.blt 846 p) && Nat.blt K len) = true := by decide +kernel

theorem s429 : ∀ q < len, potOk (tab [(0, 430, 0), (616, 852, 0), (5924, 5929, 0)]) [(429, 1)] q = true := tab_ok (by decide +kernel)
theorem s451 : ∀ q < len, potOk (tab [(0, 452, 0), (616, 852, 0), (5924, 5929, 0)]) [(451, 1)] q = true := tab_ok (by decide +kernel)
theorem s526 : ∀ q < len, potOk (tab [(0, 527, 0), (616, 852, 0), (5924, 5929, 0)]) [(526, 1)] q = true := tab_ok (by decide +kernel)
theorem s545 : ∀ q < len, potOk (tab [(0, 546, 0), (616, 852, 0), (5924, 5929, 0)]) [(545, 1)] q = true := tab_ok (by decide +kernel)
theorem p691 : ∀ q < len, potOk (tab [(0, 552, 0), (616, 692, 0), (692, 847, 1), (847, 852, 0), (5924, 5929, 0)]) [(691, 1), (846, -1)] q = true := tab_ok (by decide +kernel)
theorem p707 : ∀ q < len, potOk (tab [(0, 552, 0), (616, 708, 0), (708, 847, 1), (847, 852, 0), (5924, 5929, 0)]) [(707, 1), (846, -1)] q = true := tab_ok (by decide +kernel)
theorem p721 : ∀ q < len, potOk (tab [(0, 552, 0), (616, 722, 0), (722, 847, 1), (847, 852, 0), (5924, 5929, 0)]) [(721, 1), (846, -1)] q = true := tab_ok (by decide +kernel)
theorem p793 : ∀ q < len, potOk (tab [(0, 552, 0), (616, 794, 0), (794, 847, 1), (847, 852, 0), (5924, 5929, 0)]) [(793, 1), (846, -1)] q = true := tab_ok (by decide +kernel)
theorem p812 : ∀ q < len, potOk (tab [(0, 552, 0), (616, 813, 0), (813, 847, 1), (847, 852, 0), (5924, 5929, 0)]) [(812, 1), (846, -1)] q = true := tab_ok (by decide +kernel)
/-- The first meeting of either kind of turn. -/
theorem p686 : ∀ q < len, potOk (tab [(0, 552, 0), (616, 687, 0), (687, 847, 1), (847, 852, 0), (5924, 5929, 0)]) [(686, 1), (846, -1)] q = true := tab_ok (by decide +kernel)
theorem s424 : ∀ q < len, potOk (tab [(0, 425, 0), (425, 575, 1), (616, 852, 0), (5924, 5929, 0)]) [(424, 1)] q = true := tab_ok (by decide +kernel)
theorem singleDom : domOk 424 [(425, 575)] = true := by decide +kernel
theorem pairDom : domOk 686 [(687, 847)] = true := by decide +kernel
/-- Only the first four warps come there. -/
theorem pull_role : ((List.range 455).all fun j => Nat.beq (roleAt (395 + j) / 2 ^ 8) 0) = true := by decide +kernel

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem Way.cnt_same {e : Env Nat Loc} {rs : List Rec} {z : State} {st : Nat → State} {ρ : Nat → Valuation} (_ : Way e rs z st ρ) {K j i : Nat} (h : j ≤ i) (hn : ∀ m, j ≤ m → m < i → (st m).pc ≠ K) : cnt st K j = cnt st K i := by
  induction i with
  | zero => rw [show j = 0 by omega]
  | succ i ih =>
    rcases Nat.lt_or_eq_of_le h with h1 | rfl
    · simp only [cnt, hn i (by omega) (by omega), ite_false, Nat.add_zero]
      exact ih (by omega) fun m h2 h3 => hn m h2 (by omega)
    · rfl

namespace World
theorem pull_warp {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 395 ≤ W.pc t i ∧ W.pc t i < 850) : wp t < 4 := by
  have h1 := role hi hp (by omega)
  have h2 := List.all_eq_true.1 pull_role (W.pc t i - 395) (List.mem_range.2 (by omega))
  rw [show 395 + (W.pc t i - 395) = W.pc t i by omega, Nat.beq_eq] at h2
  by_contra h3
  have h4 : roleAt (W.pc t i) < 2 ^ 8 := by omega
  rw [Nat.testBit_lt_two_pow (h4.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))] at h1; cases h1

/-- Where the lane that stands at one of these lines was elected, and in which turn. -/
theorem lone_at {t : Thread k} {i p K : Nat} (hx : (p, K) ∈ lone1 ++ lone2) (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) :
    K < p ∧ p - K ≤ i ∧ W.pc t (i - (p - K)) = K ∧ trn W t (i - (p - K)) = trn W t i ∧ (cnt (W.st t) K (i - (p - K)) = 0 ∧ (p, K) ∈ lone1 ∨ cnt (W.st t) K (i - (p - K)) = trn W t i ∧ (p, K) ∈ lone2) := by
  have h := List.all_eq_true.1 lones_ok _ hx
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, blt_dec, ble_dec, decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  obtain ⟨a1, a2, a3, -⟩ := sole hi hpc (W.clean hp) h1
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
  refine ⟨a1, a2, a3, e1, ?_⟩
  rw [← e1]
  have pot : ∀ {δ : Nat → Option Int} {w : List (Nat × Int)}, (∀ q < len, potOk δ w q = true) → δ K = some 0 → weigh (W.st t) w (i - (p - K)) = 0 := fun h h' =>
    T.pot h hj (by rw [show (W.st t _).pc = K from a3]; exact h8) (by rw [show (W.st t _).pc = K from a3]; exact h')
  rcases List.mem_append.1 hx with hx | hx
  · refine .inl ⟨?_, hx⟩
    clear h1 h2 h3 h5 h6 h7 a1 a2 e1 hpc
    simp only [lone1, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := pot s429 (by decide); simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
    · have := pot s451 (by decide); simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
    · have := pot s526 (by decide); simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
    · have := pot s526 (by decide); simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
    · have := pot s545 (by decide); simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
  · refine .inr ⟨?_, hx⟩
    clear h1 h2 h3 h5 h6 h7 a1 a2 e1 hpc
    simp only [lone2, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := pot p691 (by decide); simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; unfold trn; omega
    · have := pot p707 (by decide); simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; unfold trn; omega
    · have := pot p721 (by decide); simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; unfold trn; omega
    · have := pot p793 (by decide); simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; unfold trn; omega
    · have := pot p793 (by decide); simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; unfold trn; omega
    · have := pot p812 (by decide); simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; unfold trn; omega
    · have := pot p812 (by decide); simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; unfold trn; omega

/-- **One lane of a warp comes to such a line in a turn, and once.** -/
theorem lone_one {t u : Thread k} (hm : Mate t u) {i j p K : Nat} (hx : (p, K) ∈ lone1 ++ lone2) (hi : i < (W.runs t).length) (hj : j < (W.runs u).length) (hp : W.Past t i) (hp' : W.Past u j) (h1 : W.pc t i = p) (h2 : W.pc u j = p) (hn : trn W t i = trn W u j) : t = u ∧ i = j := by
  obtain ⟨a1, a2, a3, -, a6⟩ := lone_at hx hi hp h1
  obtain ⟨b1, b2, b3, -, b6⟩ := lone_at hx hj hp' h2
  have h := List.all_eq_true.1 lones_ok _ hx
  simp only [Bool.and_eq_true] at h
  have c1 := h.1.1.1.1.1.1
  have hc : cnt (W.st t) K (i - (p - K)) = cnt (W.st u) K (j - (p - K)) := by
    have dis : (p, K) ∈ lone1 → (p, K) ∈ lone2 → False := by
      clear * -
      intro h1 h2
      exact (by decide : ∀ x ∈ lone1, x ∉ lone2) _ h1 h2
    rcases a6 with ⟨a6, a7⟩ | ⟨a6, a7⟩ <;> rcases b6 with ⟨b6, b7⟩ | ⟨b6, b7⟩
    · rw [a6, b6]
    · exact (dis a7 b7).elim
    · exact (dis b7 a7).elim
    · rw [a6, b6, hn]
  obtain rfl := W.same_lane hm (sole_led hi h1 (W.clean hp) c1) (sole_led hj h2 (W.clean hp') c1)
  have h3 := (W.way t).visit_eq a3 b3 hc
  exact ⟨rfl, by omega⟩

/-- Where a thread in a turn's body began it. -/
theorem began {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (h : 425 ≤ W.pc t i ∧ W.pc t i < 575 ∨ 687 ≤ W.pc t i ∧ W.pc t i < 847) :
    ∃ j < i, W.pc t j = (if W.pc t i < 575 then 424 else 686) ∧ trn W t j = trn W t i := by
  have T := W.way t
  have fin : ∀ {H a b : Nat}, domOk H [(a, b)] = true → a ≤ W.pc t i → W.pc t i < b → H ≠ 846 → b ≤ 847 → ∃ j < i, W.pc t j = H ∧ trn W t j = trn W t i := fun {H a b} hd h1 h2 h3 h4 => by
    obtain ⟨j, j1, j2, j3⟩ := T.since_dom hd hi.le (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact ⟨h1, h2⟩) (T.pc_lt hi)
    refine ⟨j, j1, j2, T.cnt_same j1.le fun m m1 m2 hm => ?_⟩
    rcases Nat.lt_or_eq_of_le m1 with m1 | rfl
    · -- the turn's last line leads out of the body
      have g1 := j3 m m1 (by omega)
      have g2 := j3 (m + 1) (by omega) m2
      rcases T.goes (i := m) (by omega) with g3 | ⟨g3, -⟩
      · rw [g3] at g2
        simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at g2
        unfold len at g2; omega
      · rw [hm, show Warp.succs 846 (line 846).1 (line 846).2 = [847] by decide +kernel, List.mem_singleton] at g3
        rw [g3] at g2
        simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at g2; omega
    · exact h3 (j2.symm.trans hm)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ite_eq_left h2]; exact fin singleDom h1 h2 (by decide) (by decide)
  · rw [ite_eq_right (by omega)]; exact fin pairDom h1 h2 (by decide) (by decide)

/-- **The lanes of a warp are in one kind of turn.** -/
theorem one_kind {t u : Thread k} (hm : Mate t u) {i j : Nat} (hi : i < (W.runs t).length) (hj : j < (W.runs u).length) (hp : W.Past t i) (hp' : W.Past u j) (h1 : 425 ≤ W.pc t i ∧ W.pc t i < 575) (h2 : 687 ≤ W.pc u j ∧ W.pc u j < 847) (hn : trn W t i = trn W u j) : False := by
  obtain ⟨a, a1, a2, a3⟩ := began hi (.inl h1)
  obtain ⟨b, b1, b2, b3⟩ := began hj (.inr h2)
  rw [ite_eq_left h1.2] at a2
  rw [ite_eq_right (by omega)] at b2
  have m1 : (line (W.pc t a)).2.mask.isSome := by rw [a2]; decide +kernel
  have m2 : (line (W.pc u b)).2.mask.isSome := by rw [b2]; decide +kernel
  have T := W.way t; have U := W.way u
  have t686 : (cnt (W.st t) 686 a : Int) = trn W t a := by
    have := T.pot p686 (i := a) (by omega) (a := 0) (T.pc_lt (by omega)) (by rw [show (W.st t a).pc = 424 from a2]; decide)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; unfold trn; omega
  have u686 : (cnt (W.st u) 686 b : Int) = trn W u b := by
    have := U.pot p686 (i := b) (by omega) (a := 0) (U.pc_lt (by omega)) (by rw [show (W.st u b).pc = 686 from b2]; decide)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; unfold trn; omega
  have u424 : cnt (W.st u) 424 b = 0 := by
    have := U.pot s424 (i := b) (by omega) (a := 0) (U.pc_lt (by omega)) (by rw [show (W.st u b).pc = 686 from b2]; decide)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
  rcases Nat.lt_trichotomy (W.st t a).meets (W.st u b).meets with h | h | h
  · have k1 := meets_next (u := t) (j := a) (by omega) (hp.mono (by omega)) m1
    have k2 := behind_cnt hm.symm (F := a + 1) (show b < _ by omega) (show a + 1 ≤ _ by omega) (hp'.mono b1.le) (hp.mono (by omega)) m2 (by omega) (K := 424) (by decide +kernel)
    simp only [cnt, show (W.st t a).pc = 424 from a2, ite_true] at k2; omega
  · have := (at_meet hm (show a < _ by omega) (show b < _ by omega) (hp.mono a1.le) (hp'.mono b1.le) m1 m2 h).1
    rw [a2, b2] at this; cases this
  · have k1 := meets_next (u := u) (j := b) (by omega) (hp'.mono (by omega)) m2
    have k2 := behind_cnt hm (F := b + 1) (show a < _ by omega) (show b + 1 ≤ _ by omega) (hp.mono a1.le) (hp'.mono (by omega)) m1 (by omega) (K := 686) (by decide +kernel)
    simp only [cnt, show (W.st u b).pc = 686 from b2, ite_true] at k2; omega
end World
end Lachesis.MegaMoe
