import Kernels.MegaMoe.StageR
import Kernels.MegaMoe.Behind

/-! # One lane of a warp does a step's work -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

/-- A line that one lane of its warp comes to, and the line that elects the lane. -/
def electL : List (Nat × Nat) := [(1518, 1504), (1522, 1504), (1523, 1504), (1777, 1763), (1782, 1763), (1784, 1763), (1817, 1802), (1822, 1802), (1824, 1802), (1857, 1842), (1862, 1842), (1864, 1842), (1897, 1882), (1902, 1882), (1904, 1882),
  (2485, 2477), (2487, 2477), (2512, 2504), (2514, 2504), (2539, 2531), (2541, 2531), (2566, 2558), (2568, 2558), (2209, 2202), (2306, 2299)]
theorem elects_ok : (electL.all fun (p, K) => soleOk K p && Nat.ble 24 K && Nat.blt K p && sharedVar (ans K 0) && (line K).2.mask.isSome) = true := by decide +kernel
/-- The elections of a warp's steps. -/
def elLs (w r : Nat) : List Nat := bif Nat.beq w 4 then [1504] else bif Nat.beq w 5 then [1763, 1802, 1842, 1882] else bif Nat.beq r 0 then [2202, 2299] else [2477, 2504, 2531, 2558]

/-- An election follows the wait of its step. -/
def elT (w r : Nat) : List (Nat × Nat × Int) := bif Nat.beq w 4 then [(0, 248, 0), (1170, 1174, 0), (1367, 1501, 0), (1501, 1505, 1), (1505, 1555, 0)]
  else bif Nat.beq w 5 then [(0, 248, 0), (1170, 1176, 0), (1177, 1184, 0), (1555, 1760, 0), (1760, 1764, 1), (1764, 1799, 0), (1799, 1803, 1), (1803, 1839, 0), (1839, 1843, 1), (1843, 1879, 0), (1879, 1883, 1), (1883, 1917, 0)]
  else bif Nat.beq r 0 then [(0, 248, 0), (1170, 1172, 0), (1184, 1186, 0), (1921, 1923, 0), (1928, 2136, 0), (2136, 2203, 1), (2203, 2235, 0), (2235, 2300, 1), (2300, 2331, 0)]
  else [(0, 248, 0), (1170, 1172, 0), (1184, 1186, 0), (1921, 1928, 0), (2348, 2474, 0), (2474, 2478, 1), (2478, 2501, 0), (2501, 2505, 1), (2505, 2528, 0), (2528, 2532, 1), (2532, 2555, 0), (2555, 2559, 1), (2559, 2580, 0)]
def elW (w r : Nat) : List (Nat × Int) := (stLs w r).map (·, 1) ++ (elLs w r).map (·, -1)
def elOk (w r : Nat) : Bool := ((elT w r).map fun (a, b, _) => (a, b)).all fun (a, b) => (List.range (b - a)).all fun j => potOk (tab (elT w r)) (elW w r) (a + j)
theorem el4 : elOk 4 0 = true := by decide +kernel
theorem el5 : elOk 5 0 = true := by decide +kernel
theorem el6 : elOk 6 0 = true := by decide +kernel
theorem el7 : elOk 6 1 = true := by decide +kernel
/-- Who comes to an election, and where it stands in the table. -/
theorem el_roles : (electL.all fun (_, K) => (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt K).testBit (2 * w + r) || (Nat.ble 4 w && Nat.ble w 6 && (elLs w r).any (Nat.beq K) && decide (tab (elT w r) K = some 1))) = true := by decide +kernel
/-- After an election no more waits before the line. -/
theorem el_acts : (electL.all fun (p, K) => (List.range (p - K)).all fun j => [1500, 5879, 5889, 5899, 5909, 5919, 1759, 1798, 1838, 1878, 2135, 2234, 2473, 2500, 2527, 2554].all fun q => !Nat.beq (K + j) q) = true := by decide +kernel

theorem weigh_app (st : Nat → State) (i : Nat) (a b : List (Nat × Int)) : weigh st (a ++ b) i = weigh st a i + weigh st b i := by
  simp [weigh, List.map_append, List.sum_append]
theorem cntL_cons {K : Nat} {L : List Nat} (h : K ∉ L) (st : Nat → State) : ∀ i, cntL (K :: L) st i = cnt st K i + cntL L st i
  | 0 => rfl
  | i + 1 => by
    simp only [cntL, cnt, cntL_cons h st i, List.mem_cons]
    by_cases h1 : (st i).pc = K
    · simp [h1, h]; omega
    · simp [h1]; omega
theorem cntL_weigh {L : List Nat} (h : L.Nodup) (x : Int) (st : Nat → State) (i : Nat) : weigh st (L.map (·, x)) i = x * (cntL L st i : Int) := by
  induction L with
  | nil =>
    have : cntL [] st i = 0 := by induction i with
      | zero => rfl
      | succ i ih => simp [cntL, ih]
    simp [weigh, this]
  | cons K L ih =>
    rw [List.nodup_cons] at h
    have := ih h.2
    rw [cntL_cons h.1]
    simp only [weigh, List.map_cons, List.sum_cons] at this ⊢
    rw [this]; push_cast; ring

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}
namespace World

/-- **Two mates that have come to these meetings equally often are at one.** -/
theorem nth_meeting {L : List Nat} (hN : L.Nodup) (hL : ∀ K ∈ L, K < len ∧ (line K).2.mask.isSome) {t u : Thread k} (hm : Mate t u) {i i' : Nat} (hi : i < (W.runs t).length) (hi' : i' < (W.runs u).length) (hp : W.Past t (i + 1)) (hp' : W.Past u (i' + 1))
    (h : W.pc t i ∈ L) (h' : W.pc u i' ∈ L) (he : cntL L (W.st t) i = cntL L (W.st u) i') : (W.st t i).meets = (W.st u i').meets := by
  have le : ∀ {L : List Nat}, L.Nodup → (∀ K ∈ L, K < len ∧ (line K).2.mask.isSome) → ∀ {t u : Thread k}, Mate t u → ∀ {i F : Nat}, i < (W.runs t).length → F ≤ (W.runs u).length → W.Past t i → W.Past u F → (line (W.pc t i)).2.mask.isSome → (W.st u F).meets ≤ (W.st t i).meets → cntL L (W.st u) F ≤ cntL L (W.st t) i := by
    intro L hN hL t u hm i F h1 h2 h3 h4 h5 h6
    induction L with
    | nil => have : ∀ (st : Nat → State) i, cntL [] st i = 0 := fun st i => by induction i with
        | zero => rfl
        | succ i ih => simp [cntL, ih]
             rw [this, this]
    | cons K L ih =>
      rw [List.nodup_cons] at hN
      rw [cntL_cons hN.1, cntL_cons hN.1]
      have a1 := ih hN.2 (fun K hK => hL K (List.mem_cons_of_mem _ hK))
      have a2 := behind_cnt hm h1 h2 h3 h4 h5 h6 (K := K) (meets_tog (hL K (List.mem_cons_self ..)).1 (hL K (List.mem_cons_self ..)).2)
      omega
  have key : ∀ {t u : Thread k}, Mate t u → ∀ {i i' : Nat}, i < (W.runs t).length → i' < (W.runs u).length → W.Past t (i + 1) → W.Past u (i' + 1) → W.pc t i ∈ L → W.pc u i' ∈ L → cntL L (W.st t) i = cntL L (W.st u) i' → ¬(W.st u i').meets < (W.st t i).meets := by
    intro t u hm i i' hi hi' hp hp' h h' he hlt
    have h1 := meets_next hi' hp' (hL _ h').2
    have h2 := le hN hL hm hi (F := i' + 1) hi' (hp.mono (Nat.le_succ i)) hp' (hL _ h).2 (by omega)
    simp only [cntL, show (W.st u i').pc ∈ L from h', ite_true] at h2
    omega
  have h1 := key hm hi hi' hp hp' h h' he
  have h2 := key ⟨hm.1.symm, hm.2.symm⟩ hi' hi hp' hp h' h he.symm
  omega

/-- At an election, the steps waited for are one more than the elections before. -/
theorem elect_step {t : Thread k} {i p K : Nat} (hx : (p, K) ∈ electL) (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = K) : K ∈ elLs (wp t) (rk t) ∧ stp W t i = cntL (elLs (wp t) (rk t)) (W.st t) i + 1 := by
  have h := List.all_eq_true.1 elects_ok _ hx
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 el_roles _ hx) (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
  have h7 := role hi hp (by rw [hpc]; exact h.1.1.1.2)
  rw [hpc] at h7
  simp only at h1
  rw [h7, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, ble_dec, ble_dec, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at h1
  obtain ⟨⟨hw, h2⟩, h3⟩ := h1
  obtain ⟨K', h4, h5⟩ := List.any_eq_true.1 h2
  rw [Nat.beq_eq] at h5; subst h5
  refine ⟨h4, ?_⟩
  have ok : elOk (wp t) (rk t) = true := of_loops (P := fun w r => elOk w r = true) ⟨el4, el4, el5, el5, el6, el7⟩ hw (rk_lt t)
  have h8 := (W.way t).pot (tab_ok ok) hi.le ((W.way t).pc_lt hi) (a := 1) (by rw [show (W.st t i).pc = K from hpc]; exact h3)
  have nd : (stLs (wp t) (rk t)).Nodup ∧ (elLs (wp t) (rk t)).Nodup := of_loops (P := fun w r => (stLs w r).Nodup ∧ (elLs w r).Nodup) ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ hw (rk_lt t)
  unfold elW at h8
  rw [weigh_app, cntL_weigh nd.1, cntL_weigh nd.2] at h8
  unfold stp; omega

/-- **One lane of a warp does what one step asks**: two that come to such lines with as many steps behind them are one, and elected at one instance. -/
theorem solo {t u : Thread k} (hm : Mate t u) {i i' p p' K K' : Nat} (hx : (p, K) ∈ electL) (hx' : (p', K') ∈ electL) (hi : i < (W.runs t).length) (hi' : i' < (W.runs u).length) (hp : W.Past t i) (hp' : W.Past u i') (hpc : W.pc t i = p) (hpc' : W.pc u i' = p')
    (h : stp W t i = stp W u i') : t = u ∧ K = K' ∧ i - (p - K) = i' - (p' - K') := by
  have facts : ∀ {t : Thread k} {i p K : Nat}, (p, K) ∈ electL → i < (W.runs t).length → W.Past t i → W.pc t i = p → ∃ j, j = i - (p - K) ∧ j < i ∧ W.pc t j = K ∧ K ∈ elLs (wp t) (rk t) ∧ stp W t i = cntL (elLs (wp t) (rk t)) (W.st t) j + 1 ∧ soleOk K p = true ∧ sharedVar (ans K 0) = true := fun {t i p K} hx hi hp hpc => by
    have h := List.all_eq_true.1 elects_ok _ hx
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    obtain ⟨a1, a2, a3, a4, -, -⟩ := sole hi hpc (W.clean hp) h1
    obtain ⟨b1, b2⟩ := elect_step hx (i := i - (p - K)) (by omega) (hp.mono (by omega)) a3
    refine ⟨_, rfl, by omega, a3, b1, ?_, h1, h4⟩
    rw [← b2]
    -- no wait between
    have hhead : headOf p ≤ K := by
      unfold soleOk at h1; split at h1
      · simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h1; exact h1.1.1.2
      · cases h1
    have hpl : p < len := by rw [← hpc]; exact (W.way t).pc_lt hi
    obtain ⟨-, k2⟩ := (W.way t).stretch hi.le hpc hpl
    have hno := List.all_eq_true.1 el_acts _ hx
    have hw : 4 ≤ wp t ∧ wp t ≤ 6 := by
      have h1 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 el_roles _ hx) (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
      have h7 := role (i := i - (p - K)) (by omega) (hp.mono (by omega)) (by rw [a3]; exact h2)
      rw [a3] at h7
      simp only at h1
      rw [h7, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, ble_dec, ble_dec, decide_eq_true_eq, decide_eq_true_eq] at h1
      exact h1.1.1
    have hS : ∀ q ∈ stLs (wp t) (rk t), q ∈ [1500, 5879, 5889, 5899, 5909, 5919, 1759, 1798, 1838, 1878, 2135, 2234, 2473, 2500, 2527, 2554] := of_loops (P := fun w r => ∀ q ∈ stLs w r, q ∈ [1500, 5879, 5889, 5899, 5909, 5919, 1759, 1798, 1838, 1878, 2135, 2234, 2473, 2500, 2527, 2554]) ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ hw (rk_lt t)
    have : ∀ n ≤ p - K, stp W t (i - (p - K) + n) = stp W t (i - (p - K)) := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn
        have h9 := k2 (p - K - n) (by omega)
        have h10 : (W.st t (i - (p - K) + n)).pc = K + n := by rw [show i - (p - K) + n = i - (p - K - n) by omega, h9]; omega
        have h11 : K + n ∉ stLs (wp t) (rk t) := fun hc => by
          have := List.all_eq_true.1 (List.all_eq_true.1 hno n (List.mem_range.2 (by omega))) _ (hS _ hc)
          simp [beq_dec] at this
        rw [← ih (by omega)]
        change cntL _ _ (i - (p - K) + n + 1) = _
        simp only [cntL, h10, h11, ite_false]; rfl
    have := this (p - K) le_rfl
    rwa [show i - (p - K) + (p - K) = i by omega] at this
  obtain ⟨j, e1, e2, e3, e4, e5, e6, e7⟩ := facts hx hi hp hpc
  obtain ⟨j', g1, g2, g3, g4, g5, g6, g7⟩ := facts hx' hi' hp' hpc'
  have hrk : rk t = rk u := by unfold rk; rw [hm.1]
  rw [← hm.2, ← hrk] at g4 g5
  have hall : (elLs (wp t) (rk t)).Nodup ∧ ∀ K ∈ elLs (wp t) (rk t), K < len ∧ (line K).2.mask.isSome := by
    have : ∀ w r, (elLs w r).Nodup ∧ ∀ K ∈ elLs w r, K < len ∧ (line K).2.mask.isSome := fun w r => by
      unfold elLs
      cases Nat.beq w 4 <;> cases Nat.beq w 5 <;> cases Nat.beq r 0 <;> exact ⟨by decide, by decide +kernel⟩
    exact this _ _
  have hn := nth_meeting hall.1 hall.2 hm (i := j) (i' := j') (by omega) (by omega) (hp.mono e2) (hp'.mono g2) (by rw [e3]; exact e4) (by rw [g3]; exact g4) (by omega)
  have hK : K = K' := by
    have := ((prem W).alike hm (i := j) (i' := j') (by omega) (by omega) (hp.mono (by omega)) (hp'.mono (by omega)) (W.clean (hp.mono e2)) (W.clean (hp'.mono g2)) (by rw [e3]; exact (hall.2 _ e4).2) (by rw [g3]; exact (hall.2 _ g4).2) trivial hn).1
    rw [e3, g3] at this; exact this
  subst hK
  have htu : t = u := same_lane W hm (sole_led hi hpc (W.clean hp) e6) (sole_led hi' hpc' (W.clean hp') g6)
  subst htu
  refine ⟨rfl, rfl, ?_⟩
  rw [← e1, ← g1]
  exact cntL_inj (L := elLs (wp t) (rk t)) (by rw [show (W.st t j).pc = K from e3]; exact e4) (by rw [show (W.st t j').pc = K from g3]; exact e4) (by omega)
end World
end Lachesis.MegaMoe
