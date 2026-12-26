import Kernels.MegaMoeEightGpus.CellsK
import Kernels.MegaMoeEightGpus.EpiE
import Kernels.MegaMoeEightGpus.Sole

/-! # The matrix unit's work is one lane's; where it stands in its round -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i j : Nat} {e : W.E}

/-- The lines of the matrix unit's elected lane, and their elections. -/
def soloL : List (Nat × Nat) := [(2201, 2186), (2207, 2186), (2216, 2186), (2223, 2186), (2230, 2186), (2236, 2186), (2242, 2186), (2300, 2285), (2306, 2285), (2315, 2285), (2321, 2285), (2327, 2285), (2333, 2285), (2339, 2285), (2364, 2358)]
theorem solo_ok : (soloL.all fun (p, K) => soleOk K p && Nat.ble 24 p && Nat.blt p 6503 && (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || (Nat.beq w 6 && Nat.beq r 0)) = true := by decide +kernel
def matLs : List Nat := mmaLs ++ cpLs
theorem mat_solo : ∀ p ∈ matLs ++ [2364], ∃ K, (p, K) ∈ soloL := fun p h => by
  obtain ⟨⟨_, K⟩, h1, rfl⟩ := (by decide : ∀ p ∈ matLs ++ [2364], ∃ q ∈ soloL, q.1 = p) p h
  exact ⟨K, h1⟩

namespace World
theorem solo_lane (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ matLs ++ [2364]) : Epi.chosen t = ln t := by
  obtain ⟨K, hK⟩ := mat_solo _ h
  have hok := List.all_eq_true.1 solo_ok _ hK
  simp only [Bool.and_eq_true] at hok
  obtain ⟨-, -, -, -, -, -, q, h1, h2⟩ := sole hi rfl (W.clean hp) hok.1.1.1
  unfold Epi.chosen; rw [h1]; exact h2

/-- Who does such a line is of the leader's block, in warp 6. -/
theorem solo_role (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ matLs ++ [2364]) : wp t = 6 ∧ rk t = 0 := by
  obtain ⟨K, hK⟩ := mat_solo _ h
  have hok := List.all_eq_true.1 solo_ok _ hK
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at hok
  have h5 := List.all_eq_true.1 (List.all_eq_true.1 hok.2 (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
  rw [role hi hp ⟨hok.1.1.2, hok.1.2⟩, Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h5
  exact h5

/-- **All of a pair's matrix work is one thread's.** -/
theorem mat_lane (hi : i < (W.runs t).length) (hj : j < (W.runs u).length) (hp : W.Past t i) (hq : W.Past u j) (h : W.pc t i ∈ matLs ++ [2364]) (h' : W.pc u j ∈ matLs ++ [2364]) (hc : ld t.1 = ld u.1) : t = u := by
  obtain ⟨a1, a2⟩ := solo_role hi hp h
  obtain ⟨b1, b2⟩ := solo_role hj hq h'
  have hb : t.1 = u.1 := Fin.ext (by unfold rk ld at *; omega)
  exact thr_ext (congrArg Fin.val hb) (a1.trans b1.symm) ((solo_lane hi hp h).symm.trans ((Epi.chosen_same W ⟨hb, a1.trans b1.symm⟩).trans (solo_lane hj hq h')))

theorem mat_waits : (matLs.all fun p => (bif Nat.blt p 2281 then Nat.ble (headOf p) 2181 && Nat.blt 2181 p else Nat.ble (headOf p) 2280 && Nat.blt 2280 p && Nat.blt p 2364) && Nat.blt p len) = true := by decide +kernel

theorem mat_stand : ∀ p ∈ matLs, ∃ d, standAt mmT.T p = some (.by_ [129440, 129441] (ups 2 2) d) ∧ d = if p < 2281 then 1 else 2 := by
  intro p hp
  simp only [matLs, mmaLs, cpLs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, rfl⟩

/-- **The step of a line of the matrix unit's work**: it lies in its round, `x` steps on in pairs, the first or the second of a turn; and the wait for it is just before, in one piece. -/
theorem mat_step (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ matLs) : ∃ n x q, W.rnd t i = n + 1 ∧ stp W t i = begins W t.1 n + (x + if W.pc t i < 2281 then 1 else 2) ∧ x + 2 ≤ lenAt W t.1 n ∧ 2 ∣ x ∧ W.ρ t i 129440 = x ∧ W.ρ t i 129441 = x ∧ (W.pc t i < 2281 ∧ q = 2181 ∨ 2281 ≤ W.pc t i ∧ q = 2280) ∧ q < W.pc t i ∧ W.pc t i - q ≤ i ∧ W.pc t (i - (W.pc t i - q)) = q ∧
    stp W t i = stp W t (i - (W.pc t i - q)) + 1 ∧ ∀ m, i - (W.pc t i - q) ≤ m → m ≤ i → W.pc t m = q + (m - (i - (W.pc t i - q))) := by
  have T := W.way t
  obtain ⟨h6, h0⟩ := solo_role hi hp (List.mem_append_left _ h)
  have hw := List.all_eq_true.1 mat_waits _ h
  replace hw := (Bool.and_eq_true _ _ ▸ hw).1
  have hr : 2182 ≤ W.pc t i ∧ W.pc t i < 2376 := (by decide : ∀ p ∈ matLs, 2182 ≤ p ∧ p < 2376) _ h
  obtain ⟨d, hS, hd⟩ := mat_stand _ h
  obtain ⟨n, x, a1, a2, a3, a4⟩ := stands (t := t) (i := i) (by omega) hi.le hp (by unfold tlen; omega) (s := .by_ [129440, 129441] (ups 2 2) d) (by rw [h6, h0]; exact hS)
  have key : ∀ {q : Nat}, (q = 2181 ∨ q = 2280) → q < W.pc t i → headOf (W.pc t i) ≤ q → (∀ m, q < m → m < W.pc t i → m ∉ stLs 6 0) → W.pc t i - q ≤ i ∧ W.pc t (i - (W.pc t i - q)) = q ∧ stp W t i = stp W t (i - (W.pc t i - q)) + 1 ∧ ∀ m, i - (W.pc t i - q) ≤ m → m ≤ i → W.pc t m = q + (m - (i - (W.pc t i - q))) := fun {q} hq h1 h3 h4 => by
    obtain ⟨g1, g2⟩ := T.stretch hi.le rfl (T.pc_lt hi)
    have g3 : W.pc t i - q ≤ i := by have h3 : headOf (W.st t i).pc ≤ q := h3; change (W.st t i).pc - q ≤ i; omega
    have g4 : ∀ m, i - (W.pc t i - q) ≤ m → m ≤ i → W.pc t m = q + (m - (i - (W.pc t i - q))) := fun m m1 m2 => by
      have := g2 (i - m) (by have h3 : headOf (W.st t i).pc ≤ q := h3; change m ≤ i at m2; change i - ((W.st t i).pc - q) ≤ m at m1; omega)
      rw [show i - (i - m) = m by omega] at this
      rw [show (W.st t i).pc = W.pc t i from rfl] at this
      change W.pc t m = _ at this
      rw [this]; omega
    have g5 := g4 _ le_rfl (by omega)
    rw [Nat.sub_self, Nat.add_zero] at g5
    refine ⟨g3, g5, ?_, g4⟩
    have e1 : stp W t (i - (W.pc t i - q) + 1) = stp W t (i - (W.pc t i - q)) + 1 := by
      unfold stp; rw [h6, h0]
      simp only [cntL]
      rw [ite_eq_left (by rw [show (W.st t (i - (W.pc t i - q))).pc = q from g5]; rcases hq with rfl | rfl <;> decide)]
    rw [← e1]
    have e2 : ∀ m, i - (W.pc t i - q) + 1 ≤ m → m ≤ i → stp W t m = stp W t (i - (W.pc t i - q) + 1) := by
      intro m
      induction m with
      | zero => intro h; omega
      | succ m ih =>
        intro m1 m2
        rcases Nat.lt_or_eq_of_le m1 with m3 | m3
        · rw [← ih (by omega) (by omega)]
          unfold stp; rw [h6, h0]; simp only [cntL]
          rw [ite_eq_right (by rw [show (W.st t m).pc = _ from g4 m (by omega) (by omega)]; exact h4 _ (by omega) (by omega)), Nat.add_zero]
        · rw [m3]
    exact e2 i (by omega) le_rfl
  have hx : x + 2 ≤ lenAt W t.1 n ∧ 2 ∣ x := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 a2
    have := List.mem_range.1 hy
    rcases len_two W t.1 n with h | h <;> rw [h] at this ⊢ <;> exact ⟨by omega, y, rfl⟩
  have b1 := a3 129440 (by simp)
  have b2 := a3 129441 (by simp)
  rw [hd] at a4
  by_cases h2 : W.pc t i < 2281
  · rw [show Nat.blt (W.pc t i) 2281 = true by rw [blt_dec]; exact decide_eq_true h2, Bool.cond_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, decide_eq_true_eq] at hw
    exact ⟨n, x, 2181, a1, a4, hx.1, hx.2, b1, b2, .inl ⟨h2, rfl⟩, hw.2, key (.inl rfl) hw.2 hw.1 fun m m1 m2 hm => by
      have : m = 2181 ∨ m = 2280 := by simpa [stLs] using hm
      omega⟩
  · rw [show Nat.blt (W.pc t i) 2281 = false by rw [blt_dec]; exact decide_eq_false h2, Bool.cond_false, Bool.and_eq_true, Bool.and_eq_true, ble_dec, blt_dec, blt_dec, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at hw
    exact ⟨n, x, 2280, a1, a4, hx.1, hx.2, b1, b2, .inr ⟨by omega, rfl⟩, hw.1.2, key (.inr rfl) hw.1.2 hw.1.1 fun m m1 m2 hm => by
      have : m = 2181 ∨ m = 2280 := by simpa [stLs] using hm
      omega⟩

/-- **All work of a round comes before the signal that it is done.** -/
theorem before_commit {n : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ matLs) (hn : W.rnd t i = n + 1) (hj : W.pc t j = 2364) (hs : stp W t j = begins W t.1 (n + 1)) : i < j := by
  by_contra hc
  obtain ⟨n', x, q, n1, n2, n3, -, -, -, hq, h1, h2, h3, h4, h5⟩ := mat_step hi hp h
  obtain rfl : n = n' := by omega
  have h6 : W.pc t i < 2364 := (by decide : ∀ p ∈ matLs, p < 2364) _ h
  have h7 : j < i - (W.pc t i - q) := by
    by_contra h8
    have := h5 j (by omega) (by omega)
    omega
  have h8 : stp W t j ≤ stp W t (i - (W.pc t i - q)) := cntL_mono h7.le
  have h9 : begins W t.1 (n + 1) = begins W t.1 n + lenAt W t.1 n := rfl
  split at n2 <;> omega
end World
end Lachesis.MegaMoeEightGpus
