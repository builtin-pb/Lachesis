import Kernels.MegaMoe.CellsK

/-! # The matrix unit's work is one lane's; where it stands in its round -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t u : Thread k} {i j : Nat} {e : W.E}

theorem elects_plain : ((List.range len).all fun p => match line p with | (none, .elect x q _) => decide (x ≠ q) | (_, .elect ..) => false | _ => true) = true := by decide +kernel
/-- The lines of the matrix unit's elected lane, and their elections. -/
def soloL : List (Nat × Nat) := [(2155, 2140), (2161, 2140), (2170, 2140), (2177, 2140), (2184, 2140), (2190, 2140), (2196, 2140), (2254, 2239), (2260, 2239), (2269, 2239), (2275, 2239), (2281, 2239), (2287, 2239), (2293, 2239), (2318, 2312)]
theorem solo_ok : (soloL.all fun (p, K) => soleOk K p && Nat.ble 24 p && (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || (Nat.beq w 6 && Nat.beq r 0)) = true := by decide +kernel
def matLs : List Nat := mmaLs ++ cpLs
theorem mat_solo : ∀ p ∈ matLs ++ [2318], ∃ K, (p, K) ∈ soloL := fun p h => by
  obtain ⟨⟨_, K⟩, h1, rfl⟩ := (by decide : ∀ p ∈ matLs ++ [2318], ∃ q ∈ soloL, q.1 = p) p h
  exact ⟨K, h1⟩

namespace World
/-- It is the lane that its warp elects. -/
theorem solo_lane (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ matLs ++ [2318]) : led k d t = ln t := by
  obtain ⟨K, hK⟩ := mat_solo _ h
  have hok := List.all_eq_true.1 solo_ok _ hK
  simp only [Bool.and_eq_true] at hok
  exact sole_led hi rfl (W.clean hp) hok.1.1

/-- Who does such a line is of the leader's block, in warp 6. -/
theorem solo_role (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ matLs ++ [2318]) : wp t = 6 ∧ rk t = 0 := by
  obtain ⟨K, hK⟩ := mat_solo _ h
  have hok := List.all_eq_true.1 solo_ok _ hK
  simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at hok
  have h5 := List.all_eq_true.1 (List.all_eq_true.1 hok.2 (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
  rw [role hi hp hok.1.2, Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h5
  exact h5

/-- **All of a pair's matrix work is one thread's.** -/
theorem mat_lane (hi : i < (W.runs t).length) (hj : j < (W.runs u).length) (hp : W.Past t i) (hq : W.Past u j) (h : W.pc t i ∈ matLs ++ [2318]) (h' : W.pc u j ∈ matLs ++ [2318]) (hc : ld t.1 = ld u.1) : t = u := by
  obtain ⟨a1, a2⟩ := solo_role hi hp h
  obtain ⟨b1, b2⟩ := solo_role hj hq h'
  exact W.same_lane ⟨Fin.ext (by unfold rk ld at *; omega), a1.trans b1.symm⟩ (solo_lane hi hp h) (solo_lane hj hq h')

theorem mat_waits : (matLs.all fun p => (bif Nat.blt p 2235 then Nat.ble (headOf p) 2135 && Nat.blt 2135 p else Nat.ble (headOf p) 2234 && Nat.blt 2234 p && Nat.blt p 2318) && Nat.blt p len) = true := by decide +kernel

/-- **The step of a line of the matrix unit's work**: it lies in its round, and the wait for it just before, in one piece. -/
theorem mat_step (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ matLs) : ∃ n q, W.rnd t i = n + 1 ∧ 16 * n + 1 ≤ stp W t i ∧ stp W t i ≤ 16 * n + 16 ∧ (q = 2135 ∨ q = 2234) ∧ q < W.pc t i ∧ W.pc t i - q ≤ i ∧ W.pc t (i - (W.pc t i - q)) = q ∧ stp W t i = stp W t (i - (W.pc t i - q)) + 1 ∧ ∀ m, i - (W.pc t i - q) ≤ m → m ≤ i → W.pc t m = q + (m - (i - (W.pc t i - q))) := by
  have T := W.way t
  obtain ⟨h6, h0⟩ := solo_role hi hp (List.mem_append_left _ h)
  have hw := List.all_eq_true.1 mat_waits _ h
  replace hw := (Bool.and_eq_true _ _ ▸ hw).1
  have hr : 2136 ≤ W.pc t i ∧ W.pc t i < 2330 := (by decide : ∀ p ∈ matLs, 2136 ≤ p ∧ p < 2330) _ h
  have key : ∀ {q a b x : Nat}, (q = 2135 ∨ q = 2234) → (a, b, 132001, x) ∈ inL → a = q + 1 → 1 ≤ x → a ≤ W.pc t i → W.pc t i < b → headOf (W.pc t i) ≤ q → (∀ m, q < m → m < W.pc t i → m ∉ stLs 6 0) → ∃ n q, W.rnd t i = n + 1 ∧ 16 * n + 1 ≤ stp W t i ∧ stp W t i ≤ 16 * n + 16 ∧ (q = 2135 ∨ q = 2234) ∧ q < W.pc t i ∧ W.pc t i - q ≤ i ∧ W.pc t (i - (W.pc t i - q)) = q ∧ stp W t i = stp W t (i - (W.pc t i - q)) + 1 ∧ ∀ m, i - (W.pc t i - q) ≤ m → m ≤ i → W.pc t m = q + (m - (i - (W.pc t i - q))) := fun {q a b x} hq hx ha hx1 h1 h2 h3 h4 => by
    obtain ⟨n, n1, n2, n3, -⟩ := step_in hi hp hx h1 h2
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
    refine ⟨n, q, n1, by omega, by omega, hq, by omega, g3, g5, ?_, g4⟩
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
  by_cases h2 : W.pc t i < 2235
  · rw [show Nat.blt (W.pc t i) 2235 = true by rw [blt_dec]; exact decide_eq_true h2, Bool.cond_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, decide_eq_true_eq] at hw
    exact key (.inl rfl) (show (2136, 2235, 132001, 1) ∈ inL by decide) rfl le_rfl hr.1 h2 hw.1 fun m m1 m2 hm => by
      have : m = 2135 ∨ m = 2234 := by simpa [stLs] using hm
      omega
  · rw [show Nat.blt (W.pc t i) 2235 = false by rw [blt_dec]; exact decide_eq_false h2, Bool.cond_false, Bool.and_eq_true, Bool.and_eq_true, ble_dec, blt_dec, blt_dec, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at hw
    exact key (.inr rfl) (show (2235, 2330, 132001, 2) ∈ inL by decide) rfl (by decide) (by omega) hr.2 hw.1.1 fun m m1 m2 hm => by
      have : m = 2135 ∨ m = 2234 := by simpa [stLs] using hm
      omega

/-- **All work of a round comes before the signal that it is done.** -/
theorem before_commit {n : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ matLs) (hn : W.rnd t i = n + 1) (hj : W.pc t j = 2318) (hs : stp W t j = 16 * n + 16) : i < j := by
  by_contra hc
  obtain ⟨n', q, n1, -, n2, hq, h1, h2, h3, h4, h5⟩ := mat_step hi hp h
  obtain rfl : n = n' := by omega
  have h6 : W.pc t i < 2318 := (by decide : ∀ p ∈ matLs, p < 2318) _ h
  have h7 : j < i - (W.pc t i - q) := by
    by_contra h8
    have := h5 j (by omega) (by omega)
    omega
  have h8 : stp W t j ≤ stp W t (i - (W.pc t i - q)) := cntL_mono h7.le
  omega
end World
end Lachesis.MegaMoe
