import Kernels.MegaMoeEightGpus.Jobs12
import Kernels.MegaMoeEightGpus.Slot
import Kernels.MegaMoeEightGpus.Waits
import Kernels.MegaMoeEightGpus.Pull2
import Kernels.MegaMoeEightGpus.Short1
import Kernels.MegaMoeEightGpus.UsesAll

/-! # How many rounds there are: one number for all runs

A scheduler's lanes tell a task in each turn that they end, no task twice (`once_job`), and there are at most 5 kinds, 560 tiles and 28 slices: so at most 78,400 turns (`turns_few`). A lane that waits for its task of round `n` has heard the scheduler in turn `n`; so the other loops have no more rounds (`rounds_few`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Arith Look Finset

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- The visit of a number to one of some lines. -/
theorem visit_turn {st : Nat → State} {L : List Nat} {n : Nat} : ∀ {i}, n < turns st L i → ∃ j < i, (st j).pc ∈ L ∧ turns st L j = n
  | 0, h => by cases h
  | i + 1, h => by
    by_cases h1 : n < turns st L i
    · obtain ⟨j, h2, h3⟩ := visit_turn h1; exact ⟨j, by omega, h3⟩
    · rw [turns_succ] at h
      cases h2 : L.any (Nat.beq (st i).pc) with
      | false => rw [h2] at h; simp at h; omega
      | true =>
        rw [h2] at h; simp at h
        obtain ⟨p, h3, h4⟩ := List.any_eq_true.1 h2
        rw [Nat.beq_eq] at h4
        exact ⟨i, by omega, h4 ▸ h3, by omega⟩

/-- Of each loop of the scheduler the wait before a task is told, and the line that ends the turn. -/
def schedL_ : List (Nat × Nat × List (Nat × Nat)) := [(1210, 1137, [(1138, 1211), (2626, 3249), (6486, 6487)]), (2714, 2639, [(2640, 3249), (6486, 6487)]), (3117, 2791, [(2792, 3249), (6486, 6487)]), (3214, 3132, [(3133, 3249), (6486, 6487)])]
theorem schedL_ok : (schedL_.all fun (K, F, S) => onceOk K [F] S) = true := by decide +kernel
theorem ends_role : ([1210, 3117, 3214].all fun p => Nat.beq (roleAt p) (2 ^ 14)) = true := by decide +kernel
theorem wait_role : ([1221, 1636, 2099, 2490, 3436].all fun p => (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || (Nat.ble 4 w && !Nat.beq w 7 && Nat.beq (lpOf w r).K p)) = true := by decide +kernel

namespace World
/-- **A turn that a scheduler's lane has ended told a task.** -/
theorem turn_told (S : Sums W) {t : Thread k} {j : Nat} (hj : j < (W.runs t).length) (hp : W.Past t (j + 1)) {m : Nat} (hm : m < 3) (hpc : W.pc t j = turnEnd m) : ∃ kd b s, W.Tasked t.1 (W.tn t j) kd b s ∧ Is k C kd b s := by
  obtain ⟨h7, h0⟩ : wp t = 7 ∧ rk t = 0 := by
    have hin : W.pc t j ∈ [1210, 3117, 3214] := by rw [hpc]; interval_cases m <;> decide
    have h1 := List.all_eq_true.1 ends_role _ hin
    rw [Nat.beq_eq] at h1
    have h2 := role hj (hp.mono (Nat.le_succ j)) ((by decide : ∀ p ∈ [1210, 3117, 3214], 24 ≤ p ∧ p < 6503) _ hin)
    rw [h1] at h2
    exact (by decide : ∀ w < 16, ∀ r < 2, ((2 : Nat) ^ 14).testBit (2 * w + r) = true → w = 7 ∧ r = 0) _ (W.wp_lt t) _ (rk_lt t) h2
  obtain ⟨x, hx, rfl⟩ := loop_row m hm
  obtain ⟨u, iu, u1, u2, u3, u4, u5, u6, u7⟩ := both_told hx hj hp hpc (l := 0) (by decide)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨T, hT, hTp⟩, -⟩ := ends_text _ hx
  have hTT : (W.pc u iu, T.2) ∈ taskT8 := by rw [u5, ← hTp]; exact hT
  have tell : x.2.1 = 1199 ∨ x.2.1 = 3107 ∨ x.2.1 = 3203 := by
    simp only [ends_, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> simp
  have hc : ld t.1 = t.1.val := by unfold rk at h0; unfold ld; omega
  rcases stands_at S u3 u4 hTT with ⟨hE, -⟩ | ⟨kd, b, s, hK⟩
  · have := hE.at_; omega
  · exact ⟨kd, b, s, hK.tasked hTT u3 u4 (u1.2.trans h7) (by rw [u2, u1.1, hc, Nat.add_zero]) (by rw [u1.1]; exact hc.symm) (tn_counts u7), hK.is_⟩

/-- **There are at most 78,400 turns.** -/
theorem turns_few (U : W.X.Each Uses) (S : Sums W) (O : Opened W) {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) : W.tn t i ≤ 78400 := by
  have h1 : ∀ n < W.tn t i, ∃ x : Nat × Nat × Nat, W.Tasked t.1 n x.1 x.2.1 x.2.2 ∧ Is k C x.1 x.2.1 x.2.2 := fun n hn => by
    obtain ⟨j, j1, j2, j3⟩ := visit_turn (L := schedTurns) hn
    have hj : j < (W.runs t).length := by omega
    have hpj := hp.mono (show j + 1 ≤ i from j1)
    have j2 : W.pc t j ∈ [1210, 2714, 3117, 3214] := j2
    obtain ⟨m, hm, hpc⟩ : ∃ m < 3, W.pc t j = turnEnd m := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at j2
      rcases j2 with h | h | h | h
      · exact ⟨0, by decide, h⟩
      · exact (dead hj.le (hpj.mono (Nat.le_succ j)) (by rw [h]; decide)).elim
      · exact ⟨1, by decide, h⟩
      · exact ⟨2, by decide, h⟩
    obtain ⟨kd, b, s, h, h'⟩ := turn_told S hj hpj hm hpc
    rw [show W.tn t j = n from j3] at h
    exact ⟨(kd, b, s), h, h'⟩
  choose! f hf using h1
  have h2 := card_le_card_of_injOn (s := range (W.tn t i)) (t := range 5 ×ˢ range 560 ×ˢ range 28) f (fun n hn => by
    have h3 := (hf n (mem_range.1 hn)).2
    have h4 := W.off_low (le_refl 48)
    have h5 := (shared_few W.set).2.2
    have h6 : blk k.rows ≤ 11 := h5
    have h7 : blocksTo k C 48 ≤ 559 := h4
    rw [mem_coe, mem_product, mem_product, mem_range, mem_range, mem_range]
    unfold Is at h3; omega) (fun n hn n' hn' h => by
    have a := hf n (mem_range.1 hn)
    have b := hf n' (mem_range.1 hn')
    rw [show f n = f n' from h] at a
    exact (once_job U S O a.1 b.1 (by have := a.2.kinds; omega)).2)
  simpa [card_product] using h2

/-- **No loop over tasks has more rounds than there are turns**, and two. -/
theorem rounds_few (U : W.X.Each Uses) (S : Sums W) (O : Opened W) {t : Thread k} (hP : ∀ i, W.Past t i) {K : Nat} (hK : K ∈ [1221, 1636, 2099, 2490, 3436]) : cnt (W.st t) K (W.runs t).length ≤ 78402 := by
  by_contra h
  obtain ⟨i, i1, i2, i3⟩ := visit_nth (n := 78402) (Nat.lt_of_not_le h)
  have i2 : W.pc t i = K := i2
  -- its lane is of a warp with that loop
  obtain ⟨hcon, hlp⟩ : Con t ∧ (lp t).K = K := by
    have h1 := List.all_eq_true.1 wait_role K hK
    have h2 := List.all_eq_true.1 (List.all_eq_true.1 h1 _ (List.mem_range.2 (W.wp_lt t))) _ (List.mem_range.2 (rk_lt t))
    rw [← i2, role i1 (hP i) (by rw [i2]; exact (by decide : ∀ p ∈ [1221, 1636, 2099, 2490, 3436], 24 ≤ p ∧ p < 6503) _ hK)] at h2
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, ble_dec, Bool.not_eq_true', beq_dec, decide_eq_true_eq, decide_eq_false_iff_not] at h2
    exact ⟨h2.1, h2.2.trans i2⟩
  have hr := List.getElem?_eq_getElem i1
  have hd : W.Done t i := hP (i + 1) i (Nat.lt_succ_self i)
  -- the round before the last has been waited for
  obtain ⟨y, he⟩ : ∃ y, ownAt W.X.all t i 0 0 = some y := by
    rcases (W.nx hr).next with hv | hf
    · obtain ⟨u0, u1, hrec⟩ := cons_wait i1 (i2.trans hlp.symm) (hP i) hr hv
      exact ⟨_, (own_of hr).2 (by rw [hrec]; rfl)⟩
    · exact ⟨_, (own_of hr).2 (by rw [((W.nx hr).fails rfl hf).1]; rfl)⟩
  obtain ⟨e, he⟩ := hd he
  have hn : rnd W t i = 78402 := by unfold rnd; rw [hlp]; exact i3
  obtain ⟨jq, q, v, q1, q2, q3, hq⟩ := cons_there he (n := 78401) (by omega)
  have w : (taskP W).wait ⟨true, t.1.val, 1⟩ (78401 / 2 + 1) q := wait_fill.2 ⟨by decide, t, jq, 78401, v, by omega, rfl, rfl, hcon, q2, q3, rfl, hq⟩
  obtain ⟨u, iu, i0, a, v, g1, g2, -, -, -, -, g3, -⟩ := heard_fill w (j := 78401 / 2) (Nat.lt_succ_self _) (h := 0) (by decide)
  have := turns_few U S O g2.le g1
  omega

/-- **One number bounds the rounds of every loop over tasks**, in every run. -/
theorem _root_.Lachesis.MegaMoeEightGpus.rounds_some : ∃ M : Nat, ∀ {k : Job} {C : Calls} (W : World k C), Sums W → Opened W → (∀ t i, W.Past t i) → ∀ t : Thread k, ∀ K ∈ [1137, 1221, 1636, 2099, 2490, 2639, 2791, 3132, 3436], cnt (W.st t) K (W.runs t).length ≤ M := by
  refine ⟨78402, fun {k C} W S O P t K hK => ?_⟩
  have U : W.X.Each Uses := fun _ _ _ => uses
  have h0 := turns_few U S O (le_refl (W.runs t).length) (P t _)
  have h1 : W.tn t (W.runs t).length = _ := turns_eq (st := W.st t) (i := (W.runs t).length) (show schedTurns.Nodup by decide)
  simp only [schedTurns, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1
  have on := fun x h => (W.way t).once_le (List.all_eq_true.1 schedL_ok x h) (i := (W.runs t).length) le_rfl
  simp only [schedL_, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at on
  obtain ⟨o1, o2, o3, o4⟩ := on
  have r := fun K (h : K ∈ [1221, 1636, 2099, 2490, 3436]) => rounds_few U S O (P t) h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
  rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · exact r _ (by decide)
  · exact r _ (by decide)
  · exact r _ (by decide)
  · exact r _ (by decide)
  · omega
  · omega
  · omega
  · exact r _ (by decide)
end World
end Lachesis.MegaMoeEightGpus
