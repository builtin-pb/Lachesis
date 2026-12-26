import Kernels.MegaMoeEightGpus.PoolO

/-! # Each byte is written once, and is there at the place's add -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem once_lines : (pullSt.all fun p => onceOk 777 [p] [(p + 1, 778)]) = true := by decide +kernel
/-- The stores of the one lane that line 726 elects. -/
theorem lone_stores : ([743, 746, 747, 748].all fun p => soleOk 726 p && Nat.ble (headOf p) 726) = true ∧ together 726 = true ∧ sharedVar (ans 726 0) = true := by decide +kernel

namespace World
/-- **One lane of a warp stores the weight and the origin in a turn.** -/
theorem store_one {t u : Thread k} (hm : Mate t u) {i j p : Nat} (hx : p ∈ [743, 746, 747, 748]) (hi : i < (W.runs t).length) (hj : j < (W.runs u).length) (hp : W.Past t i) (hp' : W.Past u j) (h1 : W.pc t i = p) (h2 : W.pc u j = p) (hn : trn W t i = trn W u j) : t = u := by
  obtain ⟨g1, g2, g3⟩ := lone_stores
  have g1 := List.all_eq_true.1 g1 _ hx
  rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at g1
  obtain ⟨g1, g4⟩ := g1
  have key : ∀ {t : Thread k} {i : Nat}, i < (W.runs t).length → W.Past t i → W.pc t i = p → 726 < p ∧ p - 726 ≤ i ∧ W.pc t (i - (p - 726)) = 726 ∧ W.ρ t (i - (p - 726) + 1) (ans 726 0) = ln t ∧ cnt (W.st t) 726 (i - (p - 726)) = trn W t i := fun {t i} hi hp hpc => by
    have T := W.way t
    obtain ⟨a1, a2, a3, -, a5, -⟩ := sole hi hpc (W.clean hp) g1
    refine ⟨a1, a2, a3, a5, ?_⟩
    have e1 : trn W t (i - (p - 726)) = trn W t i := T.cnt_same (Nat.sub_le ..) fun m m1 m2 hm => by
      have hpl : p < len := by rw [← hpc]; exact T.pc_lt hi
      obtain ⟨-, b1, -⟩ := T.at_ (q := 726 + (m - (i - (p - 726)))) hi.le hpc hpl (by omega) (by omega)
      rw [show i - (p - (726 + (m - (i - (p - 726))))) = m by omega, hm] at b1
      have : p ≤ 748 := by revert hx; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      omega
    rw [← e1]
    have := T.pot p726 (show i - (p - 726) ≤ (W.runs t).length by omega) (by rw [show (W.st t _).pc = 726 from a3]; decide) (a := 0) (by rw [show (W.st t _).pc = 726 from a3]; decide)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; unfold trn; omega
  obtain ⟨a1, a2, a3, a4, a6⟩ := key hi hp h1
  obtain ⟨b1, b2, b3, b4, b6⟩ := key hj hp' h2
  exact (elected_one hm g2 g3 (sole_elect g1) (by omega) (by omega) (hp.mono (by omega)) (hp'.mono (by omega)) a3 b3 (a6.trans (hn.trans b6.symm)) a4 b4).1

/-- **What is stored for one byte is stored once**: by one record. -/
theorem put_one (S : Sums W) {t t' : Thread k} {i i' o : Nat} (hi : i < (W.runs t).length) (hi' : i' < (W.runs t').length) (hp : W.Past t i) (hp' : W.Past t' i') (h : W.Spot t i o) (h' : W.Spot t' i' o) : t = t' ∧ i = i' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', h3', h4'⟩ := h'
  have tn : ∀ {p}, p ∈ 757 :: pullSt → Turning p := fun {p} h => by revert p; unfold Turning; decide
  have l1 := place_lt S hi hp (tn h1)
  have l2 := place_lt S hi' hp' (tn h1')
  obtain ⟨g1, g2, g3⟩ := put_inj h1 h1' (by omega) (by omega) h2 h2' ⟨h3, h4⟩ ⟨h3', h4'⟩
  obtain ⟨hm, hn⟩ := place_once S hi hi' hp hp' (tn h1) (tn h1') g1
  rcases List.mem_cons.1 h1 with h | h
  · exact lone_one hm (p := 757) (K := 726) (by decide) hi hi' hp hp' h (g2 ▸ h) hn
  have same : t = t' := by
    by_cases h5 : W.pc t i = 709 ∨ W.pc t i = 721
    · exact hm.eq (g3 h5)
    · exact store_one hm (p := W.pc t i) (by simp only [pullSt, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega) hi hi' hp hp' rfl g2.symm hn
  subst same
  exact ⟨rfl, (W.way t).once_eq (List.all_eq_true.1 once_lines _ h) hi hi' (.head _) (by rw [show (W.st t i').pc = _ from g2.symm]; exact .head _) hn⟩
/-- **Two writes of one byte are one**, or one copy's. -/
theorem put_same (TN : ToldAll W) {a b : W.E} {t : Thread k} {i : Nat} (ha : W.Put a t i) (hb : W.Put b t i) : a = b ∨ W.H.SameUnit a b := by
  rcases ha with ⟨h1, e0, y, b1, h2, h3⟩ | ⟨h1, x, h2, h3⟩ <;> rcases hb with ⟨h1', e0', y', b1', h2', h3'⟩ | ⟨h1', x', h2', h3'⟩
  · right
    obtain ⟨-, -, h4, -⟩ := out_events TN h1 h2
    rw [h4 h2'] at h3'
    exact ⟨e0, by simp [Exec.issueOf, h3], by simp [Exec.issueOf, h3']⟩
  · exfalso; rw [h1] at h1'; revert h1'; decide
  · exfalso; rw [h1'] at h1; revert h1; decide
  · left; exact own_one h3 rfl h2 h2'
/-- **What is written for a place is over at the place's add**: a store itself, a copy at the wait for it. -/
theorem put_heard (S : Sums W) (TN : ToldAll W) {e a : W.E} {t u : Thread k} {i iu : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (he : W.Put e t i) (ha : W.AddOf (W.place t i) u iu a) :
    (W.H.proxy e = .generic ∧ W.H.BasePath e a) ∨ W.pc t i = 757 ∧ ∃ f, W.H.CompletedBy e f ∧ (∀ t' r k' n, W.H.ev f ≠ .own t' r k' (.asyncWait (.groupRead n))) ∧ W.H.BasePath f a := by
  obtain ⟨c1, c2, y, c3⟩ := ha
  have hpc : Turning (W.pc t i) := by
    rcases he with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]; unfold Turning; decide
    · revert h; generalize W.pc t i = p; revert p; unfold Turning; decide
  obtain ⟨hm, hn⟩ := place_once S hi (ev_lt c3) hp (past_of c3) hpc (by rw [c1]; unfold Turning; decide) c2.symm
  rcases he with ⟨h1, e0, y0, b, h2, h3⟩ | ⟨h1, x, h2, -⟩
  · exact .inr ⟨h1, pulled_copy TN c3 c1 hm h1 hn h2 h3⟩
  · exact .inl ⟨proxy_own h2 (by simp), pulled c3 c1 hm h1 hn h2⟩
end World
end Lachesis.MegaMoeEightGpus
