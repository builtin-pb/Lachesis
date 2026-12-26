import Kernels.MegaMoe.PoolF
import Kernels.MegaMoe.PoolR

/-! # Each byte is written once -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

/-- What follows a store before the turn's end. -/
def afterSt : List (Nat × List (Nat × Nat)) := [(496, [(497, 616), (852, 1170), (5923, 5924)]), (506, [(507, 616), (852, 1170), (5923, 5924)]), (509, [(510, 616), (852, 1170), (5923, 5924)]), (510, [(511, 616), (852, 1170), (5923, 5924)]), (511, [(512, 616), (852, 1170), (5923, 5924)]), (763, [(764, 847)]), (773, [(774, 847)]), (776, [(777, 847)]), (777, [(778, 847)]), (778, [(779, 847)])]
theorem after_ok : (afterSt.all fun (p, S) => onceOk 846 [p] S) = true ∧ ∀ p ∈ pullSt, ∃ x ∈ afterSt, x.1 = p := by decide +kernel

/-- Two bytes of one spot are for one place. -/
theorem scale_cell {c c' q q' x x' : Nat} (hq : q ≤ 21119) (hq' : q' ≤ 21119) (hc : c < 16) (hc' : c' < 16) (hx : x < 4) (hx' : x' < 4) (h : 235567872 + 4 * (168960 * c + 256 * (q / 240) + scr (q % 240)) + x = 235567872 + 4 * (168960 * c' + 256 * (q' / 240) + scr (q' % 240)) + x') : c = c' ∧ q = q' := by
  have h1 := scr_lt (show q % 240 < 240 from Nat.mod_lt _ (by decide))
  have h2 := scr_lt (show q' % 240 < 240 from Nat.mod_lt _ (by decide))
  have h3 : c = c' ∧ q / 240 = q' / 240 ∧ scr (q % 240) = scr (q' % 240) := by
    generalize scr (q % 240) = s at *
    generalize scr (q' % 240) = s' at *
    omega
  have h4 := scr_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h3.2.2
  exact ⟨h3.1, by omega⟩

namespace World
/-- One kind of turn: the lanes of a warp are both in the lines of a last row, or in those of two. -/
theorem same_body {t u : Thread k} (hm : Mate t u) {i j : Nat} (hi : i < (W.runs t).length) (hj : j < (W.runs u).length) (hp : W.Past t i) (hp' : W.Past u j) (h1 : 425 ≤ W.pc t i ∧ W.pc t i < 575 ∨ 687 ≤ W.pc t i ∧ W.pc t i < 847) (h2 : 425 ≤ W.pc u j ∧ W.pc u j < 575 ∨ 687 ≤ W.pc u j ∧ W.pc u j < 847) (hn : trn W t i = trn W u j) :
    W.pc t i < 575 ↔ W.pc u j < 575 := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · omega
  · exact (one_kind hm hi hj hp hp' h1 h2 hn).elim
  · exact (one_kind hm.symm hj hi hp' hp h2 h1 hn.symm).elim
  · omega

/-- **What is stored for one byte is stored once**: by one record. -/
theorem put_one (TN : Lanes W N) {t t' : Thread k} {i i' q q' o : Nat} (hi : i < (W.runs t).length) (hi' : i' < (W.runs t').length) (hp : W.Past t i) (hp' : W.Past t' i') (hq : q ≤ 21119) (hq' : q' ≤ 21119) (h : W.Told t i q) (h' : W.Told t' i' q') (hs : W.Spot t i q o) (hs' : W.Spot t' i' q' o) : t = t' ∧ i = i' ∧ q = q' := by
  obtain ⟨u, j, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h
  obtain ⟨u', j', b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := h'
  have h32 := ln_lt t; have h32' := ln_lt t'
  have owc : ∀ {p c : Nat}, (p, c) ∈ owSt → c ≤ 8 ∧ c % 4 = 0 := fun h => (by decide : ∀ x ∈ owSt, x.2 ≤ 8 ∧ x.2 % 4 = 0) _ h
  have sl := fun (r : Nat) => scr_lt (show r % 240 < 240 from Nat.mod_lt _ (by decide))
  -- one kind of store, for one place
  have key : q = q' ∧ (W.pc t i ∈ [537, 804, 823] ∧ W.pc t' i' ∈ [537, 804, 823] ∨ (W.pc t i = 496 ∨ W.pc t i = 763) ∧ (W.pc t' i' = 496 ∨ W.pc t' i' = 763) ∧ ln t % 16 = ln t' % 16 ∨ W.pc t i ∈ wtSt ∧ W.pc t' i' ∈ wtSt ∨ ∃ c, (W.pc t i, c) ∈ owSt ∧ (W.pc t' i', c) ∈ owSt) := by
    have s1 := sl q; have s2 := sl q'
    rcases hs with ⟨c1, x, c2, c3⟩ | ⟨c1, x, c2, c3⟩ | ⟨c1, x, c2, c3⟩ | ⟨c, c1, x, c2, c3⟩ <;> rcases hs' with ⟨d1, y, d2, d3⟩ | ⟨d1, y, d2, d3⟩ | ⟨d1, y, d2, d3⟩ | ⟨c', d1, y, d2, d3⟩
    · exact ⟨by omega, .inl ⟨c1, d1⟩⟩
    · exfalso; omega
    · exfalso; omega
    · exfalso; have := owc d1; omega
    · exfalso; omega
    · obtain ⟨e1, e2⟩ := scale_cell hq hq' (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) c2 d2 (c3.symm.trans d3)
      exact ⟨e2, .inr (.inl ⟨c1, d1, e1⟩)⟩
    · exfalso; omega
    · exfalso; have := owc d1; omega
    · exfalso; omega
    · exfalso; omega
    · exact ⟨by omega, .inr (.inr (.inl ⟨c1, d1⟩))⟩
    · exfalso; have := owc d1; omega
    · exfalso; have := owc c1; omega
    · exfalso; have := owc c1; omega
    · exfalso; have := owc c1; omega
    · have e1 := owc c1; have e2 := owc d1
      obtain ⟨e3, rfl⟩ : q = q' ∧ c = c' := by omega
      exact ⟨e3, .inr (.inr (.inr ⟨c, c1, d1⟩))⟩
  obtain ⟨rfl, key⟩ := key
  obtain ⟨rfl, tr⟩ := tells_one TN a2 b2 a3 b3 a4 b4 (a6.symm.trans b6)
  have hm : Mate t t' := a1.symm.trans b1
  have ht : trn W t i = trn W t' i' := by rw [← a5, ← b5, tr]
  have once : W.pc t i = W.pc t' i' → W.pc t i ∈ pullSt → t = t' → t = t' ∧ i = i' := fun h1 h2 h3 => by
    subst h3
    obtain ⟨⟨p, S⟩, k1, k2⟩ := after_ok.2 _ h2
    have k2 : p = W.pc t i := k2
    exact ⟨rfl, (W.way t).once_eq (List.all_eq_true.1 after_ok.1 _ k1) hi hi' (by rw [k2]; exact .head _) (by rw [k2, h1]; exact .head _) ht⟩
  suffices t = t' ∧ i = i' from ⟨this.1, this.2, rfl⟩
  rcases key with ⟨c1, d1⟩ | ⟨c1, d1, e1⟩ | ⟨c1, d1⟩ | ⟨c, c1, d1⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at c1 d1
    have hb := same_body hm hi hi' hp hp' (by omega) (by omega) ht
    have hpc : W.pc t i = W.pc t' i' := by
      rcases c1 with h | h | h <;> rcases d1 with h' | h' | h'
      · omega
      · omega
      · omega
      · omega
      · omega
      · have := a8 (.inr h); have := b9 h'; omega
      · omega
      · have := b8 (.inr h'); have := a9 h; omega
      · omega
    obtain ⟨K, hK⟩ : ∃ K, (W.pc t i, K) ∈ lone1 ++ lone2 := by
      rcases c1 with h | h | h <;> rw [h]
      · exact ⟨526, by decide⟩
      · exact ⟨793, by decide⟩
      · exact ⟨812, by decide⟩
    exact lone_one hm hK hi hi' hp hp' rfl hpc.symm ht
  · have hb := same_body hm hi hi' hp hp' (by omega) (by omega) ht
    have h1 := a10 c1; have h2 := b10 d1
    exact once (by omega) (by simp only [pullSt, List.mem_cons, List.not_mem_nil, or_false]; omega) (hm.eq (by omega))
  · obtain rfl := a11 (.inl c1)
    obtain rfl := b11 (.inl d1)
    simp only [wtSt, List.mem_cons, List.not_mem_nil, or_false] at c1 d1
    have hb := same_body hm hi hi' hp hp' (by omega) (by omega) ht
    exact once (by omega) (by simp only [pullSt, List.mem_cons, List.not_mem_nil, or_false]; omega) rfl
  · obtain rfl := a11 (.inr ⟨c, c1⟩)
    obtain rfl := b11 (.inr ⟨c, d1⟩)
    simp only [owSt, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at c1 d1
    have hb := same_body hm hi hi' hp hp' (by omega) (by omega) ht
    exact once (by omega) (by simp only [pullSt, List.mem_cons, List.not_mem_nil, or_false]; omega) rfl

/-- **Two writes of one byte are one**, or one copy's. -/
theorem put_same (TN : Totals W N) {a b : W.E} {t : Thread k} {i : Nat} (ha : W.Put a t i) (hb : W.Put b t i) : a = b ∨ W.H.SameUnit a b := by
  rcases ha with ⟨h1, e0, y, b1, h2, h3⟩ | ⟨h1, fp, n, h2, h3⟩ <;> rcases hb with ⟨h1', e0', y', b1', h2', h3'⟩ | ⟨h1', fp', n', h2', h3'⟩
  · right
    obtain ⟨δ, hx⟩ : ∃ δ, (W.pc t i, δ) ∈ pullOut := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with h | h | h <;> rw [h]
      · exact ⟨0, by simp [pullOut]⟩
      · exact ⟨0, by simp [pullOut]⟩
      · exact ⟨2048, by simp [pullOut]⟩
    obtain ⟨-, -, h4, -⟩ := out_events TN hx h2
    rw [h4 h2'] at h3'
    exact ⟨e0, by simp [Exec.issueOf, h3], by simp [Exec.issueOf, h3']⟩
  · exfalso; exact (by decide : ∀ p ∈ [537, 804, 823], p ∉ pullSt) _ h1 h1'
  · exfalso; exact (by decide : ∀ p ∈ [537, 804, 823], p ∉ pullSt) _ h1' h1
  · left; exact own_one h3 rfl h2 h2'

/-- **What is written for a place is over at the place's add**: a store itself, a copy at the wait for it. -/
theorem put_heard (TN : Totals W N) {e a : W.E} {t u : Thread k} {i iu q : Nat} (he : W.Put e t i) (h : W.Told t i q) (ha : W.AddOf q u iu a) :
    (W.H.proxy e = .generic ∧ W.H.BasePath e a) ∨ W.pc t i ∈ [537, 804, 823] ∧ ∃ f, W.H.CompletedBy e f ∧ (∀ t' r k' n, W.H.ev f ≠ .own t' r k' (.asyncWait (.groupRead n))) ∧ W.H.BasePath f a := by
  obtain ⟨v, j, a1, a2, a3, a4, a5, a6, -⟩ := h
  obtain ⟨c1, c2, y, c3⟩ := ha
  have hi := ev_lt c3
  have hp := past_of c3
  obtain ⟨d1, d2⟩ := adds_tell TN.toLanes hi hp c1
  obtain ⟨rfl, tr⟩ := tells_one TN.toLanes a2 hi a3 hp a4 d1 (by rw [← a6, ← c2, d2])
  have ht : trn W t i = trn W v iu := by rw [← a5, tr]
  rcases he with ⟨h1, e0, y0, b, h2, h3⟩ | ⟨h1, fp, n, h2, -⟩
  · exact .inr ⟨h1, pulled_copy TN c3 c1 a1.symm h1 ht h2 h3⟩
  · exact .inl ⟨proxy_own h2 (by simp), (pulled TN c3 c1).2.2 a1.symm h1 ht h2⟩
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.put_one
