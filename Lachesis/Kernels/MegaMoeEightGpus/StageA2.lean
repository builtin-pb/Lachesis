import Kernels.MegaMoeEightGpus.StageA

/-! # The loaders' tasks: kind, rows, and which maps they name -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem la_doms : domOk 1226 [(1288, 1450)] = true ∧ domOk 1223 [(1224, 1450)] = true ∧ domOk 1307 [(1308, 1450)] = true ∧ domOk 1328 [(1329, 1450)] = true := by decide +kernel
theorem la_doms' : domOk 1642 [(1643, 1952)] = true ∧ domOk 1638 [(1639, 1952)] = true ∧ domOk 1659 [(1660, 1952)] = true ∧ domOk 1671 [(1672, 1952)] = true := by decide +kernel
theorem la_sorts : ∀ q, 1288 ≤ q → q < 1450 → (sortAt laS.T q).isSome := fun q h1 h2 => by
  have := (by decide : ∀ j < 162, (sortAt laS.T (1288 + j)).isSome) (q - 1288) (by omega)
  rwa [show 1288 + (q - 1288) = q by omega] at this
theorem lb_sorts : ∀ q, 1643 ≤ q → q < 1952 → (sortAt lbS.T q).isSome := fun q h1 h2 => by
  have := (by decide : ∀ j < 309, (sortAt lbS.T (1643 + j)).isSome) (q - 1643) (by omega)
  rwa [show 1643 + (q - 1643) = q by omega] at this

namespace World
/-- A task's kind is one of 1 to 4, or 0 for the end. -/
theorem kind_le {c n y : Nat} (h : W.Posted c n 0 y) : y ≤ 4 := by
  obtain ⟨u, iu, c1, c2, -, -, -, -, T, tm, a1, a2, a3⟩ := h
  have K := kind_count iu c1.le c2
  simp only [taskT8, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at a1
  rcases a1 with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases a2 <;> simp only [Term.eval] at a3 <;> omega

/-- **A loader behind its branch away knows its task's kind**, in what lines it may be with it, and what the kind has made of a number of head `H` in the lines behind. -/
theorem on_task {p0 p1 x j Q e : Nat} {D D0 : List (Nat × Nat)} {A : Walk} (hx : (p0, p1, x, j, Q, D, A) ∈ loads7) {S : Sorts} (ok : S.ok = true) (hV : S.V = ans p0 0) (hE : S.E = Q) {a b : Nat} (hd : domOk Q [(a, b)] = true)
    (hsub : ∀ q, a ≤ q → q < b → within D q = true ∧ (sortAt S.T q).isSome ∧ q < tlen) (hQ : Q < a) {m1 a1 : Nat} (hinfo : (p0, 0, m1, a1) ∈ infos) (hm1 : 0 < m1) (hD0 : domOk p0 D0 = true) (hD0' : ∀ q, within D0 q = true → q ≠ p0 ∧ q < tlen) (hQ0 : within D0 Q = true) (hDD : ∀ q, a ≤ q → q < b → within D0 q = true)
    (hdj : ((Instr.dsts (line p0).2)[0]?).isSome) (hp0 : p0 < 6503) {t : Thread k} (hK : within D0 (lp t).K = false ∧ (lp t).K ≠ p0) {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : a ≤ W.pc t i ∧ W.pc t i < b) :
    ∃ n, rnd W t i = n + 1 ∧ W.Posted t.1 n 0 (W.ρ t i (ans p0 0)) ∧ W.ρ t i (ans p0 0) ∈ sorts ∧ (∃ s, sortAt S.T (W.pc t i) = some s ∧ W.ρ t i (ans p0 0) ∈ s) ∧
      ∀ H v f, (H, v, f) ∈ S.F → domOk H [(H + 1, e)] = true → a ≤ H → H < b → headOfVar v = some H → 100000 ≤ v → H < W.pc t i → W.pc t i < e → e ≤ b → W.ρ t i v = f (W.ρ t i (ans p0 0)) := by
  have T := W.way t
  have win : ∀ {q}, a ≤ q ∧ q < b → within [(a, b)] q = true := fun h => by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact h
  have win' : ∀ {a b q : Nat}, within [(a, b)] q = true → a ≤ q ∧ q < b := fun h => by simpa only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] using h
  obtain ⟨J, hJ, hJQ, hin⟩ := T.since_dom hd hi (win h) (hsub _ h.1 h.2).2.2
  have hJQ : W.pc t J = Q := hJQ
  have hJl : J < (W.runs t).length := by omega
  obtain ⟨n0, -, g2⟩ := word_seen hinfo hD0 hD0' hm1 (by decide) (by decide) hdj hK hJl.le (hp.mono hJ.le) (by rw [hJQ]; exact hQ0) hp0
  obtain ⟨n, g3, g4⟩ := word_seen hinfo hD0 hD0' hm1 (by decide) (by decide) hdj hK hi hp (hDD _ h.1 h.2) hp0
  have hne := begun hx hJl hJQ ((hsub _ (win' (hin (J + 1) (by omega) (by omega))).1 (win' (hin (J + 1) (by omega) (by omega))).2).1)
  have hk : W.ρ t J S.V ∈ sorts := by
    rw [hV]
    have := kind_le g2
    simp only [Nat.zero_add] at g2
    generalize W.ρ t J (ans p0 0) = y at *
    have : y ≠ 0 := fun h => by rw [h] at hne; exact hne rfl
    simp only [sorts, List.mem_cons, List.not_mem_nil, or_false]; omega
  have key := fun {i} (h1 : J < i) (h2 : i ≤ (W.runs t).length) (h3 : ∀ m, J < m → m ≤ i → a ≤ W.pc t m ∧ W.pc t m < b) => sorted ok (hJQ.trans hE.symm) hk h1 h2 fun m h4 h5 => (hsub _ (h3 m h4 h5).1 (h3 m h4 h5).2).2.1
  obtain ⟨k1, ⟨s, k2, k3⟩, -⟩ := key hJ hi fun m h1 h2 => win' (hin m h1 h2)
  rw [hV] at k1 k3 hk key
  refine ⟨n, g3, g4, k1 ▸ hk, ⟨s, k2, k1 ▸ k3⟩, fun H v f hF hdH h1 h2 hv hv' h3 h4 h5 => ?_⟩
  obtain ⟨J', q1, q2, q3⟩ := T.since_dom hdH hi (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact ⟨h3, h4⟩) (hsub _ h.1 h.2).2.2
  have q2 : W.pc t J' = H := q2
  have hJJ : J < J' := by
    by_contra hc
    rcases Nat.lt_or_ge J' J with q4 | q4
    · have := (win' (q3 J q4 hJ.le)).1; have hJQ : (W.st t J).pc = Q := hJQ; omega
    · obtain rfl : J' = J := by omega
      omega
  obtain ⟨r1, -, r2⟩ := key hJJ (by omega) fun m h1 h2 => win' (hin m h1 (by omega))
  rw [k1, ← r2 H v f hF q2]
  exact T.same hv hv' q1.le hi fun m h6 h7 h8 => by have := (win' (q3 m h6 h7)).1; omega

/-- **The tokens' loader's task**, from line 1288 on: its kind. -/
theorem la_task {t : Thread k} (hw : wp t = 4) {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 1288 ≤ W.pc t i ∧ W.pc t i < 1450) :
    ∃ n, rnd W t i = n + 1 ∧ W.Posted t.1 n 0 (W.ρ t i (ans 1223 0)) ∧ W.ρ t i (ans 1223 0) ∈ sorts ∧ (∃ s, sortAt laS.T (W.pc t i) = some s ∧ W.ρ t i (ans 1223 0) ∈ s) ∧
      (1307 < W.pc t i → W.ρ t i 118176 = [0, 1310720, 2621440, 3670016, 4980736].getD (W.ρ t i (ans 1223 0)) 0) ∧ (1328 < W.pc t i → W.ρ t i 119200 = [0, 1572864, 2883584, 3932160, 5242880].getD (W.ρ t i (ans 1223 0)) 0) := by
  have hl : (lp t).K = 1221 := by unfold lp lpOf; rw [hw]; rfl
  obtain ⟨n, h1, h2, h3, h4, h5⟩ := on_task (S := laS) (.head _) laS_ok rfl rfl (a := 1288) (b := 1450) (e := 1450) (D0 := [(1224, 1450)]) la_doms.1 (fun q h1 h2 => ⟨by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact ⟨h1, h2⟩, la_sorts q h1 h2, by unfold tlen; omega⟩) (by decide) (m1 := 1) (a1 := 117152) (by decide) (by decide) la_doms.2.1
    (fun q h => by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h; unfold tlen; omega) (by decide) (fun q h1 h2 => by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega) (by decide +kernel) (by decide) (by rw [hl]; decide) hi hp h
  exact ⟨n, h1, h2, h3, h4, fun h => h5 1307 118176 _ (.head _) la_doms.2.2.1 (by decide) (by decide) (by decide +kernel) (by decide) h (by omega) le_rfl, fun h => h5 1328 119200 _ (.tail _ (.head _)) la_doms.2.2.2 (by decide) (by decide) (by decide +kernel) (by decide) h (by omega) le_rfl⟩

/-- **The weights' loader's task**, from line 1643 on: its kind, and the maps that it names. -/
theorem lb_task {t : Thread k} (hw : wp t = 5) {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 1643 ≤ W.pc t i ∧ W.pc t i < 1952) :
    ∃ n, rnd W t i = n + 1 ∧ W.Posted t.1 n 0 (W.ρ t i (ans 1638 0)) ∧ W.ρ t i (ans 1638 0) ∈ sorts ∧ (∃ s, sortAt lbS.T (W.pc t i) = some s ∧ W.ρ t i (ans 1638 0) ∈ s) ∧
      (1659 < W.pc t i → W.ρ t i 124064 = [0, 1835008, 3145728, 4194304, 5505024].getD (W.ρ t i (ans 1638 0)) 0) ∧ (1671 < W.pc t i → W.ρ t i 124832 = [0, 2097152, 3407872, 4456448, 5767168].getD (W.ρ t i (ans 1638 0)) 0) := by
  have hl : (lp t).K = 1636 := by unfold lp lpOf; rw [hw]; rfl
  obtain ⟨n, h1, h2, h3, h4, h5⟩ := on_task (S := lbS) (.tail _ (.head _)) lbS_ok rfl rfl (a := 1643) (b := 1952) (e := 1952) (D0 := [(1639, 1952)]) la_doms'.1 (fun q h1 h2 => ⟨by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.or_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact .inr ⟨h1, h2⟩, lb_sorts q h1 h2, by unfold tlen; omega⟩) (by decide) (m1 := 4) (a1 := 123296) (by decide) (by decide) la_doms'.2.1
    (fun q h => by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h; unfold tlen; omega) (by decide) (fun q h1 h2 => by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega) (by decide +kernel) (by decide) (by rw [hl]; decide) hi hp h
  exact ⟨n, h1, h2, h3, h4, fun h => h5 1659 124064 _ (.head _) la_doms'.2.2.1 (by decide) (by decide) (by decide +kernel) (by decide) h (by omega) le_rfl, fun h => h5 1671 124832 _ (.tail _ (.head _)) la_doms'.2.2.2 (by decide) (by decide) (by decide +kernel) (by decide) h (by omega) le_rfl⟩
end World
end Lachesis.MegaMoeEightGpus
