import Kernels.MegaMoe.EpiO4

/-! # A store of one of the epilogue's bytes is ordered with every other use of it -/

namespace Lachesis.MegaMoe.Epi
open Lachesis.MegaMoe Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t : Thread k}

theorem seg_top : (useL.all fun x => match tab segT x.1 with | some a => decide (a ≤ 6) && (!(Nat.beq x.2.1 5) || decide (a ≤ 5)) | none => true) = true ∧ (useL.all fun x => useL.all fun y => !(Nat.beq x.1 y.1) || (Nat.beq x.2.1 y.2.1 && Nat.beq x.2.2 y.2.2)) = true := by decide +kernel

/-- What a byte of a copy's source is: of the first matrix's rows, in the copy's half of them. -/
theorem who_low {g r o : Nat} (hg : g < 2) (hr : r < 2) (h : 17408 + 5120 * g + 2560 * r ≤ o ∧ o < 17408 + 5120 * g + 2560 * r + 2560) : (who false o).1 = 5 ∧ (who false o).2.1 / 5 = r ∧ (17408 ≤ o ∧ o < 27808) := by
  have h1 : Nat.blt o 27648 = true := by rw [blt_dec, decide_eq_true_eq]; omega
  unfold who
  simp only [Bool.cond_false, h1, Bool.cond_true]
  refine ⟨trivial, ?_, by omega⟩
  omega

namespace Use
variable {c o : Nat} {e e' : W.E} {t t' : Thread k} {i i' p p' kd kd' r r' : Nat} {a a' : Int}

theorem kind (U : Use W c o e t i p kd r a) : kd < 8 ∧ r < lns kd := let ⟨_, _, _, _, _, _, _, _, _, _, h, h'⟩ := seg_of U.mem; ⟨h, h'⟩
theorem facts (U : Use W c o e t i p kd r a) : 0 ≤ a ∧ a ≤ 6 ∧ (if two kd then within path2 p = true else within path1 p = true) ∧ a % 2 = (if [1, 2, 4, 5].any (Nat.beq kd) then 1 else 0) ∧ p ∉ wgLs ∧ p ∉ barLs 2 ∧ (puts kd = false → 0 < a) ∧ (kd = 7 → r = (a.toNat / 2 + 1) % 2 ∧ (a = 2 ∨ a = 4 ∨ a = 6)) ∧ (kd = 5 → r / 5 = a.toNat / 2 % 2 ∧ a ≤ 5) := by
  obtain ⟨b, h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := seg_of U.mem
  rw [U.seg] at h1; cases h1
  have h := List.all_eq_true.1 seg_top.1 _ U.mem
  dsimp only at h
  rw [U.seg] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨h2, h.1, h3, h4, h5, h6, h7, h8, fun hk => ⟨h9 hk, h.2.resolve_left fun h10 => ?_⟩⟩
  rw [hk] at h10; cases h10

/-- Uses in one task are of one kind of task. -/
theorem one_kind (U : Use W c o e t i p kd r a) (U' : Use W c o e' t' i' p' kd' r' a') (h : tk W t i = tk W t' i') : two kd = two kd' ∧ (wp t - 8) / 4 = (wp t' - 8) / 4 := by
  have h1 := U.facts.2.2.1
  have h2 := U'.facts.2.2.1
  have e : two kd = two kd' := by
    cases h3 : two kd <;> cases h4 : two kd'
    · rfl
    · exfalso
      rw [h3] at h1; rw [h4] at h2
      exact one_way (U'.cta.trans U.cta.symm) U.warp U'.warp U.lt U'.lt U.past U'.past h (by rw [U.pc]; simpa using h1) (by rw [U'.pc]; simpa using h2)
    · exfalso
      rw [h3] at h1; rw [h4] at h2
      exact one_way (U.cta.trans U'.cta.symm) U'.warp U.warp U'.lt U.lt U'.past U.past h.symm (by rw [U'.pc]; simpa using h2) (by rw [U.pc]; simpa using h1)
    · rfl
  exact ⟨e, by rw [← U.half, ← U'.half, e]⟩

theorem ordinary (U : Use W c o e t i p kd r a) (hk : kd < 7) : ∃ j y, W.H.ev e = .own t (t, i) j y ∧ W.H.tcgen05 e = false ∧ W.H.proxy e = .generic := by
  obtain ⟨x, -, -, -, n, -, -, -, y, h, hd⟩ := U.own hk
  refine ⟨_, _, h, ?_, ?_⟩
  · rcases hd with ⟨-, z, rfl⟩ | ⟨-, v, rfl⟩ <;> simp [Exec.tcgen05, h]
  · rcases hd with ⟨-, z, rfl⟩ | ⟨-, v, rfl⟩ <;> exact proxy_own h (by simp)

/-- What `geo` tells of a thread's own use. -/
theorem tells (U : Use W c o e t i p kd r a) (hk : kd < 7) : ((puts kd = true → ∃ n, who (two kd) o = (kd, r, wp t, ln t, n)) ∧ (puts kd = false → (who (two kd) o).1 = (bif Nat.beq kd 1 then 0 else bif Nat.beq kd 3 then 2 else 6) ∧ (kd ≠ 3 → (who (two kd) o).2.1 = r)) ∧
    if two kd then 17408 ≤ o ∧ o < 37888 else (17408 ≤ o ∧ o < 27808) ∨ (204288 ≤ o ∧ o < 205568)) := by
  obtain ⟨x, h1, h2, -, n, h3, h4, h5, -⟩ := U.own hk
  obtain ⟨-, hco, -⟩ := comes_at U.lt U.past U.mem U.pc
  obtain ⟨-, g2, g3, g4⟩ := geo hk U.kind.2 U.warp (ln_lt t) hco h1 h2 h3 h4 h5
  exact ⟨fun h => ⟨n, g2 h⟩, g3, g4⟩

/-- **Two stores of a byte before one barrier of one task are one.** -/
theorem one_store (U : Use W c o e t i p kd r a) (U' : Use W c o e' t' i' p' kd' r' a') (hw : puts kd = true) (hw' : puts kd' = true) (h : tk W t i = tk W t' i') (ha : a = a') : e = e' := by
  have pk : ∀ kd < 8, puts kd = true → kd < 7 := by decide
  have hk := pk _ U.kind.1 hw
  have hk' := pk _ U'.kind.1 hw'
  obtain ⟨h1, -⟩ := U.one_kind U' h
  obtain ⟨n, h2⟩ := (U.tells hk).1 hw
  obtain ⟨n', h3⟩ := (U'.tells hk').1 hw'
  rw [← h1, h2] at h3
  simp only [Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl, h4, h5, -⟩ := h3
  have htt : t = t' := thr_ext (U.cta.trans U'.cta.symm) h4 h5
  subst htt
  have hp : p = p' := by
    have := List.all_eq_true.1 (List.all_eq_true.1 lines_one _ U.mem) _ U'.mem
    simp only [hw, Nat.beq_refl, U.seg, U'.seg, ha, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at this
    exact Nat.eq_of_beq_eq_true this
  subst hp
  have hout := List.all_eq_true.1 uses_out _ U.mem
  have hk3 : Nat.beq kd 3 = false := by
    have : ∀ kd < 8, puts kd = true → Nat.beq kd 3 = false := by decide
    exact this _ U.kind.1 hw
  rw [Bool.or_eq_true] at hout
  have hout : within [(3590, 3612), (4223, 4246), (4862, 4885)] p = false := by
    rcases hout with h6 | h6
    · rw [show Nat.beq kd 3 = true from h6] at hk3; cases hk3
    · simpa using h6
  have htl : within tailL p = false := by simpa using List.all_eq_true.1 tails.2 _ U.mem
  have hii : i = i' := once U.lt U'.lt U.pc U'.pc (by rw [U.seg]; rfl) hout htl h
  subst hii
  obtain ⟨x, x1, x2, S, n1, g1, g2, g3, y, g4, -⟩ := U.own hk
  obtain ⟨x', x1', x2', S', n1', g1', g2', g3', y', g4', -⟩ := U'.own hk'
  have k3 : kd ≠ 3 := by rintro rfl; cases hk3
  obtain rfl := x2 k3
  obtain rfl := x2' k3
  obtain ⟨-, hco, -⟩ := comes_at U.lt U.past U.mem U.pc
  refine S.one g1 g1' g4 g4' ⟨g2, g3⟩ ⟨g2', g3'⟩ fun {a b} ha hb h7 h8 => ?_
  have q1 := (geo hk U.kind.2 U.warp (ln_lt t) hco (by decide) (fun _ => rfl) ha h7.1 h7.2).2.1 hw
  have q2 := (geo hk U.kind.2 U.warp (ln_lt t) hco (by decide) (fun _ => rfl) hb h8.1 h8.2).2.1 hw
  rw [q1] at q2
  simp only [Prod.mk.injEq] at q2
  exact q2.2.2.2.2

/-- Before a store and any other of the threads' own uses there is a barrier. -/
theorem own_order (U : Use W c o e t i p kd r a) (U' : Use W c o e' t' i' p' kd' r' a') (hw : puts kd = true) (hk' : kd' < 7) (hne : e ≠ e') : W.H.BasePath e e' ∨ W.H.BasePath e' e := by
  have pk : ∀ kd < 8, puts kd = true → kd < 7 := by decide
  have hk := pk _ U.kind.1 hw
  obtain ⟨j, y, h1, h2, -⟩ := U.ordinary hk
  obtain ⟨j', y', h1', h2', -⟩ := U'.ordinary hk'
  have fw := fun h => later_in h1 h1' (U.cta.trans U'.cta.symm) U'.warp U.warp (by rw [U.pc]; exact U.seg) (by rw [U'.pc]; exact U'.seg) (by rw [U.pc]; exact U.facts.2.2.2.2.1) (by rw [U.pc]; exact U.facts.2.2.2.2.2.1) h2 h2' h
  have bw := fun h => later_in h1' h1 (U'.cta.trans U.cta.symm) U.warp U'.warp (by rw [U'.pc]; exact U'.seg) (by rw [U.pc]; exact U.seg) (by rw [U'.pc]; exact U'.facts.2.2.2.2.1) (by rw [U'.pc]; exact U'.facts.2.2.2.2.2.1) h2' h2 h
  rcases Nat.lt_trichotomy (tk W t i) (tk W t' i') with h | h | h
  · exact .inl (fw (.inl h))
  · obtain ⟨g1, g2⟩ := U.one_kind U' h
    rcases lt_trichotomy a a' with h3 | h3 | h3
    · exact .inl (fw (.inr ⟨h, g2.symm, h3⟩))
    · exfalso
      cases hw' : puts kd' with
      | true => exact hne (U.one_store U' hw hw' h h3)
      | false =>
        obtain ⟨n, h4⟩ := (U.tells hk).1 hw
        obtain ⟨h5, -⟩ := (U'.tells hk').2.1 hw'
        rw [← g1, h4] at h5
        have p1 := U.facts.2.2.2.1
        have p2 := U'.facts.2.2.2.1
        rw [h3, p2] at p1
        have key : ∀ kd' < 8, puts kd' = false → kd' < 7 → ((if [1, 2, 4, 5].any (Nat.beq kd') then 1 else 0 : Int) = if [1, 2, 4, 5].any (Nat.beq (bif Nat.beq kd' 1 then 0 else bif Nat.beq kd' 3 then 2 else 6)) then 1 else 0) → False := by decide
        exact key kd' U'.kind.1 hw' hk' (by rw [p1, ← h5])
    · exact .inr (bw (.inr ⟨h.symm, g2, h3⟩))
  · exact .inr (bw (.inl h))
end Use
end Lachesis.MegaMoe.Epi
