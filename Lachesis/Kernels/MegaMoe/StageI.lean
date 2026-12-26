import Kernels.MegaMoe.StageH

/-! # Every write of a stage's word sets it up, or keeps to the plan -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}
namespace World

theorem arr_full {c s m p : Nat} {a : W.E} : (stageP W).arr ⟨true, c, s⟩ m p a ↔ s < 5 ∧ ∃ (t : Thread k) (i j : Nat) (i0 : W.E), W.Past t i ∧ i < (W.runs t).length ∧ (W.pc t i, j) ∈ fullL ∧ stp W t i = 5 * m + s + 1 ∧
    ((if j = 2 then rk t = 1 ∧ c = ld t.1 else t.1.val = c) ∧ p = (if c % 2 = 0 ∨ j < 2 then j else j - 1)) ∧ Hit W t i c (205664 + 8 * s) (updOf W c (5 * m + s) j) a i0 := by
  simp only [stageP, SW.off, ite_true]
theorem arr_empty {c s m p : Nat} {a : W.E} : (stageP W).arr ⟨false, c, s⟩ m p a ↔ s < 5 ∧ ∃ (t : Thread k) (i j : Nat) (i0 : W.E), W.Past t i ∧ i < (W.runs t).length ∧ (W.pc t i, j) ∈ emptyL ∧ stp W t i = 5 * m + s + 1 ∧
    ((if j = 0 then rk t = 0 ∧ ld t.1 = ld c else rk t = 1 ∧ t.1.val = c) ∧ p = j) ∧ Hit W t i c (205704 + 8 * s) (.mb 1 0) a i0 := by
  simp only [stageP, SW.off, Bool.false_eq_true, ite_false]

/-- A word by a place in it. -/
theorem word_is {f : Bool} {s o : Nat} {w : SW} (hs : s < 5) (hw : w.s < 5) (h : (if f then 205664 else 205704) + 8 * s ≤ o ∧ o < (if f then 205664 else 205704) + 8 * s + 8) (ho : w.off ≤ o ∧ o < w.off + 8) : w = ⟨f, w.c, s⟩ := by
  obtain ⟨f', c, s'⟩ := w
  unfold SW.off at ho
  simp only at hw ho
  cases f <;> cases f' <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h ho <;> first | (exfalso; omega) | (congr; omega)

/-- **An update of a word that says a stage is full**, by one of the lines `fullL`. -/
theorem full_hit (TN : Totals W N) {t : Thread k} {i j j0 o : Nat} {rc : Rec} {a e0 : W.E} {y : Ev Loc} {w : SW} (hil : i < (W.runs t).length) (hp : W.Past t i) (hx : (W.pc t i, j) ∈ fullL) (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1)))
    (he0 : W.H.ev e0 = .own t (t, i) j0 y) (hroot : e0 = a ∨ W.H.issueOf a = some e0) (hw : W.H.Writes a) (hs : w.s < 5) (hl : W.H.In a (sm w.c o)) (ho : w.off ≤ o ∧ o < w.off + 8) : ∃ m p, (stageP W).arr w m p a := by
  obtain ⟨h24, -, -, hrk⟩ := full_role hx hil hp rfl
  obtain ⟨g, hg⟩ := in_step (List.mem_append_left _ (List.mem_append_left _ hx)) h24 hil hp rfl
  have hoff : 205664 ≤ o ∧ o < 205744 := by unfold SW.off at ho; split at ho <;> omega
  -- what follows from the update
  have done : ∀ {C0 : Nat} {i0 : W.E}, sm w.c o ∈ mb C0 (205664 + 8 * (g % 5)) → C0 = (if j = 2 then ld t.1 else t.1) → Hit W t i C0 (205664 + 8 * (g % 5)) (updOf W t.1 g j) a i0 → ∃ m p, (stageP W).arr w m p a := fun {C0 i0} h1 h2 h3 => by
    obtain ⟨h4, h5, h6⟩ := mem_mb.1 h1
    have hwe := word_is (f := true) (s := g % 5) (w := w) (by omega) hs (by simp only [ite_true]; omega) ho
    rw [hwe]
    refine ⟨g / 5, _, arr_full.2 ⟨by omega, t, i, j, i0, hp, hil, hx, by omega, ⟨?_, rfl⟩, ?_⟩⟩
    · split at h2
      · rename_i hj; simp only [hj, ite_true]; exact ⟨hrk hj, by rw [h4, h2]⟩
      · rename_i hj; simp only [hj, ite_false]; rw [h4, h2]
    · rw [h4, show 5 * (g / 5) + g % 5 = g by omega]
      have : updOf W C0 g j = updOf W t.1 g j := by
        split at h2
        · rename_i hj; subst hj; rfl
        · rw [h2]
      rw [this]; exact h3
  rcases full_rec TN hx hil hp rfl hg hr hv with ⟨sem, u, ⟨-, hsem⟩, hrc⟩ | ⟨-, a1, a2, rest, u, hrc, q1, q2, q3, q4⟩
  · obtain ⟨rfl, hev⟩ := own_lone hr he0 hroot hrc
    have h1 : sm w.c o ∈ mb (if j = 2 then ld t.1.val else t.1.val) (205664 + 8 * (g % 5)) := by have h := hl; unfold Exec.In Exec.fp at h; rw [hev] at h; exact h
    refine done h1 rfl ⟨⟨0, _, hev⟩, .inl ⟨rfl, sem, _, _, hev, ?_, .inr rfl⟩⟩
    rw [hsem]; unfold semA; split <;> exact ⟨_, _, rfl⟩
  · obtain ⟨b, b0, u', j', x, hev, h1, h2, h3, h4, h5, h6⟩ := unit_lone hr he0 hroot hw (by rw [hrc]; intro st hst e he; rw [List.mem_singleton.1 hst] at he; exact ⟨_, List.mem_singleton.1 he⟩)
    have h7 : sm w.c o ∈ b0.fp := by have h := hl; unfold Exec.In Exec.fp at h; rw [hev] at h; rw [← h4]; exact h
    have hb0w : b0.op.writes = true := by rw [← h6]; unfold Exec.Writes at hw; rw [hev] at hw; simpa [Exec.acc?, hev] using hw
    have h8 : b0 = .signal (mb t.1 (205664 + 8 * (g % 5))) (updOf W t.1 g j) u := by
      rw [hrc] at h1
      obtain ⟨un, g1, g2⟩ := Option.bind_eq_some_iff.1 h1
      have g1 := List.mem_of_getElem? g1
      have g2 := List.mem_of_getElem? g2
      rw [List.mem_singleton.1 g1] at g2
      rcases List.mem_append.1 g2 with g2 | g2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at g2
        rcases g2 with rfl | rfl | rfl
        · rw [q1] at hb0w; cases hb0w
        · exact absurd h7 (q4 _ (.inl rfl) _ _ (by omega) (by omega))
        · rfl
      · exact absurd h7 (q4 _ (.inr g2) _ _ (by omega) (by omega))
    have h9 := signal_eq h4 h5 h8
    have hj2 : j ≠ 2 := fun h => by subst h; have := (by decide : ∀ y ∈ fullL, y.2 = 2 → True); rw [hrc] at hr; exact absurd (full_rec TN hx hil hp rfl hg hr (by rw [← hrc]; exact hv)) (by
        rintro (⟨_, _, -, h⟩ | ⟨h, -⟩)
        · cases h
        · omega)
    rw [h8] at h7
    refine done h7 (by rw [ite_eq_right hj2]) ⟨⟨0, _, h2⟩, .inr ⟨u, by rw [hev, h9]⟩⟩

theorem _root_.Lachesis.MegaMoe.empty_roles : (emptyL.all fun (p, j) => Nat.ble 24 p && placeL.any (fun y => Nat.beq y.1 p && (y.2.1 == false) && Nat.beq y.2.2.1 205704 && Nat.beq y.2.2.2 4) && (bif Nat.beq j 0 then Nat.beq p 2209 || Nat.beq p 2306 else Nat.beq j 1 && arrL.any fun y => Nat.beq y.1 p && (y.2.1 == false) && Nat.beq y.2.2.1 205704 && Nat.beq y.2.2.2 0) && (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || (Nat.beq w 6 && Nat.beq r j)) = true := by decide +kernel
theorem empty_role {p j : Nat} (hx : (p, j) ∈ emptyL) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) :
    24 ≤ p ∧ (p, false, 205704, 4) ∈ placeL ∧ wp t = 6 ∧ rk t = j ∧ (j = 0 ∧ (p = 2209 ∨ p = 2306) ∨ j = 1 ∧ (p, false, 205704, 0) ∈ arrL) := by
  have h := List.all_eq_true.1 empty_roles _ hx
  simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h2'⟩, h3⟩ := h
  obtain ⟨⟨p', l', b', n'⟩, h4, h5⟩ := List.any_eq_true.1 h2
  simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h5
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h5
  have h6 := List.all_eq_true.1 (List.all_eq_true.1 h3 (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
  have h7 := role hi hp (by rw [hpc]; exact h1)
  rw [hpc] at h7
  rw [h7, Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h6
  refine ⟨h1, h4, h6.1, h6.2, ?_⟩
  cases hj : Nat.beq j 0 with
  | true =>
    rw [hj, Bool.cond_true, Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at h2'
    exact .inl ⟨Nat.beq_eq.mp hj, h2'⟩
  | false =>
    rw [hj, Bool.cond_false, Bool.and_eq_true, Nat.beq_eq] at h2'
    obtain ⟨⟨a1, a2, a3, a4⟩, h8, h9⟩ := List.any_eq_true.1 h2'.2
    simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h9
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h9
    exact .inr ⟨h2'.1, h8⟩

/-- **An update of a word that says a stage is empty**, by one of the lines `emptyL`. -/
theorem empty_hit {t : Thread k} {i j j0 o : Nat} {rc : Rec} {a e0 : W.E} {y : Ev Loc} {w : SW} (hil : i < (W.runs t).length) (hp : W.Past t i) (hx : (W.pc t i, j) ∈ emptyL) (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1)))
    (he0 : W.H.ev e0 = .own t (t, i) j0 y) (hroot : e0 = a ∨ W.H.issueOf a = some e0) (hw : W.H.Writes a) (hs : w.s < 5) (hl : W.H.In a (sm w.c o)) (ho : w.off ≤ o ∧ o < w.off + 8) : ∃ m p, (stageP W).arr w m p a := by
  obtain ⟨h24, hpl, -, hrk, hkind⟩ := empty_role hx hil hp rfl
  obtain ⟨g, hg⟩ := in_step (List.mem_append_left _ (List.mem_append_right _ hx)) h24 hil hp rfl
  have hoff : 205664 ≤ o ∧ o < 205744 := by unfold SW.off at ho; split at ho <;> omega
  have hst : (stp W t i + 4) % 5 = g % 5 := by omega
  have done : ∀ {C0 : Nat} {i0 : W.E}, sm w.c o ∈ mb C0 (205704 + 8 * (g % 5)) → (if j = 0 then ld t.1 = ld C0 else t.1.val = C0) → Hit W t i C0 (205704 + 8 * (g % 5)) (.mb 1 0) a i0 → ∃ m p, (stageP W).arr w m p a := fun {C0 i0} h1 h2 h3 => by
    obtain ⟨h4, h5, h6⟩ := mem_mb.1 h1
    have hwe := word_is (f := false) (s := g % 5) (w := w) (by omega) hs (by simp only [Bool.false_eq_true, ite_false]; omega) ho
    rw [hwe]
    refine ⟨g / 5, _, arr_empty.2 ⟨by omega, t, i, j, i0, hp, hil, hx, by omega, ⟨?_, rfl⟩, by rw [h4]; exact h3⟩⟩
    rcases hkind with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · simp only [ite_true] at h2 ⊢; exact ⟨hrk, by rw [h4]; exact h2⟩
    · simp only [show (1 : Nat) ≠ 0 by decide, ite_false] at h2 ⊢; exact ⟨hrk, by rw [h4]; exact h2⟩
  rcases hkind with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
  · obtain ⟨-, a0, h3, h4⟩ := place_at hpl hil hp rfl
    rw [hst] at h4
    simp only [Bool.false_eq_true, ite_false] at h4
    obtain ⟨u0, u1, hrc⟩ := signals (p := W.pc t i) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) hil hp rfl hr hv h3 h4 (by unfold smBytes; omega) (by omega)
    obtain ⟨b, b0, u', j', x, hev, h1, h2, h5, h6, h7, h8⟩ := unit_lone hr he0 hroot hw (by rw [hrc]; intro st hst e he; rw [List.mem_singleton.1 hst] at he; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at he; exact ⟨_, he⟩)
    have h9 : ∃ r < 2, ∃ v, b0 = .signal (mb (ld t.1 + r) (205704 + 8 * (g % 5))) (.mb 1 0) v := by
      rw [hrc] at h1
      obtain ⟨un, g1, g2⟩ := Option.bind_eq_some_iff.1 h1
      have g1 := List.mem_of_getElem? g1
      have g2 := List.mem_of_getElem? g2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at g1
      rcases g1 with rfl | rfl
      · exact ⟨0, by decide, _, List.mem_singleton.1 g2⟩
      · exact ⟨1, by decide, _, List.mem_singleton.1 g2⟩
    obtain ⟨r, hr2, v, h9⟩ := h9
    have h10 : sm w.c o ∈ b0.fp := by have h := hl; unfold Exec.In Exec.fp at h; rw [hev] at h; rw [← h6]; exact h
    have h11 := signal_eq h6 h7 h9
    rw [h9] at h10
    refine done h10 (by simp only [ite_true]; unfold ld; omega) ⟨⟨0, _, h2⟩, .inr ⟨v, by rw [hev, h11]⟩⟩
  · obtain ⟨sem, sp, y', a', tx, vt, u, h5, h6, h7, h8⟩ := stage_arr (List.mem_cons_of_mem _ hk) hil hp rfl hr hv
    have h7 := h7 (fun h => by rw [h] at hx; revert hx; decide)
    subst h7
    rw [hst] at h8
    simp only [Bool.false_eq_true, ite_false] at h8
    obtain ⟨rfl, hev⟩ := own_lone hr he0 hroot h8
    have h1 : sm w.c o ∈ mb t.1.val (205704 + 8 * (g % 5)) := by have h := hl; unfold Exec.In Exec.fp at h; rw [hev] at h; exact h
    exact done h1 (by simp) ⟨⟨0, _, hev⟩, .inl ⟨rfl, _, _, _, hev, ⟨_, _, rfl⟩, .inr rfl⟩⟩

/-- **An event that writes a stage's word** sets it up, or keeps to the plan. -/
theorem stage_hit (TN : Totals W N) {a : W.E} {w : SW} {o : Nat} (hs : w.s < 5) (hl : W.H.In a (sm w.c o)) (ho : w.off ≤ o ∧ o < w.off + 8) (hi : ¬W.H.IsInit a) (hw : W.H.Writes a) :
    (∃ (p n0 n1 : Nat) (u : Thread k) (iz : Nat) (n : MbCount), (p, w.off, n0, n1) ∈ inits ∧ u.1.val = w.c ∧ W.pc u iz = p ∧ iz < (W.runs u).length ∧ W.Past u iz ∧ W.H.ev a = .own u (u, iz) 0 (.acc ⟨mb w.c w.off, .fresh n⟩)) ∨ ∃ m p, (stageP W).arr w m p a := by
  have hoff : 205664 ≤ w.off ∧ w.off + 8 ≤ 205744 ∧ w.off % 8 = 0 := by unfold SW.off; split <;> omega
  obtain ⟨t, i, rc, hr, hv, hp, ⟨e0, j, y, he0, hroot⟩, hld, hpc, h24, hil⟩ := stage_write hl hi hw (by omega) (by omega)
  rcases List.mem_append.1 hpc with hpc | hpc
  · rcases List.mem_append.1 hpc with hpc | hpc
    · left
      obtain ⟨⟨p, o', n0, n1⟩, h1, h2⟩ := (by decide : ∀ p ∈ [168, 170, 172, 174, 176, 178, 180, 182, 184, 186], ∃ y ∈ inits, y.1 = p) _ hpc
      simp only at h2
      obtain ⟨-, n, -, h3⟩ := init_at h1 hil hp h2.symm
      rw [List.getElem?_eq_getElem hil] at hr
      rw [Option.some.inj hr] at h3
      obtain ⟨-, h4⟩ := own_lone (by rw [List.getElem?_eq_getElem hil]; exact hr) he0 hroot h3
      have h5 : sm w.c o ∈ mb t.1.val o' := by have h := hl; unfold Exec.In Exec.fp at h; rw [h4] at h; exact h
      obtain ⟨h6, h7⟩ := word_eq h5 ho hoff.2.2 (init_facts h1).2.2.2.2.1
      subst h7
      exact ⟨p, n0, n1, t, i, n, h1, h6, h2.symm, hil, hp, by rw [h4, h6]⟩
    · right
      obtain ⟨⟨p, j'⟩, h1, h2⟩ := List.mem_map.1 hpc
      simp only at h2; subst h2
      exact full_hit TN hil hp h1 hr hv he0 hroot hw hs hl ho
  · right
    obtain ⟨⟨p, j'⟩, h1, h2⟩ := List.mem_map.1 hpc
    simp only at h2; subst h2
    exact empty_hit hil hp h1 hr hv he0 hroot hw hs hl ho
end World
end Lachesis.MegaMoe
