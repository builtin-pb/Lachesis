import Kernels.MegaMoe.NumL
import Kernels.MegaMoe.MidH

/-! # Who writes the numbers between the products and their scales, and that it is done -/

namespace Lachesis.MegaMoe.Num
open Lachesis.MegaMoe Front Flow Warp Exec World Epi

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t u v : Thread k} {i j : Nat}

/-- **Who writes a byte between the products**: a copy of rows, or a loop's store of a scale. -/
theorem mid_writer (TN : Totals W N) {w : W.E} {l : Loc} {o : Nat} (ho : k.allocLoc 1 (bufA k + o) = some l) (h1 : 246465792 ≤ o) (h2 : o < 300532992) (hw : W.H.Writes w) (hi : ¬W.H.IsInit w) (hl : W.H.In w l) :
    ∃ t i, W.Of w t i ∧ (W.pc t i ∈ rowCp ∧ o < 289719552 ∨ (∃ h v, (W.pc t i, h, v) ∈ scaG) ∧ 289719552 ≤ o) := by
  have hR : Midway o := ⟨h1, by omega⟩
  obtain ⟨a, _, _, _, _, hla⟩ := allocLoc_byte ho
  have at_ : ∀ {o'}, k.allocLoc 1 (bufA k + o') = some l → o = o' := fun h => by have := KLaunch.allocLoc_inj h ho; omega
  rcases mid_use TN hi hl ho hR with ⟨t, i, hil, hp, hm, P⟩ | ⟨i0, c, he⟩
  · have hOf := P.facts.2.2.2.2.2.2.1
    rcases mid_forms.2 _ hm with ⟨h, v, hx⟩ | ⟨br, H, v, c, hx⟩
    · obtain ⟨n, b, s, y, -, -, a1, a2, a3, a4, a5, -, -, a6⟩ := Epi.sca_is TN hOf hx rfl hl
      obtain ⟨z, z1, z2⟩ := a6 l hl
      have h9 := at_ z2
      have h3 := W.wp_lt t
      have := (scaB_room (y := y) a1 a2 (rk_lt t) (by have := (MegaMoe.sca_row hx hx).1; dsimp only at this; omega) z1).1
      exact ⟨t, i, hOf, .inr ⟨⟨h, v, hx⟩, by omega⟩⟩
    · exfalso
      obtain ⟨n, b, s, -, -, -, -, -, -, a6, -⟩ := Epi.out_is TN hOf hx rfl hl
      obtain ⟨z, z1, z2⟩ := a6 l hl
      have := at_ z2
      unfold Epi.outB at this; omega
  · subst hla
    obtain ⟨t, i, y, g1, hil, hp, g⟩ := mid_copy TN he hl ho hR
    have hop : c.op.writes = true := by simpa [Exec.Writes, Exec.acc?, he] using hw
    rcases g with ⟨g2, g3, -⟩ | ⟨g2, -⟩
    · have hOf : W.Of w t i := ⟨i0, 0, y, g1, .inr (by simp [Exec.issueOf, he])⟩
      obtain ⟨n, b, s, -, -, a3, a4, -, a6⟩ := Epi.mid_is TN hOf hw g3
      obtain ⟨y, z, b1, b2, b3, b4⟩ := (a6 _).1 hl
      have := at_ b4
      have := (cp_row g3 g3).1
      have := W.wp_lt t; have := rk_lt t
      refine ⟨t, i, hOf, .inl ⟨g3, ?_⟩⟩
      unfold Epi.midB at *; omega
    · rw [hop] at g2; cases g2

/-- In a run that ends a copy's write is there. -/
theorem copy_there (TN : Totals W N) (hx : (k.prog d).Executes W.runs W.H) (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hl : W.pc t i ∈ rowCp) : ∃ w, W.H.Writes w ∧ W.Of w t i ∧ ¬W.H.IsInit w := by
  have hr := List.getElem?_eq_getElem hi
  have hpi : W.Past t i := hp.mono (Nat.le_succ i)
  have hv := good_valid hr (fine_all TN hr (hp i (Nat.lt_succ_self i)))
  have ht := List.all_eq_true.1 turn_ok _ hl
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨⟨_, hu, rfl⟩, -⟩, -⟩ := ht
  obtain ⟨ls, ld, v0, hrc, -⟩ := cp_pairs TN hr hpi hv hu rfl
  obtain ⟨name, hinj, h1, h2, -⟩ := id hx
  have hn : (k.prog d).evAt W.runs (.unit t i 0 1) = some (.unit (.own t i 0 0) ⟨ld, .copy (.unit t i 0 0)⟩) := by
    simp only [Prog.evAt, hr, Option.bind_some, hrc]; rfl
  obtain ⟨r, hr1⟩ := h1 _ (by rw [hn]; rfl)
  have h3 := h2 r
  rw [hr1, hn] at h3
  have h3 := Option.some.inj h3
  cases he : W.H.ev r with
  | init => rw [he] at h3; cases h3
  | own => rw [he] at h3; cases h3
  | unit i0 b =>
    rw [he] at h3
    simp only [Event.mapE] at h3
    injection h3 with h4 h5
    have h7 := congrArg Access.op h5
    have hop : b.op.writes = true := by
      have h7 : (Op.copy (Name.unit t i 0 0) : Op _ .unit) = b.op.mapR name := h7
      cases hb : b.op with
      | copy q => rfl
      | _ => rw [hb] at h7; simp only [Op.mapR] at h7; cases h7
    have h8 := h2 i0
    rw [← h4] at h8
    have h9 : (k.prog d).evAt W.runs (.own t i 0 0) = some (.own t (t, i) 0 (.issue .bulkGroup)) := by
      simp only [Prog.evAt, ownAt, hr, Option.bind_eq_bind, Option.bind_some, hrc]; rfl
    rw [h9] at h8
    have h8 := Option.some.inj h8
    have hi0 : ∃ y, W.H.ev i0 = .own t (t, i) 0 y := by
      cases he : W.H.ev i0 with
      | init => rw [he] at h8; cases h8
      | unit => rw [he] at h8; cases h8
      | own t' r' j' y' =>
        rw [he] at h8
        simp only [Event.mapE] at h8
        injection h8 with a1 a2 a3 a4
        subst a1; subst a2; subst a3; exact ⟨_, rfl⟩
    obtain ⟨y, hi0⟩ := hi0
    exact ⟨r, by simpa [Exec.Writes, Exec.acc?, he] using hop, ⟨i0, 0, y, hi0, .inr (by simp [Exec.issueOf, he])⟩, by rintro ⟨_, _, h⟩; rw [he] at h; cases h⟩

/-- And a loop's store, of each of its bytes. -/
theorem scale_there (TN : Totals W N) (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) {q h v0 : Nat} (hx : (q, h, v0) ∈ scaG) (hpc : W.pc t i = q) {z : Nat} (hz : z < 2) {l : Loc}
    (hl : k.allocLoc 1 (bufA k + scaB (W.ρ t i 23468) (W.ρ t i 23532) (rk t) (120 * ((wp t - 8) / 4) + h + W.ρ t i v0) z) = some l) : ∃ w, W.H.Writes w ∧ W.Of w t i ∧ ¬W.H.IsInit w ∧ W.H.In w l := by
  have hr := List.getElem?_eq_getElem hi
  have hpi : W.Past t i := hp.mono (Nat.le_succ i)
  have hd : W.Done t i := hp i (Nat.lt_succ_self i)
  have hv := good_valid hr (fine_all TN hr hd)
  obtain ⟨a, z0, hln, x0, hx0, hxv, -, hva⟩ := scale_at TN hi hpi hx hpc
  obtain ⟨g1, g2⟩ := gst_use hr hv hln hva
  obtain ⟨w, w1, w2⟩ := g2 hd z (by simpa using hz) l (by rw [← hl, hxv]; congr 1; unfold scaB; omega)
  exact ⟨w, (g1 w l w1 w2).2.1, w1, of_not_init w1, w2⟩
end Lachesis.MegaMoe.Num
#print axioms Lachesis.MegaMoe.Num.mid_writer
#print axioms Lachesis.MegaMoe.Num.copy_there
#print axioms Lachesis.MegaMoe.Num.scale_there
