import Kernels.MegaMoeEightGpus.DataTop
import Kernels.MegaMoeEightGpus.NumW

/-! # The largest of 32 numbers: the neighbour warp's part through shared memory; then the scale and the bytes -/

namespace Lachesis.MegaMoeEightGpus.Num
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World Epi

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u u' : Thread k} {i i' j : Nat} {c w l T : Nat}

theorem word_of_bytes {n m : Nat} (h : ∀ b < 4, bits n (8 * b) 8 = bits m (8 * b) 8) : n % 2 ^ 32 = m % 2 ^ 32 := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  unfold bits at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3 ⊢
  omega

theorem Here.one_rec {g : Piece} (hg : g ∈ pieces) {p : Nat} (hp : inside g p = true ∨ p = g.st ∨ p = g.s0 ∨ p = g.s1) (H : Here W c w l T u i) (H' : Here W c w l T u' i') (h1 : W.pc u i = p) (h2 : W.pc u' i' = p) : u = u' ∧ i = i' := by
  obtain rfl : u = u' := (show Mate u u' from ⟨Fin.ext (H.cta.trans H'.cta.symm), H.warp.trans H'.warp.symm⟩).eq (H.lane.trans H'.lane.symm)
  refine ⟨rfl, ?_⟩
  obtain ⟨a, c⟩ : (tab segT p).isSome ∧ within tailL p = false := by
    rcases hp with hp | hp
    · exact inside_seg hg hp
    · have h : ∀ g ∈ pieces, ∀ p ∈ [g.st, g.s0, g.s1], (tab segT p).isSome ∧ within tailL p = false := by decide +kernel
      exact h g hg p (by simpa using hp)
  exact once H.lt H'.lt h1 h2 a c (H.task.trans H'.task.symm)

/-- The pieces' lines in shared memory, each by its kind and number. -/
theorem places_ok : ((pieces.zipIdx).all fun (g, i) => Epi.useL.any (fun x => decide (x = (g.st, 0, i % 4))) && Epi.useL.any (fun x => decide (x = (g.ld, 1, i % 4))) && Epi.useL.any (fun x => decide (x = (g.stm, 5, i % 8))) && Epi.useL.any (fun x => decide (x = (g.s0, 2, 2 * (i % 4)))) && Epi.useL.any (fun x => decide (x = (g.s1, 2, 2 * (i % 4) + 1)))) = true := by decide +kernel
theorem uses {g : Piece} {x : Nat} (h : (g, x) ∈ pieces.zipIdx) : (g.st, 0, x % 4) ∈ Epi.useL ∧ (g.ld, 1, x % 4) ∈ Epi.useL ∧ (g.stm, 5, x % 8) ∈ Epi.useL ∧ (g.s0, 2, 2 * (x % 4)) ∈ Epi.useL ∧ (g.s1, 2, 2 * (x % 4) + 1) ∈ Epi.useL := by
  have := List.all_eq_true.1 places_ok _ h
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨⟨⟨⟨_, a, rfl⟩, _, b, rfl⟩, _, c, rfl⟩, _, d, rfl⟩, _, e, rfl⟩ := this
  exact ⟨a, b, c, d, e⟩

/-- What a piece stores of its largest numbers; and that the load comes one barrier later. -/
theorem sides_ok : (pieces.all fun g => (match line g.st with | (none, .st .weak (.sp .shared) 4 _ [x, y]) => (match rd (bankAt g.st) x, rd (bankAt g.st) y with | some a, some b => sameT (strip a) (a0 g.m0.top16) && sameT (strip b) (a0 g.m1.top16) | _, _ => false) | _ => false) &&
    (match tab segT g.st, tab segT g.ld with | some a, some b => decide (a = b - 1) | _, _ => false)) = true := by decide +kernel

theorem line_same {p p' kd r : Nat} (h : (p, kd, r) ∈ Epi.useL) (h' : (p', kd, r) ∈ Epi.useL) (hw : puts kd = true) (hs : tab segT p = tab segT p') : p = p' := by
  have := List.all_eq_true.1 (List.all_eq_true.1 lines_one _ h) _ h'
  simp only [hw, Nat.beq_refl, hs, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at this
  exact Nat.eq_of_beq_eq_true this

/-- **A lane gets the largest numbers of its neighbour warp**, as that warp's lane of its row has stored them in this task. -/
theorem neighbour (F : Finished W) {g : Piece} {x : Nat} (hgx : (g, x) ∈ pieces.zipIdx) (H : Here W c w l T t j) (hp : W.Past t (j + 1)) (hpc : W.pc t j = g.ld) {e : Nat} (he : e < 2) :
    ∃ u i', Here W c (8 + ((w - 8) ^^^ 1)) (l % 4) T u i' ∧ W.pc u i' = g.st ∧ W.ρ t (j + 1) (ans g.ld e) = W.ρ u i' (ans (g.peak e).top16 0) % 2 ^ 32 := by
  have hg : g ∈ pieces := List.fst_mem_of_mem_zipIdx hgx
  obtain ⟨u1, u2, -, -, -⟩ := uses hgx
  have hw : 8 ≤ w ∧ w < 16 := by rw [← H.warp]; exact (comes_at H.lt H.past u2 hpc).1
  have hl : l < 32 := by rw [← H.lane]; exact ln_lt t
  have hx4 : x % 4 < 4 := Nat.mod_lt _ (by decide)
  have hxor : (w - 8) ^^^ 1 < 8 := Nat.xor_lt_two_pow (n := 3) (by omega) (by decide)
  have h2 := load_value F.told u2 (.inl rfl) H.lt hp hpc
  obtain ⟨ev, v, z, hev, hreg⟩ := h2 e he
  have hof : W.Of ev t j := ⟨ev, 0, _, hev, .inl rfl⟩
  have hrd : W.H.Reads ev := by simp [Exec.Reads, Exec.acc?, hev, Op.mapR, Op.reads]
  have hrv : W.H.rv ev = v := by simp [Exec.rv, Exec.acc?, hev, Op.mapR, Op.rv?]
  obtain ⟨O, hO⟩ : ∃ O, O = plc 0 (x % 4) (8 + ((w - 8) ^^^ 1)) (l % 4) e := ⟨_, rfl⟩
  have hplc : plc 1 (x % 4) (wp t) (ln t) e = O := by rw [hO, H.warp, H.lane]; rfl
  rw [hplc] at hev
  have hran : 228352 ≤ O ∧ O + 4 ≤ 229376 := by rw [hO]; simp only [Epi.plc]; omega
  have hfp : W.H.fp ev = piece k c O 4 := by rw [fp_piece hev, H.cta]; rfl
  have use : ∀ b < 4, ∃ a, Epi.Use W c (O + b) ev t j g.ld 1 (x % 4) a := fun b hb => by
    refine use_here F.told u2 hpc H.lt hof (.inl hrd) ?_ (.inr (by omega))
    unfold Exec.In; rw [hfp]; exact mem_piece.2 ⟨rfl, by omega, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, W.H.rv ev = .num n := read_number F hrd fun l' hl' => by
    unfold Exec.In at hl'; rw [hfp] at hl'
    unfold piece at hl'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hl'
    obtain ⟨a, U⟩ := use b (List.mem_range.1 hb)
    exact ⟨_, _, _, _, _, _, _, _, rfl, U, rfl⟩
  have key : ∀ b < 4, ∃ u i', Here W c (8 + ((w - 8) ^^^ 1)) (l % 4) T u i' ∧ W.pc u i' = g.st ∧ bits n (8 * b) 8 = bits (W.ρ u i' (ans (g.peak e).top16 0) % 2 ^ 32) (8 * b) 8 := fun b hb => by
    obtain ⟨a, U⟩ := use b hb
    obtain ⟨xw, hrf⟩ := W.ha.wf.rf_total ev _ hrd U.on
    obtain ⟨u, i', p', kd', r', V, v1, v2⟩ := source F U rfl hrf
    have hk : Epi.two kd' = false := (V.one_kind U v2).1.trans rfl
    have hk7 : kd' < 7 := by have : ∀ kd < 8, puts kd = true → kd < 7 := by decide
                             exact this _ V.kind.1 v1
    obtain ⟨n', w1⟩ := (V.tells hk7).1 v1
    obtain ⟨-, w2, -⟩ := geo (kd := 0) (r := x % 4) (w := 8 + ((w - 8) ^^^ 1)) (l := l % 4) (n := e) (o := O + b) (by decide) hx4 (by omega) (by omega) (by show Nat.blt (l % 4) 4 = true; rw [blt_dec]; simp; omega) he (by rw [← hO]; omega) (by rw [← hO]; show O + b < O + 4; omega)
    have w2 := w2 rfl
    rw [hk, show false = Epi.two 0 from rfl, w2] at w1
    simp only [Prod.mk.injEq] at w1
    obtain ⟨rfl, rfl, w3, w4, rfl⟩ := w1
    have hsd := List.all_eq_true.1 sides_ok g hg
    rw [Bool.and_eq_true] at hsd
    obtain rfl : p' = g.st := line_same V.mem u1 rfl (by
      have h3 := hsd.2
      rw [U.seg] at h3
      split at h3
      · rename_i a' b' h4 h5
        cases h5
        rw [V.seg, h4, of_decide_eq_true h3]
      · cases h3)
    refine ⟨u, i', ⟨V.cta, w3.symm, w4.symm, V.lt, V.past, v2.trans H.task⟩, V.pc, ?_⟩
    obtain ⟨m, y, ys, m1, m2, m3, m4, m5, m6⟩ := put_value V rfl
    rw [← w3, ← w4] at m2 m3 m4
    have hm : m = e := by
      have e1 : plc 0 (x % 4) (8 + ((w - 8) ^^^ 1)) (l % 4) m + 4 * e = O + 4 * m := by rw [hO]; simp only [Epi.plc]; omega
      change _ < _ + 4 at m3; omega
    subst hm
    rw [← hO] at m4
    have := byte_read hrf (q := b) (q' := b) (y := y) (by rw [hfp]; exact nth_piece hb) (by rw [fp_piece m4, V.cta]; exact nth_piece (w := 4) hb) (by simp [Exec.wv, Exec.acc?, m4, Op.mapR]) (space_sm c _) hn
    rw [this, m6]
    -- the number stored
    have h3 := hsd.1
    split at h3
    · rename_i a' s0 s1 hln
      split at h3
      · rename_i ta tb hta htb
        rw [Bool.and_eq_true] at h3
        rw [hln] at m5 ⊢
        have N0 := W.nx (List.getElem?_eq_getElem V.lt)
        have r0 := rd_ok N0.win N0.lt32 N0.on.2 (a := s0) (by rw [show (W.st u i').pc = g.st from V.pc]; exact hta)
        have r1 := rd_ok N0.win N0.lt32 N0.on.2 (a := s1) (by rw [show (W.st u i').pc = g.st from V.pc]; exact htb)
        rw [← strip_eval, sameT_eq h3.1] at r0
        rw [← strip_eval, sameT_eq h3.2] at r1
        simp only [putOf, List.mapM_cons, List.mapM_nil, r0, r1, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at m5
        subst m5
        rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> rfl
      · cases h3
    · cases h3
  obtain ⟨u, i', H0, hp0, -⟩ := key 0 (by decide)
  refine ⟨u, i', H0, hp0, ?_⟩
  rw [hreg, ← hrv, hn]
  refine (word_of_bytes fun b hb => ?_).trans (Nat.mod_mod _ _)
  obtain ⟨u2, i2, H2, hp2, h3⟩ := key b hb
  obtain ⟨rfl, rfl⟩ := Here.one_rec hg (.inr (.inl rfl)) H0 H2 hp0 hp2
  exact h3

theorem tells (F : Finished W) : Tells W := fun g t j c w l T e hg H hp hpc he => by
  obtain ⟨x, hx⟩ := List.mem_iff_getElem?.1 hg
  exact neighbour F (x := x) (mem_zipIdx_of_getElem? hx) H hp hpc he
end Lachesis.MegaMoeEightGpus.Num
