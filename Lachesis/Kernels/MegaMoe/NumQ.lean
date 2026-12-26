import Kernels.MegaMoe.NumP
import Kernels.MegaMoe.NumW

/-! # The largest of 32 numbers: the neighbour warp's part through shared memory; then the scale and the bytes -/

namespace Lachesis.MegaMoe.Num
open Lachesis.MegaMoe Front Flow Warp Exec World Epi

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t u u' : Thread k} {i i' j : Nat} {c w l T : Nat}

theorem word_of_bytes {n m : Nat} (h : ∀ b < 4, bits n (8 * b) 8 = bits m (8 * b) 8) : n % 2 ^ 32 = m % 2 ^ 32 := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  unfold bits at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3 ⊢
  omega

theorem Here.one_rec {g : Piece} (hg : g ∈ pieces) {p : Nat} (hp : inside g p = true ∨ p = g.st ∨ p = g.s0 ∨ p = g.s1) (H : Here W c w l T u i) (H' : Here W c w l T u' i') (h1 : W.pc u i = p) (h2 : W.pc u' i' = p) : u = u' ∧ i = i' := by
  obtain rfl : u = u' := (show Mate u u' from ⟨Fin.ext (H.cta.trans H'.cta.symm), H.warp.trans H'.warp.symm⟩).eq (H.lane.trans H'.lane.symm)
  refine ⟨rfl, ?_⟩
  obtain ⟨a, b, c⟩ : (tab segT p).isSome ∧ within [(3590, 3612), (4223, 4246), (4862, 4885)] p = false ∧ within tailL p = false := by
    rcases hp with hp | hp
    · exact inside_seg hg hp
    · have h : ∀ g ∈ pieces, ∀ p ∈ [g.st, g.s0, g.s1], (tab segT p).isSome ∧ within [(3590, 3612), (4223, 4246), (4862, 4885)] p = false ∧ within tailL p = false := by decide +kernel
      exact h g hg p (by simpa using hp)
  exact once H.lt H'.lt h1 h2 a b c (H.task.trans H'.task.symm)

theorem uses {g : Piece} {x : Nat} (h : (g, x) ∈ pieces.zipIdx) : (g.st, 0, x % 5) ∈ useL ∧ (g.ld, 1, x % 5) ∈ useL ∧ (g.stm, 5, x % 10) ∈ useL ∧ (g.s0, 2, 2 * (x % 5)) ∈ useL ∧ (g.s1, 2, 2 * (x % 5) + 1) ∈ useL := by
  have := List.all_eq_true.1 places_ok _ h
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨⟨⟨⟨_, a, rfl⟩, _, b, rfl⟩, _, c, rfl⟩, _, d, rfl⟩, _, e, rfl⟩ := this
  exact ⟨a, b, c, d, e⟩

/-- What a piece stores of its largest numbers; and that the load comes one barrier later. -/
theorem sides_ok : (pieces.all fun g => (match line g.st with | (none, .st .weak (.sp .shared) 4 _ [x, y]) => (match rd (bankAt g.st) x, rd (bankAt g.st) y with | some a, some b => sameT (strip a) (a0 g.m0.top16) && sameT (strip b) (a0 g.m1.top16) | _, _ => false) | _ => false) &&
    (match tab segT g.st, tab segT g.ld with | some a, some b => decide (a = b - 1) | _, _ => false)) = true := by decide +kernel

theorem line_same {p p' kd r : Nat} (h : (p, kd, r) ∈ useL) (h' : (p', kd, r) ∈ useL) (hw : puts kd = true) (hs : tab segT p = tab segT p') : p = p' := by
  have := List.all_eq_true.1 (List.all_eq_true.1 lines_one _ h) _ h'
  simp only [hw, Nat.beq_refl, hs, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at this
  exact Nat.eq_of_beq_eq_true this

/-- **A lane gets the largest numbers of its neighbour warp**, as that warp's lane of its row has stored them in this task. -/
theorem neighbour (TN : Totals W N) (late : OldFirst W) {g : Piece} {x : Nat} (hgx : (g, x) ∈ pieces.zipIdx) (H : Here W c w l T t j) (hp : W.Past t (j + 1)) (hpc : W.pc t j = g.ld) {e : Nat} (he : e < 2) :
    ∃ u i', Here W c (8 + ((w - 8) ^^^ 1)) (l % 4) T u i' ∧ W.pc u i' = g.st ∧ W.ρ t (j + 1) (ans g.ld e) = W.ρ u i' (ans (g.peak e).top16 0) % 2 ^ 32 := by
  have hg : g ∈ pieces := List.fst_mem_of_mem_zipIdx hgx
  obtain ⟨u1, u2, -, -, -⟩ := uses hgx
  have hw : 8 ≤ w ∧ w < 16 := by rw [← H.warp]; exact (comes_at H.lt H.past u2 hpc).1
  have hl : l < 32 := by rw [← H.lane]; exact ln_lt t
  have hx5 : x % 5 < 5 := Nat.mod_lt _ (by decide)
  have hxor : (w - 8) ^^^ 1 < 8 := Nat.xor_lt_two_pow (n := 3) (by omega) (by decide)
  obtain ⟨x0, -, h1, -, h2⟩ := load_value TN u2 (.inl rfl) H.lt hp hpc
  obtain rfl := h1 (by decide)
  obtain ⟨ev, v, z, hev, hreg⟩ := h2 e he
  have hof : W.Of ev t j := ⟨ev, 0, _, hev, .inl rfl⟩
  have hrd : W.H.Reads ev := by simp [Exec.Reads, Exec.acc?, hev, Op.mapR, Op.reads]
  have hrv : W.H.rv ev = v := by simp [Exec.rv, Exec.acc?, hev, Op.mapR, Op.rv?]
  obtain ⟨O, hO⟩ : ∃ O, O = plc 0 (x % 5) (8 + ((w - 8) ^^^ 1)) (l % 4) 0 e := ⟨_, rfl⟩
  have hplc : plc 1 (x % 5) (wp t) (ln t) 0 e = O := by rw [hO, H.warp, H.lane]; rfl
  rw [hplc] at hev
  have hran : 204288 ≤ O ∧ O + 4 ≤ 205568 := by rw [hO]; simp only [Epi.plc]; omega
  have hfp : W.H.fp ev = piece c O 4 := by simp only [Exec.fp, hev, Ev.fp, ← H.cta]; rfl
  have use : ∀ b < 4, ∃ a, Epi.Use W c (O + b) ev t j g.ld 1 (x % 5) a := fun b hb => by
    refine use_here TN u2 hpc H.lt hof (.inl hrd) ?_ (.inr (by omega))
    unfold Exec.In; rw [hfp]; exact mem_piece.2 ⟨rfl, by omega, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, W.H.rv ev = .num n := read_number TN late hrd fun l' hl' => by
    unfold Exec.In at hl'; rw [hfp] at hl'
    unfold piece at hl'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hl'
    obtain ⟨a, U⟩ := use b (List.mem_range.1 hb)
    exact ⟨_, _, _, _, _, _, _, _, rfl, U, rfl⟩
  have key : ∀ b < 4, ∃ u i', Here W c (8 + ((w - 8) ^^^ 1)) (l % 4) T u i' ∧ W.pc u i' = g.st ∧ bits n (8 * b) 8 = bits (W.ρ u i' (ans (g.peak e).top16 0) % 2 ^ 32) (8 * b) 8 := fun b hb => by
    obtain ⟨a, U⟩ := use b hb
    obtain ⟨xw, hrf⟩ := W.ha.wf.rf_total ev _ hrd U.on
    obtain ⟨u, i', p', kd', r', V, v1, v2⟩ := source TN late U rfl hrf
    have hk : two kd' = false := (V.one_kind U v2).1.trans rfl
    have hk7 : kd' < 7 := by have : ∀ kd < 8, puts kd = true → kd < 7 := by decide
                             exact this _ V.kind.1 v1
    obtain ⟨n', w1⟩ := (V.tells hk7).1 v1
    obtain ⟨-, w2, -⟩ := geo (kd := 0) (r := x % 5) (w := 8 + ((w - 8) ^^^ 1)) (l := l % 4) (x := 0) (n := e) (o := O + b) (by decide) hx5 (by omega) (by omega) (by show Nat.blt (l % 4) 4 = true; rw [blt_dec]; simp; omega) (by decide) (fun _ => rfl) he (by rw [← hO]; omega) (by rw [← hO]; show O + b < O + 4; omega)
    have w2 := w2 rfl
    rw [hk, show false = two 0 from rfl, w2] at w1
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
      have e1 : plc 0 (x % 5) (8 + ((w - 8) ^^^ 1)) (l % 4) 0 m + 4 * e = O + 4 * m := by rw [hO]; simp only [Epi.plc]; omega
      change _ < _ + 4 at m3; omega
    subst hm
    rw [← hO] at m4
    have := byte_read hrf (q := b) (q' := b) (y := y) (by rw [hfp]; exact piece_at hb) (by simp only [Exec.fp, m4, Ev.fp, V.cta]; exact piece_at (w := 4) hb) (by simp [Exec.wv, Exec.acc?, m4, Op.mapR]) (space_sm c _) hn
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

/-- Back to an earlier line of the piece's stretch. -/
theorem Here.back {g : Piece} (hg : g ∈ pieces) (H : Here W c w l T u i) {p : Nat} (hp : inside g p = true) (h1 : p < W.pc u i) (h2 : W.pc u i < g.hi) : ∃ j, j < i ∧ Here W c w l T u j ∧ W.pc u j = p ∧ ∀ n < 8, W.ρ u i (ans p n) = W.ρ u (j + 1) (ans p n) := by
  obtain ⟨a, b, c'⟩ := inside_iff hp
  obtain ⟨j, g1, g2, g3⟩ := climb (ramps g hg) a c' H.lt.le h1.le h2
  have hj : j < i := by rcases Nat.eq_or_lt_of_le g1 with rfl | h <;> [omega; exact h]
  have hjl : j < (W.runs u).length := hj.trans H.lt
  have hgh : g.hi ≤ 4852 := (by decide : ∀ g ∈ pieces, g.hi ≤ 4852) g hg
  have hT : tk W u i = tk W u j := cntL_flat hj.le fun m m1 m2 m3 => by
    have := (region hj g2 g3 (by omega) m m1 m2).2
    have := (by decide : ∀ q ∈ barLs 2, 4852 < q) _ m3; change 4852 < W.pc u m at this; omega
  exact ⟨j, hj, ⟨H.cta, H.warp, H.lane, hjl, H.past.mono hj.le, hT.symm.trans H.task⟩, g2, fun n hn => (W.way u).hold_ans hn (by rw [← g2]; exact (W.way u).pc_lt hjl) hj H.lt.le fun m c1 c2 => by have := (g3 m c1 c2.le).1; change W.pc u m ≠ p; omega⟩

/-- The lines of a piece's second half. -/
def Piece.top (g : Piece) (e : Nat) : Nat := if e = 0 then g.p0 else g.p1
structure LastAt (g : Piece) : Prop where
  alu : ∀ x ∈ g.last, inside g x.1 = true ∧ isAlu g.hi x.1 x.2.1 x.2.2 = true ∧ x.1 < g.stm
  ld : inside g g.ld = true ∧ inside g g.stm = true
  ord : g.st < g.ld ∧ g.ld < g.p0 ∧ g.p0 < g.mul0 ∧ g.p1 < g.mul0 ∧ g.p0 < g.mul1 ∧ g.p1 < g.mul1 ∧ g.ld < g.p1 ∧ g.mul0 < g.cvt0 ∧ g.mul1 < g.cvt1 ∧ g.stm < g.s0 ∧ g.s0 < g.s1 ∧ g.s1 < g.hi ∧ g.m0.top16 < g.st ∧ g.m1.top16 < g.st ∧ g.h0.byWeight < g.st ∧ g.h1.byWeight < g.st
theorem last_at {g : Piece} (hg : g ∈ pieces) : LastAt g := by
  have h := List.all_eq_true.1 lasts_ok g hg
  have h2 : (pieces.all fun g => inside g g.ld && inside g g.stm && decide (g.st < g.ld ∧ g.ld < g.p0 ∧ g.p0 < g.mul0 ∧ g.p1 < g.mul0 ∧ g.p0 < g.mul1 ∧ g.p1 < g.mul1 ∧ g.ld < g.p1 ∧ g.mul0 < g.cvt0 ∧ g.mul1 < g.cvt1 ∧ g.stm < g.s0 ∧ g.s0 < g.s1 ∧ g.s1 < g.hi ∧ g.m0.top16 < g.st ∧ g.m1.top16 < g.st ∧ g.h0.byWeight < g.st ∧ g.h1.byWeight < g.st)) = true := by decide +kernel
  have h2 := List.all_eq_true.1 h2 g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  refine ⟨fun x hx => ?_, h2.1, h2.2⟩
  unfold Piece.ok at h
  simp only [Bool.and_eq_true] at h
  have := List.all_eq_true.1 h.1.1.1.1.1.1.1 x hx
  simp only [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

/-- **The largest of the 32 numbers**, the same for every lane of the two warps and of the row. -/
theorem biggest (TN : Totals W N) (late : OldFirst W) {g : Piece} {x : Nat} (hgx : (g, x) ∈ pieces.zipIdx) {b v e : Nat} (hw : w = 8 ∨ w = 10 ∨ w = 12 ∨ w = 14) (hb : b < 2) (he : e < 2) (H : Here W c (w + b) l T t i) (hv : l % 4 = v) (h1 : g.top e < W.pc t i) (h2 : W.pc t i < g.hi) :
    Tops (num W g c w v T e) (· < 32) (W.ρ t i (ans (g.top e) 0)) := by
  have hg : g ∈ pieces := List.fst_mem_of_mem_zipIdx hgx
  have L := last_at hg
  obtain ⟨o1, o2, -, -, -, -, o3, -, -, -, -, -, o4, o5, -⟩ := L.ord
  have hpk : (g.peak e).top16 < g.st := by unfold Piece.peak; split <;> assumption
  have htop : g.ld < g.top e := by unfold Piece.top; split <;> assumption
  have G : Larger (W.ρ t i (ans (g.peak e).top16 0)) (W.ρ t i (ans g.ld e)) (W.ρ t i (ans (g.top e) 0)) := by
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
    · have := L.alu _ (.head _)
      exact said_at hg ⟨this.1, this.2.1⟩ H h1 h2
    · have := L.alu _ (.tail _ (.head _))
      exact said_at hg ⟨this.1, this.2.1⟩ H h1 h2
  have mine := peak_warp (W := W) hg hb he H hv (by omega) h2
  obtain ⟨j, j1, Hj, j2, j3⟩ := H.back hg L.ld.1 (by omega) h2
  obtain ⟨u, i', Hu, u1, u2⟩ := neighbour TN late hgx Hj (H.past.mono j1) j2 he
  have hxor : 8 + ((w + b - 8) ^^^ 1) = w + (1 - b) := by
    rcases hw with rfl | rfl | rfl | rfl <;> rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> decide
  rw [hxor] at Hu
  have his := peak_warp (W := W) (e := e) hg (by omega : 1 - b < 2) he Hu (by rw [Nat.mod_mod, hv]) (by omega) (by omega)
  rw [j3 e (by omega), u2, Nat.mod_eq_of_lt (his.le.trans_lt (by decide))] at G
  exact (mine.both his G).same fun x => by omega
end Lachesis.MegaMoe.Num
#print axioms Lachesis.MegaMoe.Num.neighbour
#print axioms Lachesis.MegaMoe.Num.biggest
