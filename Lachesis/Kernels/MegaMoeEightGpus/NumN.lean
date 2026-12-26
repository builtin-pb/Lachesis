import Kernels.MegaMoeEightGpus.NumM
import Kernels.MegaMoeEightGpus.NumB

/-! # What stands in the pool of numbers between: the bytes that the lanes made -/

namespace Lachesis.MegaMoeEightGpus.Num
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World Epi

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t : Thread k} {i : Nat}

/-- What a unit of a read and a copy of it does; both have one start. -/
theorem copy_both {e i0 : W.E} {b : Access Loc W.E .unit} {j : Nat} {y : Ev Loc} {rc : Rec} {ls ld : List Loc} {v : Val} (he : W.H.ev e = .unit i0 b) (h0 : W.H.ev i0 = .own t (t, i) j y) (hr : (W.runs t)[i]? = some rc) (hu : rc.unit = [[⟨ls, .read .weak (.feed .src) v⟩, ⟨ld, .copy 0⟩]]) :
    b = ⟨ls, .read .weak (.feed .src) v⟩ ∨ ∃ q, b = ⟨ld, .copy q⟩ ∧ W.H.ev q = .unit i0 ⟨ls, .read .weak (.feed .src) v⟩ := by
  obtain ⟨name, hinj, h2⟩ := W.named
  obtain ⟨t', n, u, j', rc', b0, h3, h4, h5, h6, h7⟩ := Prog.unit_name h2 he
  have h8 := h2 i0
  rw [h6, h0] at h8
  simp only [Prog.evAt, Option.map_eq_some_iff] at h8
  obtain ⟨x, -, h10⟩ := h8
  simp only [Event.mapE] at h10
  injection h10 with g1 g2 g3 g4
  cases g1; cases g2
  obtain rfl := Option.some.inj (hr.symm.trans h4)
  rw [hu] at h5
  obtain ⟨un, h8, h9⟩ := Option.bind_eq_some_iff.1 h5
  obtain ⟨hu0, hun⟩ := List.getElem?_eq_some_iff.1 h8
  have hu0 : u = 0 := by simpa using hu0
  subst hu0
  obtain rfl : _ = un := hun
  injection h7 with g5 g6
  have back : ∀ {q : W.E}, name q = .unit t i 0 0 → W.H.ev q = .unit i0 ⟨ls, .read .weak (.feed .src) v⟩ := fun {q} hq => by
    have h15 := h2 q
    rw [hq] at h15
    simp only [Prog.evAt, hr, hu, List.getElem?_cons_zero, Option.bind_some, Option.map_some, Option.some.injEq] at h15
    cases hev : W.H.ev q with
    | init l v => rw [hev] at h15; cases h15
    | own t r k x => rw [hev] at h15; cases h15
    | unit i1 b1 =>
      rw [hev] at h15
      simp only [Event.mapE] at h15
      injection h15 with h16 h17
      obtain rfl : i1 = i0 := hinj (h16.symm.trans h6.symm)
      injection h17 with h18 h19
      rcases b1 with ⟨f, op⟩
      cases op <;> simp [Op.mapR] at h18 h19 ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h19; exact ⟨h18.symm, rfl, rfl, rfl⟩
  match j', h9 with
  | 0, h9 =>
    left
    obtain rfl := Option.some.inj h9
    rcases b with ⟨f, op⟩
    have h18 : f = _ := g5
    have h19 := g6
    cases op <;> simp [Op.mapR] at h18 h19 ⊢
    obtain ⟨rfl, rfl, rfl⟩ := h19; exact ⟨h18, rfl, rfl, rfl⟩
  | 1, h9 =>
    right
    obtain rfl := Option.some.inj h9
    rcases b with ⟨f, op⟩
    have h18 : f = _ := g5
    have h19 := g6
    cases op <;> simp [Op.mapR] at h18 h19 ⊢
    exact ⟨h18, back h19⟩

/-- The round of a copy's line; and the pieces that it brings. -/
def roundAt (p : Nat) : Nat := bif Nat.beq p 4041 then 0 else bif Nat.beq p 4601 then 1 else 2
theorem turn_ok : (rowCp.all fun p => Epi.useL.any (fun x => decide (x = (p, 7, roundAt p % 2))) && Nat.beq (firstRow p) (32 * roundAt p) && (List.range 4).all fun q => match pieces[4 * roundAt p + q]? with
    | some g => (match tab segT g.stm, tab segT p with | some a, some b => decide (a = b - 1) | _, _ => false) | none => false) = true := by decide +kernel
theorem who_row : ((List.range 2).all fun h => (List.range 2).all fun r => (List.range 32).all fun j => (List.range 64).all fun z => decide (who false (30720 + 4096 * h + 2048 * r + nook j z) = (5, 4 * r + j / 8, 8 + 4 * h + z / 16, 4 * (z % 8) + j % 8 / 2, 2 * (z / 8 % 2) + j % 2)) && Nat.ble (nook j z) 2047) = true := by decide +kernel

/-- **A byte that a copy brings to the pool of numbers between** is one that a lane made in this task: the lane's place and its register say which. -/
theorem copied_byte (F : Finished W) {w : W.E} {n o : Nat} (hw : W.H.Writes w) (hof : W.Of w t i) (hl : W.pc t i ∈ rowCp) (hn : (W.H.fp w)[n]? = some (buf k o)) :
    ∃ v, W.H.wv w = .num v ∧ ∃ j < 32, ∃ z < 64, buf k o = buf k (midB (W.ρ t i 27604) (W.ρ t i 27612) (W.ρ t i 27676) (rk t) (96 * ((wp t - 8) / 4) + firstRow (W.pc t i) + j) z) ∧ ∃ g, (g, 4 * roundAt (W.pc t i) + j / 8) ∈ pieces.zipIdx ∧
      ∃ u i', Here W t.1.val (8 + 4 * ((wp t - 8) / 4) + z / 16) (4 * (z % 8) + j % 8 / 2) (tk W t i) u i' ∧ W.pc u i' = g.stm ∧ bits v (8 * n) 8 = bits (W.ρ u i' (ans (g.cvt (z / 8 % 2)) 0)) (8 * (j % 2)) 8 := by
  obtain ⟨i0, j0, y0, h1, h2⟩ := hof
  have hi := ev_lt h1
  have hp := past_of h1
  have hr := List.getElem?_eq_getElem hi
  obtain ⟨p, hpc⟩ : ∃ p, p = W.pc t i := ⟨_, rfl⟩
  rw [← hpc] at hl ⊢
  have ht := List.all_eq_true.1 turn_ok p hl
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, Nat.beq_eq] at ht
  obtain ⟨⟨⟨_, hu, rfl⟩, hrow⟩, hpieces⟩ := ht
  -- the event is a unit's
  obtain ⟨b, hb⟩ : ∃ b, W.H.ev w = .unit i0 b := by
    rcases h2 with h2 | h2
    · exfalso
      by_cases hf : y0 = .fail
      · simp [Exec.Writes, Exec.acc?, h2, h1, hf] at hw
      · obtain ⟨_, _, _, hrc, -⟩ := cp_rec hr hp (valid_of_ev h1 hf hr) hu hpc.symm
        obtain ⟨i', n', rc', c1, c2, c3⟩ := own_pos h1
        cases c1
        obtain rfl := Option.some.inj (hr.symm.trans c2)
        rw [hrc] at c3
        cases j0 with
        | succ j0 => simp at c3
        | zero =>
          cases n' with
          | succ n' => simp at c3
          | zero => simp at c3; subst c3; simp [Exec.Writes, Exec.acc?, h2, h1] at hw
    · unfold Exec.issueOf at h2; split at h2
      · rename_i b hb; cases h2; exact ⟨b, hb⟩
      · cases h2
  have hv : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := valid_ev F.told h1
  obtain ⟨ls, ld, v, hrc, hpairs, -⟩ := cp_pairs F.told hr hp hv hu hpc.symm
  rcases copy_both hb h1 hr (by rw [hrc]) with rfl | ⟨q, rfl, hq⟩
  · simp [Exec.Writes, Exec.acc?, hb, Op.writes] at hw
  rw [World.fp_unit hb, List.getElem?_map, Option.map_eq_some_iff] at hn
  obtain ⟨l, hn, hlb⟩ := hn
  obtain ⟨j, hj, z, hz, hal, hls⟩ := hpairs n l hn
  have hrd : W.H.Reads q := by simp [Exec.Reads, Exec.acc?, hq, Op.reads]
  have hrv : W.H.rv q = v := by simp [Exec.rv, Exec.acc?, hq, Op.rv?]
  have hwv : W.H.wv w = v := by simp only [Exec.wv, hb, Exec.acc?]; exact hrv
  have hofq : W.Of q t i := ⟨i0, j0, y0, h1, .inr (by simp [Exec.issueOf, hq])⟩
  have wh : (wp t - 8) / 4 < 2 := by have := W.wp_lt t; omega
  have hr2 : roundAt p % 2 < 2 := Nat.mod_lt _ (by decide)
  have key := List.all_eq_true.1 (List.all_eq_true.1 who_row _ (List.mem_range.2 wh)) _ (List.mem_range.2 hr2)
  have mine : ∀ o, sm k t.1 o ∈ ls → ∃ a, Epi.Use W t.1 o q t i p 7 (roundAt p % 2) a := fun o ho => by
    obtain ⟨_, _, _, hrc', hin, -⟩ := cp_rec hr hp hv hu hpc.symm
    rw [hrc] at hrc'
    simp only [StepOut.mk.injEq, List.cons.injEq, Access.mk.injEq, true_and, and_true] at hrc'
    obtain ⟨⟨rfl, -⟩, -⟩ := hrc'
    obtain ⟨o', e1, e2, e3⟩ := hin _ ho
    obtain ⟨-, rfl⟩ := sm_inj e1
    refine use_here F.told hu hpc.symm hi hofq (.inl hrd) ?_ (.inl (by omega))
    exact (in_unit hq).2 ho
  obtain ⟨m, hm⟩ : ∃ m, W.H.rv q = .num m := read_number F hrd fun l' hl' => by
    have hl' : l' ∈ ls.map k.byte := by rw [← World.fp_unit hq]; exact hl'
    obtain ⟨l0, hl0, hl1⟩ := List.mem_map.1 hl'
    obtain ⟨_, _, _, hrc', hin, -⟩ := cp_rec hr hp hv hu hpc.symm
    rw [hrc] at hrc'
    simp only [StepOut.mk.injEq, List.cons.injEq, Access.mk.injEq, true_and, and_true] at hrc'
    obtain ⟨⟨rfl, -⟩, -⟩ := hrc'
    obtain ⟨o', rfl, -⟩ := hin _ hl0
    obtain ⟨a, U⟩ := mine o' hl0
    obtain rfl : l' = sm k t.1 o' := by
      rw [← hl1]; have := map_lone (k := k) (fp := [sm k t.1 o']) fun l hl => by rw [List.mem_singleton.1 hl]; infer_instance
      simpa using this
    exact ⟨_, _, _, _, _, _, _, _, rfl, U, rfl⟩
  refine ⟨m, hwv.trans (hrv.symm.trans hm), j, hj, z, hz, by rw [← hlb]; exact hal, ?_⟩
  -- the lane that stored it
  obtain ⟨a, U⟩ := mine _ (List.mem_of_getElem? hls)
  obtain ⟨xw, hrf⟩ := W.ha.wf.rf_total q _ hrd U.on
  obtain ⟨u, i', p', kd', r', V, v1, v2⟩ := source F U rfl hrf
  have hk : Epi.two kd' = false := (V.one_kind U v2).1.trans rfl
  have hk7 : kd' < 7 := (by decide : ∀ kd < 8, puts kd = true → kd < 7) _ V.kind.1 v1
  obtain ⟨n', w1⟩ := (V.tells hk7).1 v1
  have w2 := List.all_eq_true.1 (List.all_eq_true.1 key _ (List.mem_range.2 hj)) _ (List.mem_range.2 hz)
  rw [Bool.and_eq_true, decide_eq_true_eq] at w2
  rw [hk, w2.1] at w1
  simp only [Prod.mk.injEq] at w1
  obtain ⟨rfl, rfl, w3, w4, w5⟩ := w1
  have hpq := List.all_eq_true.1 hpieces (j / 8) (List.mem_range.2 (by omega))
  split at hpq
  swap
  · cases hpq
  rename_i g hg
  have hgx : (g, 4 * roundAt p + j / 8) ∈ pieces.zipIdx := mem_zipIdx_of_getElem? hg
  have u5 := (uses hgx).2.2.1
  rw [show (4 * roundAt p + j / 8) % 8 = 4 * (roundAt p % 2) + j / 8 by omega] at u5
  obtain rfl : p' = g.stm := line_same V.mem u5 rfl (by
    rw [U.seg] at hpq
    split at hpq
    · rename_i a' b' h4 h5
      cases h5
      rw [V.seg, h4, of_decide_eq_true hpq]
    · cases hpq)
  refine ⟨g, hgx, u, i', ⟨V.cta, w3.symm, w4.symm, V.lt, V.past, v2⟩, V.pc, ?_⟩
  obtain ⟨m', y, ys, m1, m2, m3, m4, m5, m6⟩ := put_value V rfl
  have hm' : m' = 2 * (z / 8 % 2) + j % 2 := by
    obtain ⟨-, w6, -⟩ := geo (kd := 5) (r := 4 * (roundAt p % 2) + j / 8) (w := wp u) (l := ln u) (n := m') (by decide) V.kind.2 V.warp (ln_lt u) rfl m1 m2 m3
    have w6 := w6 rfl
    rw [show Epi.two 5 = false from rfl, w2.1] at w6
    simp only [Prod.mk.injEq] at w6; exact w6.2.2.2.2.symm
  have m4' : W.H.fp xw = piece k t.1 (Epi.plc 5 (4 * (roundAt p % 2) + j / 8) (wp u) (ln u) m') 1 := by rw [fp_piece m4, show u.1.val = t.1.val from V.cta]; rfl
  have hoo : 30720 + 4096 * ((wp t - 8) / 4) + 2048 * (roundAt p % 2) + nook j z = Epi.plc 5 (4 * (roundAt p % 2) + j / 8) (wp u) (ln u) m' := by change _ < _ + 1 at m3; omega
  have h9 := byte_read hrf (q := n) (q' := 0) (y := y) (by rw [World.fp_unit hq, List.getElem?_map, hls]; have := map_lone (k := k) (fp := [sm k t.1 (30720 + 4096 * ((wp t - 8) / 4) + 2048 * (roundAt p % 2) + nook j z)]) (fun l hl => by rw [List.mem_singleton.1 hl]; infer_instance); simpa using this) (by rw [m4', hoo]; exact nth_piece (w := 1) (j := 0) (by decide)) (by simp [Exec.wv, Exec.acc?, m4, Op.mapR]) (space_sm _ _) hm
  rw [h9, m6, stm_word (List.fst_mem_of_mem_zipIdx hgx) V.lt V.pc m5 (by omega), hm']
  rw [show (2 * (z / 8 % 2) + j % 2) / 2 = z / 8 % 2 by omega, show (2 * (z / 8 % 2) + j % 2) % 2 = j % 2 by omega]
  unfold bits; norm_num
end Lachesis.MegaMoeEightGpus.Num
