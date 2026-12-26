import Kernels.MegaMoeEightGpus.EpiQ
import Kernels.MegaMoeEightGpus.EpiO6
import Kernels.MegaMoeEightGpus.Rooms

/-! # The first epilogue's copies store numbers, in the rank's own buffer

What such a copy reads of its block's shared memory are numbers, as that is safe. -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- What a unit of a read and a copy of it does. -/
theorem copy_two {e i0 : W.E} {b : Access Loc W.E .unit} {t : Thread k} {i j : Nat} {y : Ev Loc} {rc : Rec} {ls ld : List Loc} {v : Val} (he : W.H.ev e = .unit i0 b) (h0 : W.H.ev i0 = .own t (t, i) j y) (hr : (W.runs t)[i]? = some rc) (hu : rc.unit = [[⟨ls, .read .weak (.feed .src) v⟩, ⟨ld, .copy 0⟩]]) :
    b = ⟨ls, .read .weak (.feed .src) v⟩ ∨ ∃ q i1, b = ⟨ld, .copy q⟩ ∧ W.H.ev q = .unit i1 ⟨ls, .read .weak (.feed .src) v⟩ := by
  obtain ⟨name, -, h2⟩ := W.named
  obtain ⟨t', n, u, j', rc', b0, h3, h4, h5, h6, h7⟩ := Prog.unit_name h2 he
  obtain ⟨a, c, h8, h9, -⟩ := Prog.own_name h2 h0
  rw [h9] at h6; cases h6; cases h8
  obtain rfl := Option.some.inj (hr.symm.trans h4)
  rw [hu] at h5
  obtain ⟨un, h8, h10⟩ := Option.bind_eq_some_iff.1 h5
  obtain ⟨hu0, hun⟩ := List.getElem?_eq_some_iff.1 h8
  have hu0 : u = 0 := by simpa using hu0
  subst hu0
  obtain rfl : _ = un := hun
  injection h7 with g5 g6
  have back : ∀ {q : W.E}, name q = .unit (k.th t) i 0 0 → ∃ i1, W.H.ev q = .unit i1 ⟨ls, .read .weak (.feed .src) v⟩ := fun {q} hq => by
    have h15 := h2 q
    rw [hq] at h15
    have hr' : W.X.all (k.th t) = W.runs t := rfl
    simp only [Prog.evAt, hr', hr, hu, List.getElem?_cons_zero, Option.bind_some, Option.map_some, Option.some.injEq] at h15
    cases hev : W.H.ev q with
    | init l v => rw [hev] at h15; cases h15
    | own t r k x => rw [hev] at h15; cases h15
    | unit i1 b1 =>
      rw [hev] at h15
      simp only [Event.mapE] at h15
      injection h15 with h16 h17
      injection h17 with h18 h19
      refine ⟨i1, ?_⟩
      rcases b1 with ⟨f, op⟩
      cases op <;> simp [Op.mapR] at h18 h19 ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h19; exact ⟨h18.symm, rfl, rfl, rfl⟩
  match j', h10 with
  | 0, h10 =>
    left
    obtain rfl := Option.some.inj h10
    rcases b with ⟨f, op⟩
    have h18 : f = _ := g5
    have h19 := g6
    cases op <;> simp [Op.mapR] at h18 h19 ⊢
    obtain ⟨rfl, rfl, rfl⟩ := h19; exact ⟨h18, rfl, rfl, rfl⟩
  | 1, h10 =>
    right
    obtain rfl := Option.some.inj h10
    rcases b with ⟨f, op⟩
    have h18 : f = _ := g5
    have h19 := g6
    cases op <;> simp [Op.mapR] at h18 h19 ⊢
    obtain ⟨i1, h20⟩ := back h19
    exact ⟨h18, i1, h20⟩

theorem cp_use : ∀ p ∈ rowCp, ∃ r < 2, (p, 7, r) ∈ useL := by decide +kernel

/-- Each byte that a map of the numbers between names is the rank's buffer's. -/
theorem mid_home (W : World k C) (sh : Bool) {cs : List Int} {a : Nat} {ps : List (Option Nat × Nat)} (h : (midMap k C sh).bytes cs a = some ps) {t : Thread k} {ld : List Loc} (hd : (ps.filterMap (·.1)).mapM (env k t |>.locate (.sp .global) 1) = some ld) :
    ∀ l ∈ ld, ∃ n a x, l = k.own (.heap a x) ∧ k.ℓ.allocLoc 1 n = some (.heap a x) ∧ k.g.memory a = k.r := by
  intro l hl
  obtain ⟨g, h1, h2⟩ := mapM_mem hd l hl
  obtain ⟨p, h3, h4⟩ := List.mem_filterMap.1 h1
  have h5 := rows_ext (m := midMap k C sh) (bs := [cs]) (sh := a) (ps := ps) (by simp [Tmap.rows, h]) p h3 g h4
  rw [W.set.global] at h2
  obtain ⟨p', h6, rfl⟩ := Option.map_eq_some_iff.1 h2
  obtain ⟨a', A, -, -, -, rfl⟩ := allocLoc_byte h6
  refine ⟨g, _, _, rfl, h6, ?_⟩
  have hx : (midMap k C sh).extent = 3072 * (bif sh then 17280 else 122880) := line_extent (by decide) (by cases sh <;> decide)
  have hb : (midMap k C sh).base = C.buffer k.r k.r + bif sh then At.sharedInner else At.inner := rfl
  rw [hx, hb] at h5
  exact ((Addr.of h6).same W.set W.set.gpu (z := g - C.buffer k.r k.r) (by omega) (by cases sh <;> simp only [Bool.cond_true, Bool.cond_false, At.sharedInner, At.inner, At.size] at h5 ⊢ <;> omega)).1

/-- **A copy of the epilogue's rows writes a number, in the rank's own buffer.** -/
theorem row_copied (front : SafeSm W 0 114688) {e i0 q0 : W.E} {b : Access Loc W.E .unit} {t : Thread k} {i : Nat} {c : AsyncOp} (he : W.H.ev e = .unit i0 b) (h0 : W.H.ev i0 = .own t (t, i) 0 (.issue c)) (hl : W.pc t i ∈ rowCp) (hop : b.op = .copy q0) :
    c = .bulkGroup ∧ Dev W e t i b ∧ (b.fp ≠ [] → W.H.address e = some (C.buffer k.r k.r)) ∧ ∃ n, W.H.wv e = .num n := by
  have hp := past_of h0
  have hi := ev_lt h0
  have hr := List.getElem?_eq_getElem hi
  obtain ⟨r, hr2, hu⟩ := cp_use _ hl
  have hv := valid_of_ev h0 (by simp) hr
  obtain ⟨ls, ld, v, hrc, hls, sh, cs, ps, -, -, hps, hld⟩ := cp_rec hr hp hv hu rfl
  have hy : c = .bulkGroup := by
    obtain ⟨i', n', rc', c1, c2, c3⟩ := own_pos h0
    cases c1
    obtain rfl := Option.some.inj (hr.symm.trans c2)
    rw [hrc] at c3
    obtain ⟨st, g1, g2⟩ := Option.bind_eq_some_iff.1 c3
    obtain rfl := Option.some.inj g1
    exact Ev.issue.inj (List.mem_singleton.1 (List.mem_of_getElem? g2))
  subst hy
  rcases copy_two he h0 hr (by rw [hrc]) with rfl | ⟨q, i1, rfl, hq⟩
  · cases hop
  have home := mid_home W sh hps hld
  have D : Dev W e t i ⟨ld, .copy q⟩ := ⟨⟨i0, he, _, h0, .inr rfl⟩, .inr ⟨q, rfl⟩, fun l hl => by obtain ⟨-, a, x, h, -⟩ := home l hl; exact ⟨a, x, h⟩⟩
  refine ⟨rfl, D, D.address home, ?_⟩
  have hrd : W.H.Reads q := by simp [Exec.Reads, Exec.acc?, hq, Op.reads]
  have h4 := W.wp_lt t
  obtain ⟨n, hn⟩ := (W.ha.wf.rv_wf q hrd).number fun w l hrf => by
    obtain ⟨hw', -, hl1, hl2⟩ := W.ha.wf.rf_wf _ _ _ hrf
    obtain ⟨l0, hl0, hl3⟩ : ∃ l0 ∈ ls, l = k.byte l0 := by
      have : l ∈ ls.map k.byte := by rw [← World.fp_unit hq]; exact hl2
      obtain ⟨l0, h1, h2⟩ := List.mem_map.1 this; exact ⟨l0, h1, h2.symm⟩
    obtain ⟨o, rfl, o1, o2⟩ := hls l0 hl0
    have hl3 : l = sm k t.1 o := by
      rw [hl3]
      have := map_lone (k := k) (fp := [sm k t.1 o]) fun l hl => by rw [List.mem_singleton.1 hl]; infer_instance
      simpa using this
    subst hl3
    obtain ⟨n, hn⟩ : ∃ n, W.H.wv w = .num n := by
      rcases (front t.1 o (Nat.zero_le _) (by omega)).feed hrd (fun ⟨_, _, h⟩ => by rw [hq] at h; cases h) (by simp [Exec.obj, Exec.acc?, hq, Op.obj]) hl2 hw' hl1 with h | hc | ⟨x, hx, hxl, hwx, hne, hc⟩
      · exact h
      · exact absurd hc (W.ha.not_cause_rf hrf)
      · exact (W.ha.no_read_overwritten hrf hx hxl (by rintro rfl; exact W.ha.wf.co_irrefl _ hwx) hne hc hwx).elim
    rw [hn]; rfl
  exact ⟨n, by simp only [Exec.wv, he, Exec.acc?]; exact hn⟩
end Lachesis.MegaMoeEightGpus.Epi
