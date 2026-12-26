import Kernels.MegaMoe.MidD
import Kernels.MegaMoe.Plain9
import Kernels.MegaMoe.OwnTold

/-! # The epilogue's copies store numbers; and what a copy from the device's memory reads -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

namespace World
/-- What a unit of a read and a copy of it does. -/
theorem copy_two {e i0 : W.E} {b : Access Loc W.E .unit} {t : Thread k} {i j : Nat} {y : Ev Loc} {rc : Rec} {ls ld : List Loc} {v : Val} (he : W.H.ev e = .unit i0 b) (h0 : W.H.ev i0 = .own t (t, i) j y) (hr : (W.runs t)[i]? = some rc) (hu : rc.unit = [[⟨ls, .read .weak (.feed .src) v⟩, ⟨ld, .copy 0⟩]]) :
    b = ⟨ls, .read .weak (.feed .src) v⟩ ∨ ∃ q i1, b = ⟨ld, .copy q⟩ ∧ W.H.ev q = .unit i1 ⟨ls, .read .weak (.feed .src) v⟩ := by
  obtain ⟨name, -, h2⟩ := W.named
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
  have back : ∀ {q : W.E}, name q = .unit t i 0 0 → ∃ i1, W.H.ev q = .unit i1 ⟨ls, .read .weak (.feed .src) v⟩ := fun {q} hq => by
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
      injection h17 with h18 h19
      refine ⟨i1, ?_⟩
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
    obtain ⟨i1, h20⟩ := back h19
    exact ⟨h18, i1, h20⟩

/-- **A copy from the device's memory only reads it**, all of it there. -/
theorem bulk_read (TN : Totals W N) {e i0 : W.E} {b : Access Loc W.E .unit} {t : Thread k} {i : Nat} {y : Ev Loc} (he : W.H.ev e = .unit i0 b) (h0 : W.H.ev i0 = .own t (t, i) 0 y) (hw : b.op.writes = false) {dst src : Src Nat} {sz : Span Nat} {mb : Option (Src Nat)} (hln : line (W.pc t i) = (none, .cpBulk .cluster (.sp .global) dst src sz mb none false)) (hsz : (∃ n, sz = .bytes n) ∨ ∃ bs, sz = .tile bs) :
    InDev W e t i b ∧ ∃ v, b.op = .read .weak (.feed .src) v := by
  obtain ⟨t', n, u, j', rc, b0, x, hr, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := unit_pos he
  rw [h0] at h4; injection h4 with a1 a2 a3 a4; cases a1; cases a2; cases a4
  have hp := past_of h0
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  obtain ⟨hv, un, h11, h12⟩ := unit_valid hr h3
  have h11 := List.mem_of_getElem? h11
  have h12 := List.mem_of_getElem? h12
  have hln' : line (W.st t i).pc = _ := hln
  obtain ⟨vd, vs, vm, ps, ls, ld', lf, sg, u0, u1, -, hvs, -, hps, hls, -, -, hsg, rfl⟩ := (W.nx hr).rec_bulk hln' hv (by
    rcases hsz with ⟨n, rfl⟩ | ⟨bs, rfl⟩
    · exact .inl ⟨n, rfl⟩
    · refine .inr fun v hv' => ?_
      have := tile_map hi (told' TN hi hp).named hln
      unfold TState.num at this
      rwa [hv'] at this)
  rw [List.mem_singleton.1 h11] at h12
  rw [h9] at hw
  have hb0 : b0 = ⟨ls, .read .weak (.feed .src) u0⟩ := by
    rcases List.mem_append.1 h12 with m1 | m1
    · rcases List.mem_append.1 m1 with m1 | m1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at m1
        rcases m1 with rfl | rfl
        · rfl
        · cases hw
      · exfalso
        rw [Option.mem_toList] at m1
        cases vm with
        | none => cases hsg; cases m1
        | some m =>
          simp only [Option.mapM_some, Option.bind_eq_bind] at hsg
          obtain ⟨l1, m2, rfl⟩ := Option.map_eq_some_iff.1 hsg
          obtain ⟨l2, -, rfl⟩ := Option.map_eq_some_iff.1 m2
          cases m1; cases hw
    · split at m1
      · cases m1
      · rw [List.mem_singleton.1 m1] at hw; cases hw
  have hop : b.op = .read .weak (.feed .src) u0 := (h10 _ _ _).1 (by rw [hb0])
  have hj : W.H.ev i0 = .own t (t, i) 0 (.issue (if vm.isSome then .bulkMb else .bulkGroup)) := by
    obtain ⟨i', n', rc', c1, c2, c3⟩ := own_pos h0
    cases c1
    obtain rfl := Option.some.inj (hr.symm.trans c2)
    obtain ⟨st, g1, g2⟩ := Option.bind_eq_some_iff.1 c3
    obtain rfl := Option.some.inj g1
    rw [h0, List.mem_singleton.1 (List.mem_of_getElem? g2)]
  refine ⟨⟨⟨i0, he, _, hj, by split <;> rfl, by split <;> rfl⟩, .inl ⟨_, hop⟩, fun l hl => ?_⟩, _, hop⟩
  rw [h6, hb0] at hl
  obtain ⟨a, -, h13⟩ := mapM_mem hls _ hl
  obtain ⟨_, _, _, _, _, h14⟩ := allocLoc_byte ((locGl W.set).1 h13)
  exact ⟨_, _, h14⟩

/-- **A copy of the epilogue's rows writes a number**, as the block's own part of its shared memory is safe. -/
theorem row_copied (front : SafeSm W 0 65536) {e i0 : W.E} {b : Access Loc W.E .unit} {t : Thread k} {i j : Nat} {y : Ev Loc} (he : W.H.ev e = .unit i0 b) (h0 : W.H.ev i0 = .own t (t, i) j y) (hl : W.pc t i ∈ Epi.rowCp) (hw : W.H.Writes e) :
    (∀ l ∈ b.fp, ∃ a x, l = .heap a x) → InDev W e t i b ∧ ∃ n, W.H.wv e = .num n := by
  intro hfp
  have hp := past_of h0
  have hi := Epi.own_lt h0
  have hr := List.getElem?_eq_getElem hi
  obtain ⟨r, hr2, hu⟩ := (Epi.dev_lines _ (List.mem_append_left _ (List.mem_append_right _ hl))).2.2.2 hl
  have hv : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
    obtain ⟨t', n, u, j', rc, b0, x, hr', h3, h4, -⟩ := unit_pos he
    rw [h0] at h4; cases h4
    obtain rfl := Option.some.inj (hr.symm.trans hr')
    exact (unit_valid hr h3).1
  obtain ⟨ls, ld, v, hrc, hls, -⟩ := Epi.cp_rec hr hp hv hu rfl
  have hj : j = 0 ∧ y = .issue .bulkGroup := by
    obtain ⟨i', n', rc', c1, c2, c3⟩ := own_pos h0
    cases c1
    obtain rfl := Option.some.inj (hr.symm.trans c2)
    rw [hrc] at c3
    obtain ⟨st, g1, g2⟩ := Option.bind_eq_some_iff.1 c3
    have := (List.getElem?_eq_some_iff.1 g1).1
    obtain rfl : j = 0 := by simpa using this
    obtain rfl := Option.some.inj g1
    exact ⟨rfl, List.mem_singleton.1 (List.mem_of_getElem? g2)⟩
  obtain ⟨rfl, rfl⟩ := hj
  rcases copy_two he h0 hr (by rw [hrc]) with rfl | ⟨q, i1, rfl, hq⟩
  · simp [Exec.Writes, Exec.acc?, he, Op.writes] at hw
  refine ⟨⟨⟨i0, he, _, h0, rfl, rfl⟩, .inr ⟨q, rfl⟩, hfp⟩, ?_⟩
  have hrd : W.H.Reads q := by simp [Exec.Reads, Exec.acc?, hq, Op.reads]
  have h4 := W.wp_lt t
  obtain ⟨n, hn⟩ := (W.ha.wf.rv_wf q hrd).number fun w l hrf => by
    obtain ⟨hw', -, hl1, hl2⟩ := W.ha.wf.rf_wf _ _ _ hrf
    obtain ⟨o, rfl, o1, o2⟩ := hls l (by simpa [Exec.In, Exec.fp, hq] using hl2)
    obtain ⟨n, hn⟩ : ∃ n, W.H.wv w = .num n := by
      rcases (front t.1 o (Nat.zero_le _) (by omega)).feed hrd (fun ⟨_, _, h⟩ => by rw [hq] at h; cases h) (by simp [Exec.obj, Exec.acc?, hq, Op.obj]) hl2 hw' hl1 with h | hc | ⟨x, hx, hxl, hwx, hne, hc⟩
      · exact h
      · exact absurd hc (W.ha.not_cause_rf hrf)
      · exact (W.ha.no_read_overwritten hrf hx hxl (by rintro rfl; exact W.ha.wf.co_irrefl _ hwx) hne hc hwx).elim
    rw [hn]; rfl
  exact ⟨n, by simp only [Exec.wv, he, Exec.acc?]; exact hn⟩
end World
end Lachesis.MegaMoe
