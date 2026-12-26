import Kernels.MegaMoe.OwnFrom
import Kernels.MegaMoe.MidM
import Kernels.MegaMoe.SeedR
import Kernels.MegaMoe.FillV
import Kernels.MegaMoe.Wrote

/-! # The last copy, byte by byte: from a row's results to its place in shared memory -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

/-- **The last copy of the row that `u` is at**, at its record `j`: `r` reads the row's results, and `w` writes them. -/
structure Copies (W : World k d C) (u : Thread k) (j : Nat) (e0 r w : W.E) : Prop where
  reads : ∃ ls v, W.H.ev r = .unit e0 ⟨ls, .read .weak (.feed .src) v⟩ ∧ ls.length = 4096 ∧ ∀ p < 4096, ls[p]? = some (MegaMoe.buf (300532992 + 4096 * W.ρ u j 160416 + p))
  writes : ∃ ld, W.H.ev w = .unit e0 ⟨ld, .copy r⟩ ∧ ld.length = 4096 ∧ ∀ p < 4096, ld[p]? = some (sm u.1 (lastAt (wp u) (trnL W u j % 2) + p))

namespace World
/-- Where the last copy's row stands. -/
theorem last_row {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 5507) {dw sw : Win} {dst src n : Src Nat} {q c : Option (Src Nat)} {f : Bool} {g} (hl : line (W.pc t i) = (g, .cpBulk dw sw dst src (.bytes n) q c f)) :
    (W.st t i).val (env k d t) src = some (bufA k + (300532992 + 4096 * W.ρ t i 160416)) ∧ (W.st t i).val (env k d t) n = some 4096 ∧ 4096 * W.ρ t i 160416 + 4096 ≤ 70778880 := by
  have N0 := W.nx (List.getElem?_eq_getElem hi)
  have h := line5507
  rw [← hpc, hl] at h
  split at h
  swap
  · cases h
  rename_i heq
  cases heq
  simp only [Bool.and_eq_true] at h
  obtain ⟨ta, g1, g2⟩ := (Option.any_eq_true _ _).1 h.1
  obtain ⟨tn, g3, g4⟩ := (Option.any_eq_true _ _).1 h.2
  obtain rfl := sameT_eq g2
  obtain rfl := sameT_eq g4
  have hrw := row_out hi.le hp (by rw [hpc]; decide)
  have hr' := (out_room W).2.2.2
  have h0 := late_place i hi.le hp
  have hbf := buf hi.le hp (by rw [hpc]; decide) (by rw [hpc]; decide)
  obtain ⟨hB1, hB2, hB3⟩ := buf_room W
  refine ⟨(rd_ok N0.win N0.lt32 N0.on.2 g1).trans (congrArg some ?_), rd_ok N0.win N0.lt32 N0.on.2 g3, by omega⟩
  rw [lateT, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
  simp only [Term.eval, op_add, op_wide32, h0, hbf]
  generalize W.ρ t i 160416 = r at *
  generalize bufA k = B at *
  omega

/-- **What writes to such a place in shared memory for a copy at 5507** writes the row's results. -/
theorem copies_at (TN : Totals W N) {t : Thread k} {i c o : Nat} {e0 w : W.E} (h0 : W.H.ev e0 = .own t (t, i) 0 (.issue .bulkMb)) (hpc : W.pc t i = 5507) (hw : W.H.issueOf w = some e0) (hwr : W.H.Writes w) (hl : W.H.In w (sm c o)) (ho : o < 65536) : ∃ r, Copies W t i e0 r w := by
  have hi := ev_lt h0
  have hp := past_of h0
  have hv := valid_ev TN h0
  have N0 := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨dst, src, n, q, hln, h⟩ := last_in
  have hw8 := tail_warp hi hp (by omega)
  have hw' := W.wp_lt t
  have s1 := slot_in hi hp (.inl hpc)
  have hs : trnL W t i % 2 < 2 := Nat.mod_lt _ (by decide)
  have ok := lastMb_ok hw' hw8 hs
  have hsm : smBytes = 205940 := rfl
  have hl' : line (W.pc t i) = _ := (congrArg line hpc).trans hln
  obtain ⟨v1, v2, y1⟩ := last_row hi hp hpc hl'
  have v3 := val hi hp hpc (by omega) _ _ h.1 (fun h => by simp only [h _ (.head _)])
  have v4 := val hi hp hpc (by omega) _ _ h.2 (fun h => by simp only [h _ (.head _)])
  rw [s1] at v3 v4
  obtain ⟨z, hz⟩ : ∃ z, z = 4096 := ⟨_, rfl⟩
  rw [← hz] at v2
  have hmb := mb_own' W t (o := lastMb (wp t) (trnL W t i % 2)) ok.1 ok.2.1
  obtain ⟨ls, ld, u0, u1, a4, a5, a7⟩ := N0.rec_bytes_mb hl' hv v2 (by omega) v3 v1 v4 hmb
  rw [sa_adr] at a5
  have g1 := run_get (.inr rfl) (x := lastAt (wp t) (trnL W t i % 2)) (z := z) (by unfold lastAt; omega) a5 W
  have g2 := run_buf (o := 300532992 + 4096 * W.ρ t i 160416) (z := z) (by omega) a4 W
  have g3 := (Front.mapM_getElem? a5).1
  have g4 := (Front.mapM_getElem? a4).1
  rw [List.length_range] at g3 g4
  subst hz
  obtain ⟨-, -, -, ⟨r, w', b', b3, b4, rfl, b5⟩, -⟩ := bytes_events ((List.getElem?_eq_getElem hi).trans (congrArg some a7)) (m := mb t.1 (lastMb (wp t) (trnL W t i % 2))) (u1 := u1) (fun a ha => by cases ha; rfl) h0
  obtain ⟨b, hb⟩ := issue_unit hw
  refine ⟨r, ⟨ls, _, b3, g4, g2⟩, ld, ?_, g3, g1⟩
  rcases b5 hb with rfl | rfl | ⟨-, rfl⟩
  · simp [Exec.Writes, Exec.acc?, b3, Op.writes] at hwr
  · exact b4
  · exfalso
    obtain ⟨-, h5, -⟩ := mem_mb.1 (show sm c o ∈ mb t.1 (lastMb (wp t) (trnL W t i % 2)) by unfold Exec.In Exec.fp at hl; rw [hb] at hl; exact hl)
    omega

/-- **Who writes a result** is a store of the epilogue's. -/
theorem puts_of (TN : Totals W N) {e : W.E} {l : Loc} {o : Nat} (hi : ¬W.H.IsInit e) (hw : W.H.Writes e) (hl : W.H.In e l) (ho : k.allocLoc 1 (bufA k + o) = some l) (h1 : 300532992 ≤ o) (h2 : o < 371311872) : ∃ t i n b s x z g, PutsOut W l o e t i n b s x z g := by
  have hR : Midway o := ⟨by omega, h2⟩
  obtain ⟨a, _, _, _, _, hla⟩ := allocLoc_byte ho
  have at_ : ∀ {o'}, k.allocLoc 1 (bufA k + o') = some l → o = o' := fun h => by have := KLaunch.allocLoc_inj h ho; omega
  rcases mid_use TN hi hl ho hR with ⟨t, i, hil, hp, hm, P⟩ | ⟨i0, c, he⟩
  · have hOf := P.facts.2.2.2.2.2.2.1
    rcases mid_forms.2 _ hm with ⟨h, v, hx⟩ | ⟨br, H, v, c, hx⟩
    · exfalso
      obtain ⟨n, b, s, y, -, -, a1, a2, a3, a4, a5, -, -, a6⟩ := Epi.sca_is TN hOf hx rfl hl
      obtain ⟨z, z1, z2⟩ := a6 l hl
      have := at_ z2
      have h3 := W.wp_lt t
      have := (scaB_room (y := y) a1 a2 (rk_lt t) (by have := (sca_row hx hx).1; dsimp only at this; omega) z1).2
      omega
    · obtain ⟨n, b, s, b1, b2, b3, b4, b5, -, b6, b7⟩ := Epi.out_is TN hOf hx rfl hl
      have hA := out_row_is TN hil hp hx rfl b1 b2 b5 b7
      obtain ⟨z, z1, z2⟩ := b6 l hl
      have h17 := (row_place hA hA).2
      rw [Nat.min_eq_left (by omega)] at z2
      exact ⟨t, i, n, b, s, _, z, _, hil, hp, rfl, hx, P, b5, b1, b2, b4, hA, z1, at_ z2⟩
  · exfalso
    subst hla
    obtain ⟨t, i, y, g1, hil, hp, ⟨g2, g3, -⟩ | ⟨g2, -⟩⟩ := mid_copy TN he hl ho hR
    · obtain ⟨n, b, s, -, -, a3, a4, -, a6⟩ := Epi.mid_is TN (x := e) (u := t) ⟨i0, 0, y, g1, .inr (by simp [Exec.issueOf, he])⟩ (by simpa [Exec.Writes, Exec.acc?, he] using g2) g3
      obtain ⟨y, z, b1, b2, b3, b4⟩ := (a6 _).1 hl
      have := at_ b4
      have := (cp_row g3 g3).1
      have := W.wp_lt t; have := rk_lt t
      unfold Epi.midB at *; omega
    · simp [Exec.Writes, Exec.acc?, he, g2] at hw

/-- **What the copy writes is what the epilogue wrote.** -/
theorem copied_byte (TN : Totals W N) {u : Thread k} {j p v : Nat} {e0 r w : W.E} (h0 : W.H.ev e0 = .own u (u, j) 0 (.issue .bulkMb)) (hpc : W.pc u j = 5507) (R : Copies W u j e0 r w) (hp : p < 4096) (h : W.Wrote (MegaMoe.buf (300532992 + 4096 * W.ρ u j 160416 + p)) v) : (W.H.wv w).part 8 p = some v := by
  obtain ⟨⟨ls, x, g1, g2, g3⟩, ld, g4, -, -⟩ := R
  have hrd : W.H.Reads r := by simp [Exec.Reads, Exec.acc?, g1, Op.reads]
  have hnw : ¬W.H.Writes r := by simp [Exec.Writes, Exec.acc?, g1, Op.writes]
  have hfp : W.H.fp r = ls := by simp only [Exec.fp, g1]
  have hat : (W.H.fp r)[p]? = some (MegaMoe.buf (300532992 + 4096 * W.ρ u j 160416 + p)) := by rw [hfp]; exact g3 p hp
  have hrow := row_out (ev_lt h0).le (past_of h0) (by rw [hpc]; decide)
  have hr' := (out_room W).2.2.2
  have num : ∃ n, W.H.rv r = .num n := bytes_read TN hrd fun l hl => by
    unfold Exec.In at hl; rw [hfp] at hl
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hl
    have := (List.getElem?_eq_some_iff.1 hm).1
    rw [g3 m (by omega)] at hm; cases hm
    exact .inl ⟨_, _, rfl⟩
  have hin := List.mem_of_getElem? hat
  obtain ⟨w2, hrf⟩ := W.ha.wf.rf_total r _ hrd hin
  obtain ⟨dst, src, n, mb, hln⟩ := last_tabs.2.2.1
  obtain ⟨I, -⟩ := bulk_read TN g1 h0 rfl (hpc ▸ hln) (.inl ⟨_, rfl⟩)
  have hal : k.allocLoc 1 (bufA k + (300532992 + 4096 * W.ρ u j 160416 + p)) = some (MegaMoe.buf (300532992 + 4096 * W.ρ u j 160416 + p)) := W.set.arr_loc .buffer (show _ < 371311872 by omega)
  obtain ⟨m, m1, m2⟩ := wrote_source h hrf hnw fun w3 k1 k2 k3 => by
    obtain ⟨t, i, n, b, s, x, z, g, P⟩ := puts_of TN k2 k1 k3 hal (by omega) (by omega)
    exact P.read I hpc (fun e => hnw (e ▸ k1))
  have := read_part hrf num (by rw [space_heap]; rfl) hat m1 m2
  simpa only [Exec.wv, g4, Exec.acc?] using this
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.copied_byte
