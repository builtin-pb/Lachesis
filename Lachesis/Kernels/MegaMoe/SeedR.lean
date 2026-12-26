import Kernels.MegaMoe.SeedS
import Kernels.MegaMoe.OwnFront

/-! # A row's way from the host's part of the buffer into the pool

A lane copies the row into its warp's place in shared memory, another waits for it and copies it out. The places are used turn after turn: what a copy out reads is what its turn's copy in wrote. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u : Thread k} {i j p x iu : Nat} {a : W.E}

namespace World
/-- Places from `adr c x` on, one by one. -/
theorem run_get {t : Thread k} {sw : Win} (hw : sw = .sp .shared ∨ sw = .cluster) {x z : Nat} (hx : x + z ≤ smBytes) {ls : List Loc} (h : (List.range z).mapM (fun j => (env k d t).locate sw 1 (adr t.1 x + j)) = some ls) (W : World k d C) : ∀ j < z, ls[j]? = some (sm t.1 (x + j)) := fun j hj => by
  have hsm : smBytes = 205940 := rfl
  obtain ⟨hlen, hget⟩ := Front.mapM_getElem? h
  rw [List.length_range] at hlen
  have h3 := hget j
  rw [List.getElem?_range hj, Option.bind_some, List.getElem?_eq_getElem (by omega : j < ls.length)] at h3
  rw [List.getElem?_eq_getElem (by omega : j < ls.length)]
  congr 1
  rw [adr_add] at h3
  rcases hw with rfl | rfl
  · obtain ⟨o, h1, h2, h4⟩ := W.set.own_inv t h3
    rw [adr_def, adr_def] at h2
    rw [h4, show o = x + j by omega]
  · obtain ⟨c', o, h1, -, h2, h4, h5⟩ := W.set.both_inv t h3
    have : c' = t.1 ∧ o = x + j := by rw [adr_def, adr_def] at h4; unfold ld at h1; omega
    rw [h5, this.1, this.2]
/-- And of the buffer. -/
theorem run_buf {t : Thread k} {o z : Nat} (ho : o + z ≤ 371311872) {ls : List Loc} (h : (List.range z).mapM (fun j => (env k d t).locate (.sp .global) 1 (bufA k + o + j)) = some ls) (W : World k d C) : ∀ j < z, ls[j]? = some (MegaMoe.buf (o + j)) := fun j hj => by
  obtain ⟨hlen, hget⟩ := Front.mapM_getElem? h
  have h3 := hget j
  rw [List.getElem?_range hj, Option.bind_some, W.set.global, Nat.add_assoc, show k.allocLoc 1 (bufA k + (o + j)) = some (MegaMoe.buf (o + j)) from W.set.arr_loc .buffer (show o + j < 371311872 by omega)] at h3
  exact h3.symm

/-- **A copy out of a warp's place, byte by byte**: from the place to the pool's place that its lane tells. -/
theorem copied_out {δ : Nat} {e0 w r : W.E} {y : Ev Loc} {fp : List Loc} (hx : (W.pc t i, δ) ∈ pullOut) (he : W.H.ev e0 = .own t (t, i) j y) (hw : W.H.ev w = .unit e0 ⟨fp, .copy r⟩) :
    ∃ (u : Thread k) (j' : Nat) (ls : List Loc) (u0 : Val), Mate u t ∧ ln u = (if δ = 0 then 0 else 1) ∧ OneTurn W t i u j' ∧ W.H.ev r = .unit e0 ⟨ls, .read .weak (.feed .src) u0⟩ ∧ (∀ z < 2048, fp[z]? = some (MegaMoe.buf (192314112 + 2048 * plc W u j' + z))) ∧ ls.length = 2048 ∧ ∀ z < 2048, ls[z]? = some (sm t.1 (rowAt (wp t) δ + z)) := by
  have TN := told_all_right W
  have hi := ev_lt he
  have hp := past_of he
  have hr := List.getElem?_eq_getElem hi
  have N0 := W.nx hr
  obtain ⟨dst, src, n, hl, h⟩ := pullOut_line hx
  have h24 : 395 ≤ W.pc t i ∧ W.pc t i < 850 := by simp only [pullOut, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx; omega
  have hwp := pull_warp hi hp h24
  have hδ : δ ≤ 2048 := by simp only [pullOut, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx; omega
  have hsm : smBytes = 205940 := rfl
  have v2 := out_size hx hi hl
  obtain ⟨u, j', w1, w2, w3, v1⟩ := out_told hx hi hp hl rfl
  have v3 := val hi hp rfl (by omega) _ _ h (fun _ => rfl)
  have hq : plc W u j' ≤ 21119 := by unfold plc; split <;> [exact (pool_low j' w3.lt.le).1; exact (pool_low j' w3.lt.le).2]
  obtain ⟨z, hz⟩ : ∃ z, z = 2048 := ⟨_, rfl⟩
  rw [← hz] at v2
  obtain ⟨ls, ld, u0, a4, a5, a7⟩ := N0.rec_bytes_grp hl (valid_ev TN he) v2 (by omega) v1 v3
  rw [sa_adr] at a4
  obtain ⟨-, -, -, ⟨r', w', b', b3, b4, rfl, b5⟩, -⟩ := bytes_events (hr.trans (congrArg some a7)) (m := []) (z := 0) (u1 := u0) (fun a ha => by cases ha) he
  have g1 := run_get (.inl rfl) (x := rowAt (wp t) δ) (z := z) (by unfold rowAt; omega) a4 W
  have g2 := run_buf (o := 192314112 + 2048 * plc W u j') (z := z) (by omega) a5 W
  have g3 : ls.length = z := by have := (Front.mapM_getElem? a4).1; rw [this, List.length_range]
  rcases b5 hw with h1 | rfl | h1
  · subst h1; rw [b3] at hw; cases hw
  · rw [b4] at hw; cases hw
    exact ⟨u, j', ls, u0, w1, w2, w3, b3, fun q h => g2 q (by omega), g3.trans hz, fun q h => g1 q (by omega)⟩
  · exact absurd h1.1 (by simp)

/-- **A copy into a warp's place, byte by byte**: from the host's row that its lane tells. -/
theorem copied_in {δ : Nat} {e0 : W.E} {y : Ev Loc} (hx : (W.pc t i, δ) ∈ pullIn) (he : W.H.ev e0 = .own t (t, i) j y) :
    ∃ (u : Thread k) (j' : Nat) (ls ld : List Loc) (r w : W.E) (u0 : Val), Mate u t ∧ ln u = (if δ = 0 then 0 else 1) ∧ OneTurn W t i u j' ∧ W.H.ev r = .unit e0 ⟨ls, .read .weak (.feed .src) u0⟩ ∧ W.H.ev w = .unit e0 ⟨ld, .copy r⟩ ∧
      (∀ z < 2048, ls[z]? = some (MegaMoe.buf (155611392 + 2048 * W.ρ u j' (if W.pc t i < 575 then 105127 else 110243) + z))) ∧ ls.length = 2048 ∧ W.ρ u j' (if W.pc t i < 575 then 105127 else 110243) ≤ 17279 ∧ ∀ z < 2048, ld[z]? = some (sm t.1 (rowAt (wp t) δ + z)) := by
  have TN := told_all_right W
  have hi := ev_lt he
  have hp := past_of he
  have hr := List.getElem?_eq_getElem hi
  have N0 := W.nx hr
  have hb2 := (buf_room W).2.1
  obtain ⟨dst, src, n, q, hl, h⟩ := pullIn_line hx
  have h24 : 395 ≤ W.pc t i ∧ W.pc t i < 850 := by simp only [pullIn, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx; omega
  have hwp := pull_warp hi hp h24
  have hδ : δ ≤ 2048 := by simp only [pullIn, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx; omega
  have hsm : smBytes = 205940 := rfl
  obtain ⟨-, -, v2, -⟩ := in_src TN hx hi hp hl
  have small : ∀ {u : Thread k} {j v : Nat}, j < (W.runs u).length → W.Past u j → (v, (⟨0, 0, 17279, 1, 0⟩ : Iv)) ∈ owed → W.ρ u j v ≤ 17279 := fun {u j v} hj hp h => by
    obtain ⟨z, e, -, g, -⟩ := (wide facts_ok ranges_ok owed_ok hj.le hp (owed_all TN u j hj.le hp)).1 _ (List.mem_append_right _ h)
    have e : W.ρ u j v = 0 + z := e
    have g : z ≤ 17279 := g
    omega
  -- the lane that tells the row
  have key : ∀ {s v : Nat}, (W.pc t i, s, (if δ = 0 then 0 else 1), fromT v 155611392) ∈ rowL → 118 ≤ s → (v, (⟨0, 0, 17279, 1, 0⟩ : Iv)) ∈ owed → (if W.pc t i < 575 then 105127 else 110243) = v →
      (424 ≤ s ∧ s < 575 ∧ 424 ≤ W.pc t i ∧ W.pc t i < 575 ∨ 686 ≤ s ∧ s < 847 ∧ 686 ≤ W.pc t i ∧ W.pc t i < 847) → ∃ (u : Thread k) (j : Nat), Mate u t ∧ ln u = (if δ = 0 then 0 else 1) ∧ OneTurn W t i u j ∧ W.ρ u j (if W.pc t i < 575 then 105127 else 110243) ≤ 17279 ∧ (W.st t i).val (env k d t) src = some (bufA k + (155611392 + 2048 * W.ρ u j (if W.pc t i < 575 then 105127 else 110243))) := fun {s v} hrow h118 hr hv hbody => by
    rw [hv]
    have ev : ∀ (u : Thread k) (j : Nat), j < (W.runs u).length → W.Past u j → W.pc u j = s → (fromT v 155611392).eval (W.ρ u j) = bufA k + (155611392 + 2048 * W.ρ u j v) := fun u j h1 h2 h3 => by
      have := small h1 h2 hr
      simp only [fromT, Term.eval, op_add, op_wide32, buf h1.le h2 (by omega) ((W.way u).pc_lt h1)]; omega
    obtain ⟨u, j, a1, a2, a3, a4, a5, a6, a7⟩ := row_told hrow hi hp rfl fun u j h1 h2 h3 => by
      rw [ev u j h1 h2 h3]; have := small h1 h2 hr; omega
    refine ⟨u, j, a1, a2, ⟨a3, a4, a6, by rw [a5]; exact hbody⟩, small a3 (a4.mono (Nat.le_succ j)) hr, ?_⟩
    have hrow := List.all_eq_true.1 rowL_ok _ hrow
    simp only [rowOk, Bool.and_eq_true] at hrow
    have hc := hrow.1.2
    unfold copyLine at hc
    rw [hl] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨ta, f1, f2⟩ := (Option.any_eq_true _ _).1 hc.1
    obtain rfl := sameT_eq f2
    simp only [ite_true] at f1
    rw [rd_ok N0.win N0.lt32 N0.on.2 f1]
    change some (Term.eval (W.ρ t i) _) = _
    rw [a7, ev u j a3 (a4.mono (Nat.le_succ j)) a5]
  obtain ⟨u, j', w1, w2, w3, w4, v1⟩ : ∃ (u : Thread k) (j : Nat), Mate u t ∧ ln u = (if δ = 0 then 0 else 1) ∧ OneTurn W t i u j ∧ W.ρ u j (if W.pc t i < 575 then 105127 else 110243) ≤ 17279 ∧ (W.st t i).val (env k d t) src = some (bufA k + (155611392 + 2048 * W.ρ u j (if W.pc t i < 575 then 105127 else 110243))) := by
    simp only [pullIn, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
    rcases hx with ⟨h', rfl⟩ | ⟨h', rfl⟩ | ⟨h', rfl⟩
    · exact key (s := 424) (v := 105127) (by rw [h']; simp [rowL]) (by decide) (by simp [owed]) (by rw [h']; rfl) (by rw [h']; decide)
    · exact key (s := 686) (v := 110243) (by rw [h']; simp [rowL]) (by decide) (by simp [owed]) (by rw [h']; rfl) (by rw [h']; decide)
    · exact key (s := 702) (v := 110243) (by rw [h']; simp [rowL]) (by decide) (by simp [owed]) (by rw [h']; rfl) (by rw [h']; decide)
  have v3 := val hi hp rfl (by omega) _ _ h.1 (fun _ => rfl)
  have v4 := val hi hp rfl (by omega) _ _ h.2 (fun _ => rfl)
  generalize hR : W.ρ u j' (if W.pc t i < 575 then 105127 else 110243) = R at w4 v1 ⊢
  obtain ⟨z, hz⟩ : ∃ z, z = 2048 := ⟨_, rfl⟩
  rw [← hz] at v2
  have hmb := mb_own' W t (o := 205632 + 8 * wp t) (by omega) (by omega)
  obtain ⟨ls, ld, u0, u1, a4, a5, a7⟩ := N0.rec_bytes_mb hl (valid_ev TN he) v2 (by omega) v3 v1 v4 hmb
  rw [sa_adr] at a5
  obtain ⟨-, -, -, ⟨r, w, b', b3, b4, rfl, -⟩, -⟩ := bytes_events (hr.trans (congrArg some a7)) (m := mb t.1 (205632 + 8 * wp t)) (u1 := u1) (fun a ha => by cases ha; rfl) he
  have g1 := run_get (.inr rfl) (x := rowAt (wp t) δ) (z := z) (by unfold rowAt; omega) a5 W
  have g2 := run_buf (o := 155611392 + 2048 * R) (z := z) (by omega) a4 W
  have g3 : ls.length = z := by have := (Front.mapM_getElem? a4).1; rw [this, List.length_range]
  exact ⟨u, j', ls, ld, r, w, u0, w1, w2, w3, b3, b4, by rw [hR]; exact fun q h => g2 q (by omega), g3.trans hz, by rw [hR]; exact w4, fun q h => g1 q (by omega)⟩
end World
end Lachesis.MegaMoe
