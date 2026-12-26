import Kernels.MegaMoeEightGpus.NumN
import Kernels.MegaMoeEightGpus.NumE
import Kernels.MegaMoeEightGpus.DataInner
import Kernels.MegaMoeEightGpus.EpiQ
import Kernels.MegaMoeEightGpus.PoolB

/-! # Who writes the numbers between the products and their scales, and that it is done -/

namespace Lachesis.MegaMoeEightGpus.Num
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World Epi

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u v : Thread k} {i j : Nat} {own : Bool}

/-- The two ways to name a place between the products. -/
theorem inner_at (own : Bool) (b s r y z : Nat) : innerAt own b s r y z = midB (kindOf own false) b s r y z := by cases own <;> rfl
theorem scale_in (own : Bool) {b s r y z : Nat} (hr : r < 2) (hy : y < 192) (hz : z < 2) : scaleIn own b s r y z = scaB (kindOf own false) b s r y z := by
  unfold scaleIn Field.scaleAt
  rw [show (192 * b + y) / 192 = b by omega, show (192 * b + y) % 192 = y by omega, show (4 * s + 2 * r + z) / 4 = s by omega, show (4 * s + 2 * r + z) % 4 = 2 * r + z by omega, show MegaMoeEightGpus.turn y = scr y by unfold MegaMoeEightGpus.turn scr; omega]
  cases own
  · show 1870732032 + (4 * (983040 * s + (256 * b + scr y)) + (2 * r + z)) = 1870732032 + 4 * (983040 * s + 256 * b + scr y) + 2 * r + z
    omega
  · show 378477312 + (4 * (138240 * s + (256 * b + scr y)) + (2 * r + z)) = 378477312 + 4 * (138240 * s + 256 * b + scr y) + 2 * r + z
    omega

/-- **A copy's write is there**, with each of its bytes, in a run that ends. -/
theorem copy_there (F : Finished W) (hi : i < (W.runs t).length) (hp : W.Past t i) (hl : W.pc t i ∈ rowCp) {j z : Nat} (hj : j < 32) (hz : z < 64) :
    ∃ w, W.Mine w ∧ W.H.Writes w ∧ W.H.In w (buf k (midB (W.ρ t i 27604) (W.ρ t i 27612) (W.ρ t i 27676) (rk t) (96 * ((wp t - 8) / 4) + firstRow (W.pc t i) + j) z)) := by
  have ht := List.all_eq_true.1 turn_ok _ hl
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨⟨_, hu, rfl⟩, -⟩, -⟩ := ht
  have hr := List.getElem?_eq_getElem hi
  obtain ⟨ls, ld, v, hrc, h1, h2⟩ := cp_pairs F.told hr hp (done_valid F.told hi (W.done_of F.runs t i)) hu rfl
  obtain ⟨n, l, h3, h4⟩ := h2 j hj z hz
  obtain ⟨j', -, z', hz', h5, h6⟩ := h1 n l h3
  rw [h4] at h6
  have h7 := (sm_inj (Option.some.inj h6)).2
  obtain ⟨rfl, rfl⟩ := nook_one hz hz' (Nat.add_left_cancel h7)
  obtain ⟨e0, he0⟩ := W.done_of F.runs t i ((own_of hr).2 (by rw [hrc]; rfl) : ownAt W.X.all t i 0 0 = some (.issue .bulkGroup))
  obtain ⟨-, -, -, ⟨r, w, b', -, hw, rfl, -⟩, -⟩ := bytes_events (sg := none) (m := []) (z := 0) (u1 := v) (hr.trans (congrArg some hrc)) (fun a ha => by cases ha) he0
  refine ⟨w, ⟨t, by simp [Exec.thOf, hw, he0]⟩, by simp [Exec.Writes, Exec.acc?, hw, Op.writes], ?_⟩
  unfold Exec.In
  rw [World.fp_unit hw, ← h5]
  exact List.mem_map.2 ⟨l, List.mem_of_getElem? h3, rfl⟩

theorem first_rows : ∀ rr < 3, firstRow (copyAt rr) = 32 * rr ∧ roundAt (copyAt rr) = rr ∧ copyAt rr ∈ rowCp ∧ within path1 (copyAt rr) = true ∧ 3437 ≤ copyAt rr ∧ copyAt rr < 5161 := by decide
theorem row_rounds : ∀ p ∈ rowCp, firstRow p = 32 * roundAt p ∧ roundAt p < 3 ∧ within path1 p = true ∧ 3437 ≤ p ∧ p < 5161 := by decide

/-- **Whoever writes a byte between the products** has it from the lane that the byte's place names, in the task that is its slice's; and in a run that ends it is written. -/
theorem mid_lane (F : Finished W) {c' n b s r y z h : Nat} (J : W.Tasked c' n (kindOf own false) b s) (h5 : W.Posted c' n 5 h) (hr : r < 2) (hy : y < h) (hy' : y < 192) (hz : z < 64) {g : Piece} (hg : pieces[pieceOf y]? = some g) :
    (∃ w, W.Mine w ∧ W.H.Writes w ∧ W.H.In w (buf k (innerAt own b s r y z))) ∧ ∀ w, W.Mine w → W.H.Writes w → W.H.In w (buf k (innerAt own b s r y z)) →
      ∃ u i, Here W (ld c' + r) (8 + 4 * (y / 96) + z / 16) (4 * (z % 8) + y % 8 / 2) n u i ∧ W.pc u i = g.stm ∧ LeavesAt W.X w (buf k (innerAt own b s r y z)) (bits (W.ρ u i (ans (g.cvt (z / 8 % 2)) 0)) (8 * (y % 2)) 8) := by
  have S := F.totals.toSums
  obtain ⟨hs, hb⟩ := slice_few F J
  simp only [Bool.false_eq_true, ite_false] at hs
  have hb6 : b < 640 := by unfold linesOf at hb; split at hb <;> omega
  have hk : kindOf own false = 1 ∨ kindOf own false = 3 ∧ b < 11 := by
    have := tasked_low J
    unfold Kinds at this; cases own <;> simp [kindOf] at this ⊢; omega
  rw [inner_at]
  -- a record of a copy in this task's round
  have task : ∀ {t : Thread k} {i : Nat}, i < (W.runs t).length → W.Past t i → W.pc t i ∈ rowCp → 8 ≤ wp t ∧ wp t < 16 ∧ ∃ n1, W.rnd t i = n1 + 1 ∧ W.Tasked t.1 n1 (W.ρ t i 27604) (W.ρ t i 27612) (W.ρ t i 27676) ∧ (W.ρ t i 27604 = 1 ∨ W.ρ t i 27604 = 3 ∧ W.ρ t i 27612 < 11) ∧ W.ρ t i 27676 < 24 ∧ W.ρ t i 27612 < 640 := fun {t i} hi hp hl => by
    have hw : 8 ≤ wp t := epi_warp hi hp (.inl (by have := row_rounds _ hl; omega))
    exact ⟨hw, W.wp_lt t, first_task F.told hi hp ⟨hw, W.wp_lt t⟩ (row_rounds _ hl).2.2.1⟩
  constructor
  · -- it is written
    obtain ⟨v, v1, v2, -⟩ := W.thread (ld c' + r) (8 + 4 * (y / 96)) 0 (by
      obtain ⟨us, is, J0⟩ := J.1
      have h1 := W.set.cta us; have h2 : us.1.val = ld c' := J0.2.2.2.1; unfold ld at h2 ⊢; omega) (by omega) (by decide)
    have hv : ld v.1 = ld c' := by rw [v1]; unfold ld; omega
    obtain ⟨u, i, hm, a1, a2, a3, a4⟩ := copier F J (rr := y % 96 / 32) (v := v) (by omega) hv h5 (by omega) (by omega)
    have hl : W.pc u i ∈ rowCp := by rw [a3]; exact (first_rows _ (by omega)).2.2.1
    obtain ⟨-, -, n1, b1, b2, -⟩ := task a1 a2 hl
    obtain rfl : n1 = n := by omega
    have hu : ld c' = ld u.1 := by rw [hm.1, hv]
    have e0 := post_pair S J.1 b2.1 hu
    have e1 := post_pair S J.2.1 b2.2.1 hu
    have e2 := post_pair S J.2.2 b2.2.2 hu
    have hrk : rk u = r := by unfold rk; rw [hm.1, v1]; unfold ld; omega
    obtain ⟨w, c1, c2, c3⟩ := copy_there F a1 a2 hl (j := y % 32) (z := z) (by omega) hz
    refine ⟨w, c1, c2, ?_⟩
    rw [← e0, ← e1, ← e2, hrk, a3, (first_rows _ (by omega)).1, hm.2, v2, show 96 * ((8 + 4 * (y / 96) - 8) / 4) + 32 * (y % 96 / 32) + y % 32 = y by omega] at c3
    exact c3
  · intro w mw hw hl
    have hR : Midway (midB (kindOf own false) b s r y z) := by
      have := (mid_span hk hb6 hs hr hy').1 hz
      unfold Midway; split at this <;> omega
    obtain ⟨t, i, n1, kd1, b1, s1, y1, cp, P⟩ := mid_put F.told (mid_use F.told (fetches_all W) World.tails mw (.inr hw) hl hR) hw
    have hy1 : y1 < 192 := by have := P.row; have := P.warp; have : firstRow (W.pc t i) ≤ 64 := by { unfold firstRow; cases Nat.ble (W.pc t i) 4055 <;> cases Nat.ble (W.pc t i) 4601 <;> decide }; omega
    cases cp with
    | false =>
      exfalso
      obtain ⟨-, -, ⟨z1, hz1, e⟩, -⟩ := P.store rfl
      exact (mid_inj hk P.kind hb6 P.tile hs P.slice hr (rk_lt t) hy' hy1).2.2 hz hz1 e
    | true =>
      obtain ⟨hpc, -, i0, x, c, q, ev, ev0, -⟩ := P.copy rfl
      have hof : W.Of w t i := ⟨i0, 0, _, ev0, .inr (by simp [Exec.issueOf, ev])⟩
      obtain ⟨w8, w16, n2, d1, d2, d3, d4, d5⟩ := task P.lt P.past hpc
      obtain ⟨f1, f2, -, f4, f5⟩ := row_rounds _ hpc
      -- each of the write's bytes there
      have at_ : ∀ {m}, (W.H.fp w)[m]? = some (buf k (midB (kindOf own false) b s r y z)) → ∃ (v : Nat), W.H.wv w = .num v ∧ ∃ u i, Here W (ld c' + r) (8 + 4 * (y / 96) + z / 16) (4 * (z % 8) + y % 8 / 2) n u i ∧ W.pc u i = g.stm ∧ bits v (8 * m) 8 = bits (W.ρ u i (ans (g.cvt (z / 8 % 2)) 0)) (8 * (y % 2)) 8 := fun {m} hm => by
        obtain ⟨v, e1, j, hj, z1, hz1, e2, g1, hg1, u, i', H, h6, h7⟩ := copied_byte F hw hof hpc hm
        have hw2 : (wp t - 8) / 4 < 2 := by omega
        have e3 : midB (kindOf own false) b s r y z = midB (W.ρ t i 27604) (W.ρ t i 27612) (W.ρ t i 27676) (rk t) (96 * ((wp t - 8) / 4) + firstRow (W.pc t i) + j) z1 := by injection e2 with _ e2; injection e2
        obtain ⟨x0, x1, x2, x3, x4⟩ := (mid_inj hk d3 hb6 d5 hs d4 hr (rk_lt t) hy' (by omega)).1 hz hz1 e3
        have x5 : z = z1 := by rw [← x0, ← x1, ← x2, ← x3, ← x4] at e3; unfold midB at e3; omega
        subst x5
        rw [← x0, ← x1, ← x2] at d2
        obtain ⟨y0, rfl⟩ := World.job_once F.uses S F.opened J d2 (kind_pos own false)
        have hct : t.1.val = ld c' + r := by rw [y0, x3]; unfold ld rk; omega
        have htk : tk W t i = n := by have := turn_tk P.lt.le w8 (.inl ⟨f4, f5⟩); omega
        have hidx : pieces[pieceOf y]? = some g1 := by
          have := List.mk_mem_zipIdx_iff_getElem?.1 hg1
          rw [← this]; congr 1; unfold pieceOf; omega
        obtain rfl : g1 = g := Option.some.inj (hidx.symm.trans hg)
        rw [hct, htk, show 8 + 4 * ((wp t - 8) / 4) + z / 16 = 8 + 4 * (y / 96) + z / 16 by omega, show j % 8 = y % 8 by omega] at H
        exact ⟨v, e1, u, i', H, h6, by rw [h7, show j % 2 = y % 2 by omega]⟩
      obtain ⟨m0, hm0⟩ := List.mem_iff_getElem?.1 hl
      obtain ⟨v, e1, u, i', H, h6, h7⟩ := at_ hm0
      refine ⟨u, i', H, h6, hw, hl, fun m hm => ?_⟩
      obtain ⟨v', e1', u', i'', H', h6', h7'⟩ := at_ hm
      obtain ⟨rfl, rfl⟩ := Here.one_rec (List.mem_of_getElem? hg) (.inl (last_at (List.mem_of_getElem? hg)).ld.2) H H' h6 h6'
      rw [e1']
      exact congrArg some h7'
end Lachesis.MegaMoeEightGpus.Num
