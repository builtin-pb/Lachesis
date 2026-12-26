import Kernels.MegaMoeEightGpus.OutAddr
import Kernels.MegaMoeEightGpus.OutCopyT
import Kernels.MegaMoeEightGpus.EpiS
import Kernels.MegaMoeEightGpus.OwnRow2

/-!
# What the last loop's lines record

At 5892 and 6047 a lane copies 7,168 bytes, half a row of one copy's results, into the slot of the round that they are for; at 5893 and 6048 it arrives for that round; at 6060 all lanes wait for their round's copy; then each loads its 112 numbers of it. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Iv Epi

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem run_shared (W : World k C) {t : Thread k} {x z : Nat} (hx : x + z ≤ smBytes) {ls : List Loc} (h : (List.range z).mapM (fun j => (env k t).locate .cluster 1 (adr t.1 x + j)) = some ls) : ls = piece k t.1 x z := by
  have hsm : smBytes = 229764 := rfl
  obtain ⟨hlen, hget⟩ := Front.mapM_getElem? h
  rw [List.length_range] at hlen
  refine List.ext_getElem? fun j => ?_
  unfold piece
  rw [List.getElem?_map]
  by_cases hj : j < z
  · have h1 := hget j
    rw [List.getElem?_range hj, Option.bind_some, List.getElem?_eq_getElem (by omega), adr_add] at h1
    obtain ⟨c', o, e1, -, e2, e3, e4⟩ := W.set.both_inv t h1
    have : c' = t.1 ∧ o = x + j := by rw [adr_def, adr_def] at e3; unfold ld at e1; omega
    rw [List.getElem?_range hj, Option.map_some, List.getElem?_eq_getElem (by omega), e4, this.1, this.2]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [List.length_range]; omega)]; rfl

namespace World
/-- **What a copy records.** -/
theorem tail_rec {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 5892 ∨ W.pc t i = 6047) (hv : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1))) :
    ∃ u0 u1, (W.runs t)[i] = ⟨[[.issue .bulkMb]], [[⟨bufRun k k.r (resultAt (copyAt W t i) (W.ρ t i 164000 / 2) (7168 * (W.ρ t i 164000 % 2))) 7168, .read .weak (.feed .src) u0⟩, ⟨piece k t.1 (lastAt (wp t) (bringL W t i % 2)) 7168, .copy 0⟩] ++ (some (Access.signal (mb k t.1 (lastMb (wp t) (bringL W t i % 2))) (.mb 0 (-(7168 : Nat))) u1)).toList]⟩ := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hw8 := W.tail_warp hi.le hp (by omega)
  have hw := W.wp_lt t
  have hs : bringL W t i % 2 < 2 := Nat.mod_lt _ (by decide)
  have ok := lastMb_ok hw hw8 hs
  have ok' := lastAt_ok hw hw8 hs
  have hsm : smBytes = 229764 := rfl
  obtain ⟨dst, src, n, q, hl, v3, v4⟩ : ∃ dst src n q, line (W.pc t i) = (none, .cpBulk .cluster (.sp .global) dst src (.bytes n) (some q) none false) ∧ (W.st t i).val (env k t) dst = some (sa (rk t) (lastAt (wp t) (bringL W t i % 2))) ∧ (W.st t i).val (env k t) q = some (sa (rk t) (lastMb (wp t) (bringL W t i % 2))) := by
    obtain ⟨⟨d1, s1, n1, q1, l1, a1, b1⟩, d2, s2, n2, q2, l2, a2, b2⟩ := last_in
    rcases hpc with h | h
    · refine ⟨d1, s1, n1, q1, (congrArg line h).trans l1, ?_, ?_⟩
      · have := val hi hp h (by decide) _ _ a1 (fun h => by simp only [h _ (.head _)]); rwa [slot_in hi.le hp (by omega)] at this
      · have := val hi hp h (by decide) _ _ b1 (fun h => by simp only [h _ (.head _)]); rwa [slot_in hi.le hp (by omega)] at this
    · refine ⟨d2, s2, n2, q2, (congrArg line h).trans l2, ?_, ?_⟩
      · have := val hi hp h (by decide) _ _ a2 (fun h => by simp only [h _ (.head _)]); rwa [show flip1 (W.ρ t i 165392) = _ from slot_next hi.le hp (by omega)] at this
      · have := val hi hp h (by decide) _ _ b2 (fun h => by simp only [h _ (.head _)]); rwa [show flip1 (W.ρ t i 165392) = _ from slot_next hi.le hp (by omega)] at this
  obtain ⟨⟨x, hx, v2⟩, v1⟩ := tail_from hi hp hpc hl
  cases hx
  obtain ⟨-, -, hh, -⟩ := half_is hi.le hp (by omega)
  obtain ⟨-, -, -, -, hR⟩ := out_room W
  have h6 : copyAt W t i ≤ 6 := by rcases copyAt_is hi.le hp hpc with ⟨-, h⟩ | ⟨-, h, -⟩ <;> omega
  obtain ⟨z, hz⟩ : ∃ z, z = 7168 := ⟨_, rfl⟩
  rw [← hz] at v2 ⊢
  obtain ⟨ls, ld, u0, u1, a4, a5, a7⟩ := N.rec_bytes_mb hl hv v2 (by omega) v3 v1 v4 (mb_own' W t ok.1 ok.2.1)
  have e2 : ld = piece k t.1 (lastAt (wp t) (bringL W t i % 2)) z := run_shared W (t := t) (by omega) (by rw [sa_adr] at a5; exact a5)
  refine ⟨u0, u1, ?_⟩
  rw [a7, e2, run_buf W W.set.gpu (by unfold resultAt At.size; omega) a4]
  subst hz; rfl

/-- **The events of a copy**: its issue, its reading of the results, its writing of them into the round's slot, its signal. -/
theorem tail_events {t : Thread k} {i j : Nat} {e0 : W.E} {y : Ev Loc} (hpc : W.pc t i = 5892 ∨ W.pc t i = 6047) (he : W.H.ev e0 = .own t (t, i) j y) (hv : Valid (env k t) (W.st t i) ((W.runs t)[i]'(ev_lt he)) (W.st t (i + 1))) :
    j = 0 ∧ y = .issue .bulkMb ∧ (∀ {e : W.E} {j' : Nat} {y' : Ev Loc}, W.H.ev e = .own t (t, i) j' y' → e = e0) ∧ ∃ (r w : W.E) (u0 u1 : Val), W.H.ev r = .unit e0 ⟨bufRun k k.r (resultAt (copyAt W t i) (W.ρ t i 164000 / 2) (7168 * (W.ρ t i 164000 % 2))) 7168, .read .weak (.feed .src) u0⟩ ∧
      W.H.ev w = .unit e0 ⟨piece k t.1 (lastAt (wp t) (bringL W t i % 2)) 7168, .copy r⟩ ∧ (∀ {e : W.E} {b : Access Loc W.E .unit}, W.H.ev e = .unit e0 b → e = r ∨ e = w ∨ b = .signal (mb k t.1 (lastMb (wp t) (bringL W t i % 2))) (.mb 0 (-(7168 : Nat))) u1) ∧
      ∀ {e e' : W.E} {v v' : Val}, W.H.ev e = .unit e0 (.signal (mb k t.1 (lastMb (wp t) (bringL W t i % 2))) (.mb 0 (-(7168 : Nat))) v) → W.H.ev e' = .unit e0 (.signal (mb k t.1 (lastMb (wp t) (bringL W t i % 2))) (.mb 0 (-(7168 : Nat))) v') → e = e' := by
  have hi := ev_lt he
  obtain ⟨u0, u1, a7⟩ := tail_rec hi (past_of he) hpc hv
  obtain ⟨b1, b2, b0, ⟨r, w, b', b3, b4, rfl, b5⟩, b6⟩ := bytes_events ((List.getElem?_eq_getElem hi).trans (congrArg some a7)) (m := mb k t.1 (lastMb (wp t) (bringL W t i % 2))) (u1 := u1) (fun a ha => by cases ha; rfl) he
  exact ⟨b1, b2, b0, r, w, u0, u1, b3, b4, fun {e b} h => (b5 h).imp id (Or.imp id And.right), b6⟩
end World
end Lachesis.MegaMoeEightGpus
