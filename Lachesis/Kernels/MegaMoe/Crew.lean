import Kernels.MegaMoe.Paired
import Kernels.MegaMoe.World
import Proofs.Kit.Warp.Participants

/-! # A warp's meetings, in an execution

The library counts who has arrived at a meeting (`Proofs/Kit/Warp`), for any text whose other accesses keep off the meetings' words; this one's do, though its blocks are in pairs (`Setup.apart`). -/

namespace Lachesis.MegaMoe
open Front Warp Exec

variable {k : KLaunch} {d : KDecoded} {C : Call} (W : World k d C)

namespace World
theorem later (t : Thread k) : Prog.Later ((k.prog d).env t) ((k.prog d).env t).start (W.runs t) := by
  have := (W.tape t).run (le_refl _)
  rw [List.take_length] at this; exact ⟨_, this⟩

theorem met_counted (c w n : Nat) : W.H.Counted (.meet c w full n) := Warp.meet_counted W.set.apart W.later W.he c w full n

variable {W} {c w n : Nat} {b : W.E} {t : Thread k} {r : Thread k × Nat} {j : Nat} {sm : Strength Rd} {v : Val}

theorem covered : Covered W.runs W.H := fun ha hk hw => W.back ha (.inr ⟨rfl, hk⟩) hw

/-- **Whoever has waited for its warp's meeting has heard each lane's arrival.** -/
theorem all_joined (hb : W.H.ev b = .own t r j (.acc ⟨[.meet c w full n], .read sm (.wait (.reached 32)) v⟩)) (q : Fin 32) :
    ∃ z, W.H.Arrival (.meet c w full n) z ∧ W.H.rf z (.meet c w full n) b ∧ ∃ u : Thread k, (env k d u).lane = q ∧ ∃ a, Joined W.runs W.H (.meet c w full n) u a ∧ (a = z ∨ W.H.co a z) :=
  Warp.lane_joined W.set.apart W.later W.he covered W.ha (by rw [show ((k.prog d).env t).peers full = 32 from W.set.peers t]; exact hb) (by change (env k d t).lanes.testBit _ = true; rw [W.set.lanes t]; revert q; decide) (by revert q; decide)
/-- So of a lane of the warp that one names. -/
theorem has_joined (hb : W.H.ev b = .own t r j (.acc ⟨[.meet c w full n], .read sm (.wait (.reached 32)) v⟩)) {u : Thread k} (hc : (u.1 : Nat) = c) (hw : u.2.val / 32 = w) :
    ∃ z, W.H.Arrival (.meet c w full n) z ∧ W.H.rf z (.meet c w full n) b ∧ ∃ a, Joined W.runs W.H (.meet c w full n) u a ∧ (a = z ∨ W.H.co a z) :=
  Warp.joined W.set.apart W.later W.he covered W.ha (by rw [show ((k.prog d).env t).peers full = 32 from W.set.peers t]; exact hb) hc hw (by generalize ((k.prog d).env u).lane = q; revert q; decide)
/-- And its record has each lane's offer. -/
theorem all_offered {i j' : Nat} {m : Nat} {o : Offer} {ins : Offers} (h : ownAt W.runs t i m j' = some (.meet (.meet c w full n) o ins))
    (hb : W.H.ev b = .own t r j (.acc ⟨[.meet c w full n], .read sm (.wait (.reached 32)) v⟩)) (q : Fin 32) : (ins q).isSome :=
  Warp.instance_full W.set.apart W.later W.met W.he covered W.ha h (by rw [show ((k.prog d).env t).peers full = 32 from W.set.peers t]; exact hb) q (by change (env k d t).lanes.testBit _ = true; rw [W.set.lanes t]; revert q; decide) (by revert q; decide)
end World
end Lachesis.MegaMoe
