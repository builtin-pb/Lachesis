import Kernels.SpeculativeTree.ChunkAligned
import Kernels.SpeculativeTree.FinePhaseRoute

/-! # Rendezvous checks for a path with phase-dependent reads

A complete route ends at the end of the code. If the actual stream
has another record at the cut then the cut precedes that end, so the
phase offering a continuation also supplies its boundary test. -/
namespace Lachesis.SpeculativeTree.History.Route
open Front
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
    {H : History S programs n calls} {t : S.Thread}
    {j m : Nat} {allow : Nat → Record → Prop} {xs : List (Nat × Record)}
    (Q : H.Route t j allow)
    (w : Q.toTrack.Walk 0 j (S.prog.env t).code.length m [] xs)

include w in
theorem short_lt (h : Q.cut < (H.runs t).length) : Q.cut < j := by
  apply Q.before.eq_or_lt.resolve_left
  intro eq
  obtain ⟨_,hz⟩ := Q.suffix
  rw [List.drop_eq_getElem_cons h] at hz
  obtain ⟨_,step,_⟩ := hz
  have gone : Exited (S.prog.env t) (Q.state Q.cut) := by
    rw [eq,Exited,w.here.pc,List.getElem?_eq_none (by omega)]
  rcases step with hv|hf
  · exact gone.no_valid _ _ hv
  · exact hf.noStep.1 gone

def gate : Meet.Gate H t :=
  ⟨Q.toTrack,Q.cut,Q.le,Q.agree,Q.running,Q.suffix,
    fun r hr => Q.boundary (Q.short_lt w (List.getElem?_eq_some_iff.mp hr).1) r hr⟩

theorem scheduled {sites : Meet.Sites}
    (h : ∀ i < j, Meet.Regular (S:=S) sites t (Q.recd i)) (cap : Nat → Prop) :
    Meet.Gate.Scheduled sites cap (Q.gate w) := by
  intro i live hi _
  apply h
  rcases (hi.trans Q.before).lt_or_eq with l|rfl
  · exact l
  apply False.elim
  apply live
  change Exited (S.prog.env t) (Q.state _)
  rw [Exited,w.here.pc,List.getElem?_eq_none (by omega)]

end Lachesis.SpeculativeTree.History.Route
