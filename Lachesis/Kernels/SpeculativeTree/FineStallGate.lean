import Kernels.SpeculativeTree.FineStallSchedule
import Kernels.SpeculativeTree.ChunkRoute

/-! # A stalled path needs agreement only through the last observed meeting

The warp offer can be at the cut. In particular, an absent shuffle
source would cause a failure after the warp wait. The offer still
agrees in number, mask, site and value. -/

namespace Lachesis.SpeculativeTree.Stall
open Front Warp
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread}

structure Tracked (H : History S programs n calls) (t : S.Thread) (cut : Nat) : Prop where
  finish : ∀ e i, H.X.ev e = .own t (t,i) 0 .exit → i < cut
  before : ∀ e i l o a, H.X.ev e = .own t (t,i) 0 (.meet l o a) → i ≤ cut
  bar : ∀ e i l o a, H.X.ev e = .own t (t,i) 0 (.meet l o a) → H.barAt t i → i < cut

theorem Tracked.boundary {g : Meet.Gate H t} {sites : Meet.Sites}
    (ok : Tracked H t g.cut)
    (hs : Meet.Gate.Scheduled sites (fun _ => True) g)
    {last : Nat} (dead : Exited (S.prog.env t) (g.state last)) (le : g.cut ≤ last)
    (e i l o a) (he : H.X.ev e = .own t (t,i) 0 (.meet l o a)) :
    i ≤ g.cut ∧ i < last ∧ (∃ a', MeetR (g.recd i) l o a') ∧ (H.barAt t i → i < g.cut) := by
  have hi := ok.before e i l o a he
  obtain ⟨j,k,tag,h⟩ := H.own he
  obtain rfl : i = j := (Prod.mk.inj tag).2
  refine ⟨hi,?_,?_,ok.bar e i l o a he⟩
  · rcases hi.eq_or_lt with rfl|lt
    · apply le.eq_or_lt.resolve_left
      intro eq
      obtain ⟨_,hr,_⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨z,hz⟩ := g.suffix
      rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hr).1] at hz
      obtain ⟨_,step,_⟩ := hz
      rw [← eq] at dead
      rcases step with hv|hf
      · exact dead.no_valid _ _ hv
      exact hf.noStep.1 dead
    exact lt.trans_le le
  rcases hi.eq_or_lt with rfl|lt
  · obtain ⟨r,hr,hit⟩ := Option.bind_eq_some_iff.mp h
    exact (Meet.boundary hs trivial hr (l:=l) (o:=o) (ins:=a) ⟨0,k,hit⟩).2.2.2.2
  rw [ownAt,g.agree i lt] at h
  exact ⟨a,0,k,h⟩

end Lachesis.SpeculativeTree.Stall
