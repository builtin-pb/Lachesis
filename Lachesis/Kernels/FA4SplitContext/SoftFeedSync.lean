import Kernels.FA4SplitContext.SoftFeedWord
import Kernels.FA4SplitContext.CorrLowScope

/-! # Both directions of the score and probability exchange synchronize

An acquired generation observes every contributor from each earlier
generation. The unit's cluster release and the ordinary CTA releases
have the same CTA as the waiter and use the same shared word. -/
namespace Lachesis.FA4SplitContext.Soft.Feed
open Front Flow Exec Tile Ring2
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {x u j n d : Nat} {w : Port} {e q : H.E}

theorem Offer.release (h : Offer H x u j d e w) : H.X.rel e := by
  cases h with
  | commit _ sent =>
    obtain ⟨_,_,_,_,_,_,_,A⟩ := sent
    rw [rel,acc?,A.event]; rfl
  | low _ _ sent | corrected _ _ sent | high _ _ _ sent =>
    obtain ⟨_,_,_,A⟩ := sent
    rw [rel,acc?,A.event]; rfl

theorem Take.acquire (h : Take H x u n q w) : H.X.acq q := by
  cases h with
  | soft _ _ heard =>
    obtain ⟨_,_,_,A⟩ := heard
    rw [acq,acc?,A.event]; rfl
  | matrix _ _ got =>
    obtain ⟨_,_,_,_,_,A⟩ := got
    rw [acq,acc?,A.event]; rfl

theorem carried (F : Frame H) (hu : u<2) (law : (plan H x u).Rules H.X)
    (offer : Offer H x u j d e w) (wait : Take H x u n q w) (earlier : j<n) :
    H.X.Sync e q := by
  have seen := ((law.good H.ok q).wait (w:=w) (m:=n) wait).reached
  obtain ⟨e',arrival,_,edge⟩ := seen j earlier d (law.bounds offer)
  have eq : e'=e := law.unique arrival offer
  subst e'
  have ok : Low.slot (w.base+8*u) := by
    cases w <;> simp only [Low.slot,Port.base] <;> omega
  let l := (some 1,Loc.byte "__dynamic_shmem__0" (some (x,none)) (w.base+8*u))
  have mem : l ∈ shared x (w.base+8*u) 8 :=
    List.mem_map.mpr ⟨0,by simp,rfl⟩
  obtain ⟨fe,re,oe⟩ := offer.uses
  obtain ⟨fq,rq,oq⟩ := wait.uses
  have he : H.X.In e l := by rw [In,fe]; exact mem
  have hq : H.X.In q l := by rw [In,fq]; exact mem
  obtain ⟨_,z,fresh,_⟩ := Low.read F (Tile.barriers F) ok re (.inl oe) mem he
  obtain ⟨se,pe,ce⟩ := Low.local_scope F ok re oe he
  obtain ⟨sq,pq,cq⟩ := Low.local_scope F ok rq oq hq
  have cta := ce.trans cq.symm
  have ez : H.X.SameFp e z := fun _ => by rw [In,In,fe,fresh.fp]; rfl
  have qz : H.X.SameFp q z := fun _ => by rw [In,In,fq,fresh.fp]; rfl
  refine (edge ?_).2 offer.release wait.acquire
  exact ⟨.inr ⟨.of_cta cta se,.of_cta cta.symm sq⟩,pe.trans pq.symm,
    fun _ _ => ⟨fun l => (ez l).trans (qz l).symm,
      .inl ((fresh.address ez re.not_init).trans (fresh.address qz rq.not_init).symm)⟩⟩

end Lachesis.FA4SplitContext.Soft.Feed
#print axioms Lachesis.FA4SplitContext.Soft.Feed.carried
