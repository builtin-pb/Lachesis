import Kernels.FA4SplitContext.CorrUnused
import Kernels.FA4SplitContext.CombineForecast
import Kernels.FA4SplitContext.SoftRegion

/-! # A byte of either partial array has at most one writer at any cut
The target fixes the ticket, issuing lane, PC and component. Both
instructions must occur at the same position on the lane's checked
path, including when the last record has only partly issued. -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Flow Prepare Exec Corr.Fix
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread}
  {B : Block c} {q k n v : Nat} {fp : List Location}
  {A : Nat → Nat → Factors} {G : Nat → Final} {z : Nat → Packed} {s : State}

private theorem live_store {w : H.E} (K : Certified H) (ht : t.1.val=1) (warp : t.2.2.val/128=2)
    (ev : H.X.ev w=.own t (t,q) k (.acc ⟨fp,.write .weak v⟩)) :
    ∃ B : Block c, c.owner B.b (256*B.m) B.h B.s=t.2.1.val := by
  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with yes|no
  · exact Soft.live_block H yes
  obtain ⟨_,_,_,_,_,get,_,_,bad⟩ := (K.idle ht warp no).weak_store ev
  exact (bad (standby_free warp (List.mem_of_getElem? get)).free).elim

private theorem position {w : H.E} {l : Loc} (warp : t.2.2.val/128=2)
    {P : Combine.Path H t (B.trace p f t A G z) s n}
    (ok : Combine.Checked P (B.trace p f t A G z).length)
    {name : H.E → Name S.Thread Location}
    (hn : ∀ e, S.prog.evAt H.runs (name e)=some ((H.X.ev e).mapE name))
    (ev : H.X.ev w=.own t (t,q) k (.acc ⟨fp,.write .weak v⟩))
    (hit : H.X.In w (none,l)) :
    ∃ b off len i x, Block.Here P q x ∧ B.Target t.2.2.val b off len x.pc i ∧
      name w=.own t q 0 i ∧ l ∈ arrayBytes c p.ℓ b off len := by
  obtain ⟨_,i,eq,named,at_⟩ := Prog.own_name hn ev
  cases eq
  obtain ⟨r,hr,idx⟩ := Option.bind_eq_some_iff.mp at_
  obtain ⟨j,x,pt,get,shape⟩ := Combine.at_point P (ok.seen ev) hr (by rintro rfl; simp at idx)
  have used : ¬StoreFree x := by
    obtain ⟨row,hs,hi⟩ := Option.bind_eq_some_iff.mp idx
    intro free
    exact free shape _ _ (List.mem_flatten.mpr
      ⟨_,List.mem_of_getElem? hs,List.mem_of_getElem? hi⟩)
  obtain ⟨site,here⟩ := Block.at_store warp pt get used
  obtain ⟨rfl,pad|⟨b,off,len,target,rfl⟩⟩ := site.effect shape idx
  · obtain ⟨_,_,_,_,_,_,_,rfl,_⟩ := pad
    rw [In,W15.shared_fp ev] at hit
    obtain ⟨_,_,impossible⟩ := W15.shared_byte hit
    contradiction
  refine ⟨b,off,len,i,x,here,target,named,?_⟩
  rw [In,fp_own ev,Ev.fp,H.heap_names (i:=1) (by simp [H.launches])
    (fun _ => bytesAt.heap (H.bytes b (target.room H.contract)))] at hit
  simpa using hit

theorem unique (F : Frame H) (K : Certified H) {w d : H.E} {l : Location} {buf : Buffer} {j : Nat}
    (hx : buf ∈ [Buffer.part,.logs]) (hj : j<c.bytes buf)
    (loc : AtByte f.ℓ (c.base buf+j) l)
    (wr : H.X.Writes w) (nw : ¬H.X.IsInit w) (hit : H.X.In w l)
    (wd : H.X.Writes d) (nd : ¬H.X.IsInit d) (atD : H.X.In d l) : w=d := by
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  obtain ⟨t,ht,warp,_,_,_,_,ev⟩ := Corr.Fix.origin F hx hj loc wr nw hit
  obtain ⟨u,hu,warp',_,_,_,_,ev'⟩ := Corr.Fix.origin F hx hj loc wd nd atD
  obtain ⟨_,_,rfl⟩ := loc
  obtain ⟨B,cta⟩ := live_store K ht warp ev
  have cert := K.active ht warp B cta
  unfold Block.itinerary at cert
  obtain ⟨_,P,ok⟩ := cert
  obtain ⟨_,_,_,_,_,here,T,named,mem⟩ := position warp ok hn ev hit
  have same : t=u := by
    obtain ⟨C,cta'⟩ := live_store K hu warp' ev'
    have cert' := K.active hu warp' C cta'
    unfold Block.itinerary at cert'
    obtain ⟨_,Q,ok'⟩ := cert'
    obtain ⟨_,_,_,_,_,_,U,_,mem'⟩ := position warp' ok' hn ev' atD
    obtain ⟨rfl,lo,hi⟩ := H.overlap (T.room H.contract) (U.room H.contract) mem mem'
    obtain ⟨rfl,tid,_⟩ := T.unique H.contract U warp warp' lo hi
    exact Combine.same_thread (ht.trans hu.symm) (cta.symm.trans cta') tid
  subst u
  obtain ⟨_,_,_,_,_,here',U,named',mem'⟩ := position warp ok hn ev' atD
  obtain ⟨rfl,lo,hi⟩ := H.overlap (T.room H.contract) (U.room H.contract) mem mem'
  obtain ⟨_,_,_,_,pc,pair⟩ := T.unique H.contract U warp warp lo hi
  rw [here.only here' pc,pair] at named
  exact inj (named.trans named'.symm)

end Lachesis.FA4SplitContext.Tile.Input
#print axioms Lachesis.FA4SplitContext.Tile.Input.unique
