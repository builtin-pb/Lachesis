import Kernels.FA4SplitContext.MatrixLifetimeTrace
import Kernels.FA4SplitContext.MatrixLifetimeIndices

/-! # From the granting warp through both named phases

The first rendezvous precedes a thread-sync after-fence. The last
rendezvous follows the fence that completes each lane's transfers.
-/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Exec Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {s z : State} {r : Record}
  {x i j k m n q pc row col : Nat} {o : Offer} {ins : Offers}
  {e w d : H.E} {y : Ev Location}

namespace Seat
variable {b : Access Location H.E .unit}

theorem unit_granted
    (F : Frame H) (E : W15.Election H) (U : H.Units)
    (ev : H.X.ev e = .unit d b) (mem : H.X.In e (some 1,.cell x row col)) :
    ∃ w, GiftAt H x w ∧ H.X.BaseCause w e := by
  obtain ⟨t,i,r,y,ht,issue,hr,raw,_⟩ := recover ev mem
  obtain ⟨s,z,pos,next⟩ := trace F E U ht issue hr raw.noisy
  obtain ⟨⟨cta,_,_⟩,⟨active,what⟩,plain⟩ := raw.action H ht pos.gate.body next
  subst x
  have tc : H.X.tcgen05 d = true := by
    rcases what with ⟨rfl,_⟩|⟨a,p,ws,rfl,_⟩
    · rw [tcgen05,issue]
      cases b.op.writes <;> rfl
    rw [tcgen05,issue]; rfl
  obtain ⟨j,ji,k,kj,hit,fence⟩ := pos.start active
  have fenceSeen := H.visible_before issue ji fence
  obtain ⟨a,fz⟩ := fenceSeen (k:=0) (j:=0) rfl
  obtain ⟨_,_,_,record,_,_⟩ := id hit
  have prior := H.visible_before issue (kj.trans ji) record
  obtain ⟨_,start⟩ := prior (k:=0) (j:=0) rfl
  have site := Gate.located F ht start hit
  obtain ⟨_,_,ha,hq⟩ := site.raw rfl
  obtain ⟨_,arr⟩ := H.earlier issue (.inl (kj.trans ji)) ha
  obtain ⟨q,wait⟩ := H.earlier issue (.inl (kj.trans ji)) hq
  obtain ⟨u,l,g,_,_,grant,ca,_⟩ := published_before F site arr wait
  obtain ⟨v,given⟩ := grant.given
  refine ⟨g,⟨u,grant.launch,grant.cta,grant.leader,l,_,_,given⟩,?_⟩
  have path : H.X.BasePath q d := path_after fz (H.po wait fz (.inl kj)) (H.po fz issue (.inl ji))
    tc (by rw [Exec.allocator,tcgen05,acc?,wait]; rfl)
  exact ca.path (path.trans (IssueEdge.base
    ⟨by rw [obj,acc?,ev]; exact plain,by rw [issueOf,ev]⟩))

theorem GiftAt.before (gift : GiftAt H x w)
    (F : Frame H) (E : W15.Election H) (U : H.Units)
    (ev : H.X.ev e = .unit d b) (mem : H.X.In e (some 1,.cell x row col)) :
    H.X.BaseCause w e := by
  obtain ⟨_,grant,ca⟩ := unit_granted F E U ev mem
  rwa [GiftAt.unique F E gift grant]

theorem DropAt.after (released : DropAt H x w) (F : Frame H) (E : W15.Election H)
    (ht : t.1.val = 1) (hx : t.2.1.val = x) (lane : t.2.2.val < 416)
    (path : ∀ ⦃j a v⦄, Gate.At H x t 1 j →
      H.X.ev a = .own t (t,j) 2 (Gate.inc x v) → H.X.ReportedTo e a) :
    H.X.BaseCause e w := by
 
  obtain ⟨u,hu,ux,uid,i,v,ev⟩ := released
  rw [←ux] at path hx
  obtain ⟨B⟩ := book F E hu (by omega)
  obtain ⟨_,_,eq,raw⟩ := H.own ev
  cases eq
  obtain ⟨pt,_⟩ := drop_index F B ev raw
  obtain ⟨lt,_,hr,shape,ok⟩ := pt.prior (by omega) B.gate_get
  obtain ⟨s,d,pc,_,rfl⟩ := named_done shape ok
  have hit : Gate.Hit H u (B.path.along.pos (B.rest.length+1)) 1 :=
    ⟨s,d,true,hr,by rw [pc]; rfl,fun _ => rfl⟩
  have vis := H.visible_before ev lt hr
  obtain ⟨_,first⟩ := vis (k:=0) (j:=0) rfl
  have site := Gate.located F hu first hit
  obtain ⟨_,arr⟩ := vis (k:=2) (j:=0)
    (x:=Gate.inc u.2.1.val (d.own 2)) (by rw [Gate.inc,←site.word];rfl)
  obtain ⟨q,wait⟩ := vis (k:=3) (j:=0)
    (x:=Gate.checkPhase u.2.1.val (d.own 2) (d.own 3)) (by rw [Gate.checkPhase,←site.word];rfl)
  obtain ⟨_,a,_,here,at_,_,sync⟩ := Gate.joined F site arr wait ht hx lane
  have through := (path here at_).trans
    (sync.base (not_restrictedFence_acc at_) (not_restrictedFence_acc wait))
  exact through.po_acc (H.po wait ev (.inl lt)) (.inl (by rw [tcgen05,wait];rfl)) ev

end Seat
end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Seat.GiftAt.before
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Seat.DropAt.after
