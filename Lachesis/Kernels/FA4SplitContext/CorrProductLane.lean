import Kernels.FA4SplitContext.CorrCellOrder
import Kernels.FA4SplitContext.CorrEgress
import Kernels.FA4SplitContext.CorrApplied

/-! # Complete correction trace, indexed by the original path
The prefix certificate records positions in the proposed script. At
exit those same positions name the actions of the complete trace. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {t : S.Thread}
  {i j k d u : Nat} {w r z : H.E}

structure Lane (H : History c S p f a) (B : Block c) (t : S.Thread) where
  launch : t.1.val=1
  warp : t.2.2.val/128=2
  owner : c.owner B.b (256*B.m) B.h B.s=t.2.1.val
  units : H.Units
  present : H.Present t
  state : State
  path : Combine.Path H t (itinerary H B t) state B.fuel
  checked : Combine.Checked path (itinerary H B t).length
  along : Along 0 (itinerary H B t) (H.runs t)
  point : ∀ {j x}, (itinerary H B t)[j]?=some x → Combine.Point path (along.pos j) j

private theorem carry {L} {xs ys : List (Entry L)} {rs ss : List (StepOut L)}
    (A : Along 0 xs rs) (same : ys=xs) (trace : ss=rs) :
    ∃ Q : Along 0 ys ss, Q.pos=A.pos := by
  subst ys ss
  exact ⟨A,rfl⟩

theorem completed (C : Certified H) (U : H.Units) (ht : t.1.val=1)
    (hw : t.2.2.val/128=2) (owner : c.owner B.b (256*B.m) B.h B.s=t.2.1.val)
    (exit : ∃ q k e, H.X.ev e = .own t q k .exit) : Nonempty (Lane H B t) := by
  obtain ⟨st,P,ok⟩ := C.active ht hw B owner
  obtain ⟨_,_,_,ev⟩ := exit
  obtain ⟨vis,end_⟩ := H.exit_last ev
  have ended := end_ (ok.issued vis).2.1.issues
  rcases (ok.issued vis).2.2 with ⟨r,y,v⟩|⟨done,_⟩
  · exact (Exited.stuck ended r y v).elim
  have full : itinerary H B t=P.done := P.script_eq.trans (by rw [done,List.append_nil])
  obtain ⟨Q,eq⟩ := carry P.along full (ss:=H.runs t)
    (P.steps_eq.trans (by rw [ok.clear vis,List.append_nil]))
  refine ⟨⟨ht,hw,owner,U,vis,st,P,ok,Q,?_⟩⟩
  intro j x get
  rw [full] at get
  exact .inl ⟨(List.getElem?_eq_some_iff.mp get).1,congrFun eq j⟩

variable (L : Lane H B t)

def sweeping (H : History c S p f a) (B : Block c) (t : S.Thread) (u j : Nat) :=
  (factors H B t (turns c B.b B.s-(j+1)) u).mask u ≠ 0

inductive Transfer (L : Lane H B t) (u d : Nat) : Nat → Bool → H.E → Prop where
  | load {j i z e} (hj : j<turns c B.b B.s) (run : sweeping H B t u j)
      (pos : Combine.Point L.path i (sliceAt H B t j u (d/16)))
      (ev : H.X.ev z=.own t (t,i) 0 (.issue .tcLd))
      (unit : H.X.ev e=.unit z ⟨[cell t u d],.read .weak (.feed .tmem)
        (.num ((factors H B t (turns c B.b B.s-(j+1)) u).previous (d/16) (d%16)))⟩) :
      Transfer L u d j false e
  | store {j i z e} (hj : j<turns c B.b B.s) (run : sweeping H B t u j)
      (pos : Combine.Point L.path i (sliceAt H B t j u (d/16)+1))
      (ev : H.X.ev z=.own t (t,i) 0 (.issue .tcSt))
      (unit : H.X.ev e=.unit z ⟨[cell t u d],.write .weak (written H B t j u d)⟩) :
      Transfer L u d j true e
  | last {i z e} (pos : Combine.Point L.path i (finalAt H B t u (d/8)))
      (ev : H.X.ev z=.own t (t,i) 0 (.issue .tcLd))
      (unit : H.X.ev e=.unit z ⟨[cell t u d],.read .weak (.feed .tmem)
        (.num ((finals H B t u).accum (d/8) (d%8)))⟩) :
      Transfer L u d (turns c B.b B.s) false e

theorem Lane.transfers (hu : u<2) (hd : d<128) (hj : j<turns c B.b B.s)
    (run : sweeping H B t u j) :
    ∃ r w, Transfer L u d j false r ∧ Transfer L u d j true w := by
  obtain ⟨i,r,k,w,read,load,store,save⟩ := rescale_events L.along L.present L.units
    L.warp hj hu hd run
  obtain ⟨a,b⟩ := slice_get H B t hj hu (g:=d/16) (by omega) run
  exact ⟨r,w,.load hj run (L.point a) read load,.store hj run (L.point b) store save⟩

theorem Lane.last (hu : u<2) (hd : d<128) :
    ∃ r, Transfer L u d (turns c B.b B.s) false r := by
  obtain ⟨i,r,ev,unit⟩ := final_read L.along L.present L.units hu hd
  exact ⟨r,.last (L.point (final_get H B t hu (g:=d/8) (by omega))) ev unit⟩

include L in
theorem Lane.fits (hu : u<2) (hd : d<128) (hj : j<turns c B.b B.s)
    (run : sweeping H B t u j) : written H B t j u d<2^32 := by
  have hg : d/16<8 := by omega
  let F := factors H B t (turns c B.b B.s-(j+1)) u
  obtain ⟨_,store⟩ := slice_get H B t hj hu hg run
  obtain ⟨s,hs,shape,_⟩ := L.along.visit store
  have name := L.along.record (fun _ h => trace_active L.warp h) store hs
  rw [written,name]
  exact FA4Causal.V.G_lt (performed shape (by simp [rowCells]) (d:=d%16) (by omega)
    (F.small _ (S.prog.env t).lane.isLt) (F.fit _ hg _ (by omega)))

end Lachesis.FA4SplitContext.Corr.Fix.Block
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.Lane.transfers
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.Lane.fits
