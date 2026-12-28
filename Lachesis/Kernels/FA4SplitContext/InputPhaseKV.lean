import Kernels.FA4SplitContext.InputPhaseCommon
import Kernels.FA4SplitContext.KVExchange
import Kernels.FA4SplitContext.CopyProgressBackOrigin
import Kernels.FA4SplitContext.MatrixProgressRearm
import Kernels.FA4SplitContext.SoftRegion

/-! # K/V exchange and the single return of each query half

An idle block executes the drain but cannot start a K/V fill or release
any input slot. This establishes the active ticket required by the plan. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Window
open Front Flow Prepare Exec Classical
open Corr.Fix (Block)
open Corr.Fix.Overlay
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {B : Block c}
  {x o j k i n m s d : Nat} {e w z : H.E} {r : Record}
variable (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (U : H.Units)

theorem thread (h : Low.Sender H x o e) : ∃ t : S.Thread, t.1.val=1 ∧ t.2.1.val=x := by
  rcases h with ⟨t,_,_,_,_,ht,hx,_⟩|⟨_,t,_,_,_,_,_,_,ht,hx,_⟩ <;> exact ⟨t,ht,hx⟩

private theorem rest : Loader.Bank.Clears (Loader.resting c p f t) := by
  have head := (Loader.Bank.Clears.append.mp
    (Loader.Bank.Clears.head (c:=c) (p:=p) (f:=f) (t:=t) (b:=0))).1
  have rear := Loader.Bank.Plain.arrive (t:=t.2.1.val) (pc:=1358) (n:=49152) (j:=8) (by decide)
  unfold Loader.resting Loader.drain Loader.rearm
  split <;> simp [head,rear]

include F D G R
private theorem active {full : Bool} (post : Low.Sender H x (KV.atWord s full) e) :
    x < c.tickets c.batch := by
  by_contra! high
  cases full with
  | false =>
    change Low.Sender H x (emptyOff s) e at post
    apply Matrix.Progress.Rest.no_matrix F D G R high _ _ _ _ post <;> unfold emptyOff <;> omega
  | true =>
    change Low.Sender H x (fullOff s) e at post
    rcases Loader.regions F D G R (by unfold fullOff;omega) (by unfold fullOff;omega)
        (by unfold fullOff;omega) post with ⟨_,t,i,ht,hx,hw,pay⟩|⟨lo,_⟩
    · obtain ⟨_,P,ok⟩ := Matrix.Progress.Rest.path F D ht hw (high.trans_eq hx.symm)
      obtain ⟨_,_,_,ev,hr,want⟩ := pay.visible
      obtain ⟨_,_,_,get,shape⟩ := Combine.at_point P (ok.seen ev) hr want.noisy
      exact rest _ (List.mem_of_getElem? get) shape want
    unfold fullOff at lo
    omega

include U in
theorem kv {full : Bool} (hs : s<4)
    (send : Low.Sender H x (KV.atWord s full) e) : Valid H e := by
  have live := active F D G R send
  obtain ⟨t,ht,rfl⟩ := thread send
  obtain ⟨B,owner⟩ := Soft.live_block H live
  obtain ⟨l,hx,⟨L⟩⟩ := Loader.runner F D G R ht owner
  obtain ⟨r,_,⟨M⟩⟩ := Matrix.reader F D G R ht owner
  rw [←hx] at send
  exact protocol (KV.exchange L M U s hs) (KV.classified U hs send) send

theorem back (hs : s<2) (send : Low.Sender H x (16+8*s) e) : Valid H e := by
  have live : x < c.tickets c.batch := by
    by_contra! high
    exact Matrix.Progress.Rest.no_matrix F D G R high (by omega) (by omega) (by omega) (by omega) send
  obtain ⟨t,ht,rfl⟩ := thread send
  obtain ⟨B,owner⟩ := Soft.live_block H live
  obtain ⟨r,hx,⟨M⟩⟩ := Matrix.reader F D G R ht owner
  rw [←hx] at send
  refine once F D G R (by unfold Low.slot;omega) send ?_ ?_
  · intro w post
    obtain ⟨_,_,_,unit⟩ := Loader.Progress.Back.sender M hs post
    rw [wv,rv,acc?,unit.event]
    rfl
  refine le_trans (Finset.card_le_one.mpr ?_) (Low.site (16+8*s)).2.2.1
  intro a ha b hb
  exact (Loader.Progress.Back.sender M hs (traffic_iff.mp ha)).unique
    (Loader.Progress.Back.sender M hs (traffic_iff.mp hb))

end Lachesis.FA4SplitContext.Tile.Input.Window
#print axioms Lachesis.FA4SplitContext.Tile.Input.Window.kv
#print axioms Lachesis.FA4SplitContext.Tile.Input.Window.back
