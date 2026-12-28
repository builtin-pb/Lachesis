import Kernels.FA4SplitContext.MapChange
import Kernels.FA4SplitContext.InputStartup
import Kernels.FA4SplitContext.RelayVisit
import Kernels.FA4SplitContext.MapFront

/-! # The relay, the sixteen original descriptor words, and their field updates -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Flow Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x : Entry Location}
  {pc i j b n o m u : Nat} {l : Location} {v : Val} {fp : List Location}
  {xs ys : List (Entry Location)}
variable {winner : Fin 32} {k : KLaunch}

theorem relaySetup (H : History c S p f a) (ht : t.1.val=1) :
    Range c p t (Relay.setup c p f t) := by
  simp only [Relay.setup,Relay.opening,Relay.scan,setup,append,cons,nil,
    adjust,p17 H ht,p16 H ht,fetches,rounds,true_and]

theorem relayActive (H : History c S p f a) (ht : t.1.val=1) :
    Range c p t (Relay.active c p f t b) := by
  unfold Relay.active Relay.choices Relay.prior
  split <;> simp only [relaySetup H ht,Relay.stop,append,cons,nil,meeting,p18 H ht,
    test,smem,post,leave,true_and]

theorem old : Loads c p t (inPair pc (paramWord t) b j) := pair (by decide)

theorem seedWrite {D} : Loads c p t (seed pc D b j) := by
  rintro _ _ rfl x h rd
  simp at h
  rcases h with rfl|rfl|rfl|rfl <;> contradiction

theorem mapSetup (H : History c S p f a) (ht : t.1.val=1) :
    Range c p t (Loader.opening c p f t) := by
  unfold Loader.opening loaderStart prepareSlot
  split <;> simp only [append,cons,nil,start,args,prologue,meeting,init,block,adjust,
    copyMap,old,seedWrite,loader_scan,sync,fence,p17 H ht,p16 H ht,fetches,rounds,true_and]

theorem mapStart (H : History c S p f a) (ht : t.1.val=1) :
    Range c p t (Loader.working c p f t b) := by
  unfold Loader.working Loader.choices Loader.prior
  split <;> simp only [append,cons,nil,mapSetup H ht,p17 H ht,p16 H ht,p18 H ht,meeting,true_and]

open Loader

theorem drainEnd : Range c p t (Loader.drain (S.prog.env t) (shared t.2.1.val) winner i j) := by
  unfold Loader.drain Loader.rearm
  split <;> simp only [append,cons,nil,test,meeting,post,leave,true_and]

theorem mapIdle (H : History c S p f a) (ht : t.1.val=1) :
    Range c p t (Loader.resting c p f t) := by
  simp only [Loader.resting,append,cons,mapSetup H ht,p17 H ht,drainEnd,true_and]

theorem mapUpdate {fld} :
    Loads c p t (edit pc (workspace c p.ℓ t.2.1.val 0 128) c k b fld) := by
  rintro _ _ ⟨_,_,rfl,_⟩ x h _
  simp at h
  subst x
  exact .mapEdit

theorem commit : Loads c p t (mark pc (.commitGroup true)) := by
  rintro _ _ rfl x h _; simp at h

theorem drained : Loads c p t (mark pc (.asyncWait (.groupRead 0))) := by
  rintro _ _ rfl x h _; simp at h

theorem update : Range c p t (changed (S.prog.env t) winner
    (workspace c p.ℓ t.2.1.val 0 128) c k b j) := by
  unfold changed Loader.group
  split_ifs <;> simp only [replacements,append,cons,nil,meeting,sync,
    mapUpdate,commit,drained,fence,true_and]

end Lachesis.FA4SplitContext.Tile.Input
