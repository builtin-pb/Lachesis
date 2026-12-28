import Kernels.FA4SplitContext.InputHealthSteps

/-! # Accepted relay and loader actions, isolating transfers via a map -/
namespace Lachesis.FA4SplitContext.Tile.Input.Health
open Front Flow Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x : Entry Location}
  {e : Env Reg Location} {pc i j b n o m u : Nat} {l : Location} {v : Val} {fp : List Location}
  {xs ys : List (Entry Location)}
variable {winner : Fin 32} {k : KLaunch}

theorem relaySetup : Checked t (Relay.setup c p f t) := by
  simp only [Relay.setup,Relay.opening,Relay.scan,setup,append,cons,nil,
    adjust,read,fetches,rounds,true_and]

theorem relayActive : Checked t (Relay.active c p f t b) := by
  unfold Relay.active Relay.choices Relay.prior
  split <;> simp only [relaySetup,Relay.stop,append,cons,nil,meeting,read,
    test,post,leave,true_and]

theorem seedWrite {D} : Good t (seed pc D b j) := by
  rintro _ _ rfl _
  exact .inl (by simp)

theorem mapSetup : Checked t (Loader.opening c p f t) := by
  unfold Loader.opening loaderStart prepareSlot
  split <;> simp only [append,cons,nil,start,args,prologue,meeting,init,block,adjust,
    copyMap,inPair,two,seedWrite,loader_scan,sync,fence,read,fetches,rounds,true_and]

theorem mapStart : Checked t (Loader.working c p f t b) := by
  unfold Loader.working Loader.choices Loader.prior
  split <;> simp only [append,cons,nil,mapSetup,read,meeting,true_and]

open Loader Strip
variable {fk : KLaunch} {h top y r z : Nat}

theorem drainEnd : Checked t (Loader.drain e (shared t.2.1.val) winner i j) := by
  unfold Loader.drain Loader.rearm
  split <;> simp only [append,cons,nil,test,meeting,post,leave,true_and]

theorem mapIdle : Checked t (Loader.resting c p f t) := by
  simp only [Loader.resting,append,cons,mapSetup,read,drainEnd,true_and]

theorem mapUpdate {fld} : Good t (edit pc fp c k b fld) := by
  rintro _ _ ⟨_,_,rfl,_⟩ _
  exact .inl (by simp)

theorem commit : Good t (mark pc (.commitGroup true)) := by
  rintro _ _ rfl _
  exact .inl (by simp)

theorem drained : Good t (mark pc (.asyncWait (.groupRead 0))) := by
  rintro _ _ rfl _
  exact .inl (by simp)

theorem update : Checked t (changed e winner fp c k b j) := by
  unfold changed Loader.group
  split_ifs <;> simp only [replacements,append,cons,nil,meeting,sync,
    mapUpdate,commit,drained,fence,true_and]

theorem directIssue {buf} : Good t (direct pc c k i buf n j y h o u) := by
  rintro _ _ ⟨_,_,rfl⟩ _
  exact .inl (by simp [tileRec])

variable (hw : t.2.2.val/32=14)
include hw in
theorem indirectIssue : Good t (indirect pc c k fk i n j y h o u) := by
  rintro _ r ⟨_,_,unit,⟨_,eq,_⟩,_⟩ _
  exact .inr ⟨hw,by rw [eq];rfl,by simp [unit]⟩

theorem send (ok : Good t x) : Checked t (byWinner e winner pc x) := by
  unfold byWinner
  split <;> simp only [cons,nil,meeting,ok,true_and]

include hw in
theorem loops : Checked t (moreKeys c k fk e winner i b h top n j r) := by
  induction n generalizing j r with
  | zero => exact nil
  | succ n ih =>
    simp only [moreKeys,issuePair,beginKV,Loader.keys,values,append,cons,test,ih,
      send directIssue,send (indirectIssue hw),send post,directIssue,indirectIssue hw,post,true_and]

include hw in
theorem transfer : Checked t (Loader.copies e winner c k fk i b j h y r z) := by
  have acq : Checked t (acquireAt c i b y) := by
    unfold acquireAt
    split <;> simp only [cons,nil,fence,true_and]
  simp only [Loader.copies,beginKV,beginQ,Loader.keys,Loader.queries,values,append,cons,test,
    send directIssue,send (indirectIssue hw),send post,directIssue,indirectIssue hw,post,acq,loops hw,true_and]

theorem finish : Checked t (Loader.finish c e winner t.2.1.val j) := by
  simp only [Loader.finish,append,cons,test,send post,post,four,drainEnd,true_and]

include hw in
theorem loaderActive : Checked t (Loader.active c p f t b) := by
  simp only [Loader.active,loadTile,Loader.offsets,Loader.segment,append,cons,nil,mapStart,
    read,update,transfer hw,finish,true_and]

end Lachesis.FA4SplitContext.Tile.Input.Health

#print axioms Lachesis.FA4SplitContext.Tile.Input.Health.loaderActive
