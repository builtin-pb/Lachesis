import Kernels.FA4SplitContext.InputStartup

/-! # Reads made by score and probability lanes, including an incomplete block -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Flow Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x : Entry Location}
  {pc i j b n o m u : Nat} {l : Location} {v : Val} {fp : List Location}
  {xs ys : List (Entry Location)}
open Soft
open Corr.Fix (Block)
variable {B : Block c} {D : Transcript}

theorem two {n' w z} :
    Loads c p t (twins pc (shared t.2.1.val i n) (shared t.2.1.val j n') w z) := by
  rintro _ _ ⟨_,_,rfl⟩ x h _
  simp at h
  rcases h with rfl|rfl <;> exact .sharedWord

theorem softScan (H : History c S p f a) (ht : t.1.val=1) :
    Range c p t (initialScan c p f t) := by
  simp only [initialScan,Soft.scan,append,cons,setup,p17 H ht,p16 H ht,fetches,rounds,
    adjust,named,true_and]

theorem softStart (H : History c S p f a) (ht : t.1.val=1) :
    Range c p t (priorBlock p f t B) := by
  have := B.hb
  unfold priorBlock Soft.choices Soft.prior Soft.prefixes
  split <;> simp only [append,cons,nil,softScan H ht,p18 H ht,p12 H ht,meeting,
    keys B.hb.le,keys B.hb,true_and]

theorem softStores : Range c p t (stores f t D j pc) := by
  have put {pc k} : Loads c p t (Soft.place t D j pc k) := by
    rintro m r ⟨_,_,shape⟩
    exact tc shape
  simp only [Soft.stores,Soft.give]
  split <;> simp only [append,cons,nil,tcDone,put,fence,meeting,sync,event,post,true_and,and_true]

theorem softMore : Range c p t (more f t D i u j n) := by
  induction n generalizing j with
  | zero => exact nil
  | succ n ih =>
    simp only [more,moreBlock,again,retrieve,tcRead,Soft.correction,arrive64,
      append,cons,nil,ih,tc,scalar,fence,named,softStores,readFlag,event,test,true_and]

theorem softIdle (H : History c S p f a) (ht : t.1.val=1) :
    Range c p t (standby c p f t) := by
  simp only [standby,closing,event,append,cons,nil,softScan H ht,test,named,leave,true_and,and_true]

theorem softTrace (H : History c S p f a) (ht : t.1.val=1) :
    Range c p t (Soft.trace p f t B D) := by
  simp only [Soft.trace,blocks,openBlock,Soft.ready,retrieve,tcRead,arrive64,report,pickup,closing,
    append,cons,nil,softStart H ht,softMore,softStores,readFlag,event,test,post,tc,two,
    scalar,named,fence,leave,true_and,and_true]

end Lachesis.FA4SplitContext.Tile.Input
