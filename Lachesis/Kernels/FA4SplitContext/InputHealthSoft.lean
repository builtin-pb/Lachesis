import Kernels.FA4SplitContext.InputHealthSteps

/-! # Accepted actions of the softmax groups -/
namespace Lachesis.FA4SplitContext.Tile.Input.Health
open Front Flow Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x : Entry Location}
  {e : Env Reg Location} {pc i j b n o m u : Nat} {l : Location} {v : Val} {fp : List Location}
  {xs ys : List (Entry Location)}
open Soft
open Corr.Fix (Block)
variable {B : Block c} {D : Transcript}

theorem scalar {A w} : Good t (Soft.scalar pc fp A w) := by
  rintro _ _ ⟨_,_,_,rfl⟩ _
  exact .inl (by simp)

theorem softScan : Checked t (initialScan c p f t) := by
  simp only [initialScan,Soft.scan,append,cons,setup,read,fetches,rounds,
    adjust,named,true_and]

theorem softStart : Checked t (priorBlock p f t B) := by
  unfold priorBlock Soft.choices Soft.prior Soft.prefixes
  split <;> simp only [append,cons,nil,softScan,read,meeting,true_and]

theorem softStores : Checked t (stores f t D j pc) := by
  have put {pc k} : Good t (Soft.place t D j pc k) := by
    rintro m r ⟨_,_,shape⟩ reply
    exact tc (t:=t) shape reply.1
  simp only [Soft.stores,Soft.give]
  split <;> simp only [append,cons,nil,tcDone,put,fence,meeting,sync,post,true_and,and_true]

theorem softMore : Checked t (more f t D i u j n) := by
  induction n generalizing j with
  | zero => exact nil
  | succ n ih =>
    simp only [more,moreBlock,again,retrieve,tcRead,Soft.correction,arrive64,
      append,cons,nil,ih,tc,scalar,fence,named,softStores,readFlag,test,true_and]

theorem softIdle : Checked t (Soft.standby c p f t) := by
  simp only [Soft.standby,closing,append,cons,nil,softScan,test,named,leave,true_and,and_true]

theorem softActive : Checked t (Soft.trace p f t B D) := by
  simp only [Soft.trace,blocks,openBlock,Soft.ready,retrieve,tcRead,arrive64,report,pickup,closing,
    append,cons,nil,softStart,softMore,softStores,readFlag,test,post,tc,two,
    scalar,named,fence,leave,true_and,and_true]

end Lachesis.FA4SplitContext.Tile.Input.Health
#print axioms Lachesis.FA4SplitContext.Tile.Input.Health.softActive
