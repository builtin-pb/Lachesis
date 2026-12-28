import Kernels.FA4SplitContext.SoftPulse
import Kernels.FA4SplitContext.W15CountRank
import Kernels.FA4SplitContext.CombineFirst
import Kernels.FA4SplitContext.CorrCertified

/-! # Replies and posts in the visible prefix of a softmax lane -/
namespace Lachesis.FA4SplitContext.Soft
open Front Flow Prepare Exec
open Dispatch (Location Record)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {b : Nat} {σ : Stall c S p f a}
  {xs : List (Entry Location)} {i j k n m : Nat} {x : Entry Location}

def Prefix (H : History c S p f a) (t : S.Thread) (xs : List (Entry Location)) (j : Nat) :=
  ∃ n z, ∃ P : Combine.Path H t xs z n, ∃ i, Combine.Through P i j ∧
    ∀ l < i, ∀ {r}, (H.runs t)[l]? = some r → H.Visible t l r

theorem finished_prefix (run : Corr.Fix.FitsRun H t xs n)
    (exit : ∃ q k e, H.X.ev e = .own t q k .exit) :
    Prefix H t xs xs.length := by
  obtain ⟨z,P,ok⟩ := run
  obtain ⟨_,_,_,ev⟩ := exit
  obtain ⟨vis,end_⟩ := H.exit_last ev
  obtain ⟨_,run,fini⟩ := ok.issued vis
  have no := end_ run.issues
  rcases fini with ⟨r,y,v⟩|⟨clear,_⟩
  · exact (Exited.stuck no r y v).elim
  have eq : xs.length=P.done.length := by
    simpa only [clear,List.append_nil] using congrArg List.length P.script_eq
  have pt : Combine.Point P P.pre.length xs.length := .inr ⟨eq,rfl⟩
  exact ⟨_,_,P,_,pt.through le_rfl,fun _ _ _ h => History.Present.visible H vis h⟩

theorem Prefix.entry (pre : Prefix H t xs j) (lt : k < j) (hx : xs[k]?=some x) :
    ∃ n z, ∃ P : Combine.Path H t xs z n, ∃ i r, Combine.Point P i k ∧
      (H.runs t)[i]?=some r ∧ x.shape (meetings (xs.take k)) r ∧
      x.reply r ∧ H.Visible t i r := by
  obtain ⟨_,_,P,i,u,vis⟩ := pre
  obtain ⟨sm,r,hr,shape,ok⟩ := u.visit lt hx
  exact ⟨_,_,P,_,r,.inl ⟨lt.trans_le u.1,rfl⟩,hr,shape,ok,vis _ sm hr⟩

theorem Prefix.joined {d : Nat} (pre : Prefix H t xs j)
    (pulse : ∀ x ∈ xs.drop d, Pulse (S.prog.env t) x) (clean : ¬H.X.Failed)
    (prior : d ≤ j) (low : meetings (xs.take d) ≤ m)
    (lt : m < meetings (xs.take j)) : W15.Joined H t m := by
  rw [← Nat.add_sub_of_le prior,List.take_add,W15.meetings_append] at lt
  have diff : m - meetings (xs.take d) < meetings ((xs.drop d).take (j-d)) := by omega
  obtain ⟨k,x,hx,eq,inc⟩ := W15.ordinal
    (fun x h => (pulse x (List.mem_of_mem_take h)).unit) diff
  have small : k < j-d := (List.getElem?_eq_some_iff.mp hx).1.trans_le
    (by simp [List.length_take])
  have live := pulse x (List.mem_of_mem_take (List.mem_of_getElem? hx))
  rw [List.getElem?_take_of_lt small,List.getElem?_drop] at hx
  rw [List.take_take,Nat.min_eq_left small.le] at eq
  obtain ⟨_,_,_,_,_,_,_,shape,_,vis⟩ := pre.entry (by omega) hx
  rw [List.take_add,W15.meetings_append,eq,Nat.add_sub_of_le low] at shape
  exact live.joined clean shape inc vis

end Lachesis.FA4SplitContext.Soft
#print axioms Lachesis.FA4SplitContext.Soft.Prefix.joined
