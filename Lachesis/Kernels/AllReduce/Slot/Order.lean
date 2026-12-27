import Kernels.AllReduce.Slot.Site
import Kernels.AllReduce.CountPush

/-! # Locating an event within one push path -/

namespace Lachesis.AllReduce
open Front

namespace Push.Plan
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread} {P : H.Prefix t}
  {j r n x y u i : Nat} {rc : Record} (K : Plan P j r n x y u)

def payload : Actions :=
  send t.1.val C r x (K.w.shard x r (128*y+u)) K.z K.v ++ K.clr ++ K.sums ++ K.clr'

theorem late (mem : (i,rc) ∈ K.payload) :
    turnAt t.1.val x y + 5 < i := by
  have early := K.early
  unfold payload at mem
  rw [List.append_assoc,List.append_assoc] at mem
  rcases List.mem_append.mp mem with post | rest
  · unfold send at post
    split at post
    · have := (Prod.mk.inj (List.mem_singleton.mp post)).1
      omega
    · contradiction
  have path := K.walk.path.ordered
  rw [List.append_assoc (_ ++ K.clr) K.sums K.clr',List.append_assoc _ K.clr (K.sums ++ K.clr')] at path
  have tail := (List.pairwise_append.mp path).1
  have tick : (triggerAt C r x (128*y+u) K.w K.z,⟨[[.launchDependents K.first]],[]⟩) ∈
      before (S:=S) t.1 C j r x y u K.w K.v K.z K.first :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have lt : triggerAt C r x (128*y+u) K.w K.z < i :=
    (List.pairwise_append.mp tail).2.2 _ tick _ rest
  unfold triggerAt afterSend at lt
  split at lt <;> omega

theorem rest (mem : (i,rc) ∈ K.payload) :
    (i,rc) ∈ before (S:=S) t.1 C j r x y u K.w K.v K.z K.first ++ K.clr ++ K.sums ++ K.clr' := by
  unfold payload at mem
  simp only [before,List.mem_append] at mem ⊢
  tauto

theorem during (mem : (i,rc) ∈ K.payload) : i < K.last :=
  (List.pairwise_append.mp K.walk.path.ordered).2.2 _ (K.rest mem) _ (List.mem_singleton_self _)

end Push.Plan
end Lachesis.AllReduce
