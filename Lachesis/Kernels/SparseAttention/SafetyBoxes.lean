import Kernels.SparseAttention.SafetyBasic
import Kernels.SparseAttention.BoxQ
import Kernels.SparseAttention.BoxG

/-! # A clipped copy reads only supplied keys, even with no in-bounds rows -/

namespace Lachesis.SparseAttention.Safety
open Front Box

variable {k : KLaunch} {q : Tree} {r j p s i g c u o n : Nat}

theorem tile {ls ld lf : List Loc} {v w : Val} (src : ∀ l ∈ ls, Source k l) :
    Safe k (tileRec ls ld (mb c o) lf n v w) := by
  refine ⟨by simp [Stages,tileRec],?_⟩
  intro st hs a ha
  obtain rfl := List.mem_singleton.mp hs
  rcases List.mem_append.mp ha with h|h
  · rcases List.mem_cons.mp h with rfl|h
    · exact ⟨fun _ => .inl rfl,fun _ l hl _ => ⟨src l hl,_,rfl⟩⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨fun _ => .inr ⟨_,_,_,_,_,_,_,rfl,mb_ne⟩,nofun⟩
    obtain rfl := List.mem_singleton.mp h
    exact Unit.clean Clean.bank (fun e => (mb_ne e).elim)
  · split at h
    · cases h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨fun _ => .inl rfl,nofun⟩

theorem Checks.load {rot : Bool} (hr : r < rows k) (hi : i < (Head.q rot).strips)
    (more : Checks k q) : Checks k (Tree.qLoad k c r s rot i p q) := by
  refine record (fun _ => tile ?_) more
  intro a ha
  obtain ⟨⟨j,e,y⟩,hq,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hj,he,hy⟩ := mem_indices.mp hq
  refine .inl ⟨.q,by simp,_,?_,?_,rfl⟩
  all_goals cases rot <;> simp only [Head.atGlobal,Head.arr,Head.stride,Head.col,Head.width,
    Head.strips,Arr.size] at hi he hj hy ⊢ <;> omega

theorem Checks.transferBox (hi : i < 8)
    (more : Checks k q) : Checks k (Tree.gather k c r j s u g i p q) := by
  refine record (fun _ => tile ?_) more
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hit,hv⟩ := List.mem_filter.mp hx
  obtain ⟨_,he,hy⟩ := mem_indices.mp hit
  have valid := of_decide_eq_true hv
  refine .inl ⟨.kv,by simp,_,?_,?_,rfl⟩
  all_goals simp only [fetched,Arr.size]; omega

end Lachesis.SparseAttention.Safety
#print axioms Lachesis.SparseAttention.Safety.Checks.transferBox
