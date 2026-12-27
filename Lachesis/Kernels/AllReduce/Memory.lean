import Kernels.AllReduce.Meet.Counter
import Kernels.AllReduce.Bar.Word
import Kernels.AllReduce.Static.Safety
import Kernels.AllReduce.CountSafe
import Kernels.AllReduce.Ring
import Kernels.AllReduce.ResultLocations
import Kernels.AllReduce.TransferRows
import Kernels.AllReduce.Slot.Build
import Kernels.AllReduce.SharedSafety

/-! # Safety of all eight address spaces

Choose a location of a noninitial access. Its physical address determines which proof applies, even when the instruction that named it was the multicast store. -/

namespace Lachesis.AllReduce.History
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {A : H.Control} {B : H.Buffers A}

private theorem parameter (H : History S C) (κ : Fin S.launches.length) (b : Nat) :
    let l := (some κ.val,Loc.byte (argument S.launches[κ]).name none b)
    ¬H.X.RaceAt l ∧ H.X.FedAt l := by
  constructor
  · rintro ⟨a,_,ha,_,ni,_,hl,_⟩
    exact ni (H.param_only (H.param_space κ b) ha hl)
  · intro r w _ _ _ _ hw hl
    obtain ⟨l,v,ev⟩ := H.param_only (H.param_space κ b) hw hl
    simp only [In,fp,ev,List.mem_singleton] at hl
    subst l
    left; rw [wv,ev,H.graph.initial_value ev,H.param_init]; exact ⟨_,rfl⟩

namespace Transfers

variable (T : Transfers B) (K : PushPlans A.path) (N : NormPlans A.path) (loc : A.located)
include T K N loc

private theorem at_byte {e : H.E} {l : Location} (mem : H.X.IsMemOp e) (ni : ¬H.X.IsInit e)
    (hl : H.X.In e l) : ¬H.X.RaceAt l ∧ H.X.FedAt l := by
  cases T.byte_cases loc mem ni hl with
  | @heap m b small medium =>
    rcases lt_or_ge m 8 with lo|hi
    · exact B.slots.safe lo (small lo)
    rcases lt_or_ge m 16 with lt|ge
    · have hr : m-8 < 8 := by omega
      have safe := (A.turns _ hr).safe (A.coverage loc hr) (medium hi lt)
      rw [Nat.add_sub_of_le hi] at safe
      exact safe
    · exact T.tensors.safe ge b
  | param => exact H.parameter _ _
  | row => exact T.dynamic.safe _ _ _
  | warp => exact static_safe A.path A.aligned K N _ _ _
  | bar => exact bar_safe A.path A.aligned K N _ _ _
  | meet => exact meet_safe A.path A.aligned K N _ _ _ _

theorem memory : ¬H.X.Race ∧ H.X.Fed := by
  constructor
  · rintro ⟨l,r⟩
    have h := r
    obtain ⟨a,_,ha,_,ni,_,hl,_⟩ := h
    exact (T.at_byte K N loc (.inr ha) ni hl).1 r
  · intro l r w hr ni obj hl
    exact (T.at_byte K N loc (.inl hr) ni hl).2 hr ni obj hl

#print axioms memory

end Transfers
end Lachesis.AllReduce.History
