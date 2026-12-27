import Kernels.AllReduce.ResultObjects
import Kernels.AllReduce.TransferClass

/-! # Every access is defined on its reply -/

namespace Lachesis.AllReduce.History.Transfers
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} {A : H.Control} {B : Buffers A}
    {T : Transfers B} {e : H.E}

theorem Classified.sound (s : T.Classified e) (fed : H.X.Fed) (no : ¬H.X.IsInit e) :
    H.Sound e := by
  rcases s with h|⟨_,_,_,_,_,_,ev⟩|⟨_,_,ev⟩|⟨_,_,_,ev⟩|⟨_,_,_,src,dst⟩
  case copy => exact Sound.copy fed src dst
  case tensorRead =>
    cases h with
    | shard _ _ _ _ ev | copy _ _ _ _ _ ev =>
      apply Sound.data fed no
      · rw [acc?,ev]
      · trivial
  all_goals
    apply Sound.data fed no
    · rw [acc?,ev]
    · trivial

private theorem op_of_mem (hop : H.X.IsMemOp e) (no : ¬H.X.IsInit e) :
    ∃ op, op ∈ H.X.acc? e := by
  cases h : H.X.acc? e with
  | some op => exact ⟨op,rfl⟩
  | none =>
    cases he : H.X.ev e with
    | init => exact (no ⟨_,_,he⟩).elim
    | _ => simp [IsMemOp,Exec.Reads,Writes,he,h] at hop

variable (T) (K : PushPlans A.path) (N : NormPlans A.path) (fed : H.X.Fed)
include T K N fed

theorem sound (hop : H.X.IsMemOp e) (no : ¬H.X.IsInit e) : H.Sound e := by
  rcases T.partition hop no with own|⟨other,_⟩
  · exact own.sound fed no
  cases other with
  | data h =>
    obtain ⟨⟨p,a⟩,op⟩ := op_of_mem hop no
    exact Sound.data fed no op (h _ op)
  | bar hit => exact Sound.cta K N hit no
  | meet hit => exact Sound.warp K N hit no

end Lachesis.AllReduce.History.Transfers
