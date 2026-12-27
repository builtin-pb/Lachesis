import Kernels.DeepSeekRouter.Separation
import Kernels.DeepSeekRouter.Payload

/-! # The performing lane and byte at a producer access -/

namespace Lachesis.Router.Producer
open Front Exec

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {P : Tracks H} {t u : S.Thread} {i j k n v : Nat} {w : Val}
    {a : Access Location Empty .thread} {e f : H.E} {l : Location}

theorem shared_space (H : History g S A B) (hl : l ∈ sharedWord (S:=S) t i) :
    H.X.space l = .shared := by
  obtain ⟨_,_,rfl⟩ := shared_mem.mp hl
  rw [H.own_space t.1 (by intros; simp)]
  rfl

theorem local_space (H : History g S A B) (hl : l ∈ localWord (S:=S) t i) :
    H.X.space l = .local := by
  obtain ⟨_,_,rfl⟩ := local_mem.mp hl
  rw [H.own_space t.1 (by intros; simp)]
  rfl

theorem global_of_mem (H : History g S A B) {x o n} (hl : l ∈ spanBytes A.ℓ x o n) :
    H.X.space l = .global := by
  obtain ⟨_,_,rfl⟩ := mem_span.mp hl
  exact H.global_space _

theorem param_of_mem (H : History g S A B) {e : H.E} (ht : t.1.val = 0) {o n v}
    (he : H.X.ev e = .own t (t,i) 0
      (.acc ⟨paramBytes (S:=S) t.1 (arg g) o n,.read .weak .ret v⟩))
    (hl : H.X.In e l) : H.X.space l = .param := by
  rw [In,fp_own he,Ev.fp] at hl
  obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hl
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hm
  rw [Launches.byte_own (by intros; simp)]
  exact H.param_space t.1 (List.mem_of_getElem? (argument H ht)) _

namespace Election
variable (E : Election P) (F : Frame H)
include E F

theorem data_at (ht : t.1.val = 0)
    (he : H.X.ev e = .own t (t,i) k (.acc a)) (no : a.op.obj = false) (hl : H.X.In e l) :
    k = 0 ∧ Use (E.laneTrace t ht) i a (H.X.space l) := by
  obtain ⟨_,rfl,sp,used⟩ := E.ordinary F ht he no
  suffices eq : H.X.space l = sp from ⟨rfl,eq.symm ▸ used⟩
  cases used with
  | field => exact param_of_mem H ht he hl
  | input _ _ _ _ _ hx bound =>
    rw [In,H.array_fp bound he] at hl
    exact global_of_mem H hl
  | emit dest =>
    rw [In,H.array_fp (dest.bound H ht) he] at hl
    exact global_of_mem H hl
  | post | take =>
    rw [In,shared_fp he] at hl
    exact shared_space H hl
  | save | restore =>
    rw [In,local_fp he] at hl
    exact local_space H hl

end Election
end Lachesis.Router.Producer
