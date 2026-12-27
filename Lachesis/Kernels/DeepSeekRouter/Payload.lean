import Kernels.DeepSeekRouter.Sync.Access
import Kernels.DeepSeekRouter.Sync.BarFirst
import Kernels.DeepSeekRouter.Sync.RoundCount
import Kernels.DeepSeekRouter.Count
import Kernels.DeepSeekRouter.Global

/-! # Separating data bytes from synchronization words

The synchronization words are counted objects. Every other operation
is an ordinary data instruction. Its non-heap bytes identify its grid. -/

namespace Lachesis.Router.History
open Front Exec

variable {g : Gate} {S : Launches} {A B : Launched} (H : History g S A B)
    {e : H.E} {l : Location}

theorem partition (ni : ¬H.X.IsInit e) (mem : H.X.IsMemOp e) (hit : H.X.In e l) :
    (∃ t : S.Thread, ∃ i k, ∃ a : Access Location Empty .thread,
      H.X.ev e = .own t (t,i) k (.acc a) ∧ a.op.obj = false ∧
      (l.1 = none ∨ l.1 = some t.1.val)) ∨
    H.X.space l = .res ∧ ¬ H.X.RaceAt l := by
  cases H.access_case ni mem with
  | @data t i k a ev op place =>
    refine .inl ⟨t,i,k,a,ev,?_,(place hit).2.2.1⟩
    cases a with
    | mk fp op' =>
      change PrivatePlace.DataOp op' at op
      unfold PrivatePlace.DataOp at op
      split at op <;> first | rfl | contradiction
  | bar t h =>
    rw [In,(H.sync_access t h ni).2.2,List.mem_singleton] at hit
    subst l
    right
    refine ⟨?_,(H.bar_safe t).1⟩
    rw [History.bar,H.own_space t.1 (by intros; simp)]
    rfl
  | warp κ c w μ m h =>
    obtain rfl := (H.counted κ c w μ m).one h hit
    right
    refine ⟨?_,(H.meet_safe κ c w μ m).1⟩
    rw [H.own_space κ (by intros; simp)]
    rfl
  | round κ c d h =>
    obtain rfl := (H.round_counted κ c d).one h hit
    right
    refine ⟨?_,(H.round_safe κ c d).1⟩
    rw [H.own_space κ (by intros; simp)]
    rfl

theorem payload (ni : ¬H.X.IsInit e) (mem : H.X.IsMemOp e) (hit : H.X.In e l)
    (use : H.X.space l ≠ .res ∨ H.X.RaceAt l) :
    ∃ t : S.Thread, ∃ i k, ∃ a : Access Location Empty .thread,
      H.X.ev e = .own t (t,i) k (.acc a) ∧ a.op.obj = false ∧
      (l.1 = none ∨ l.1 = some t.1.val) :=
  (H.partition ni mem hit).resolve_right fun h => use.elim (· h.1) h.2

end Lachesis.Router.History
