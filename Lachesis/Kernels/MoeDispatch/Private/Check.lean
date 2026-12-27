import Kernels.MoeDispatch.Bar.Shape
import Proofs.Kit.Loops

/-! # Data instructions in the six texts

Every data address uses a byte window, and every poll tests one
comparison. Its condition therefore has an answer for any word.
This fact is independent of any invariant of the protocol. -/

namespace Lachesis.Dispatch.Private
open Front
variable {S : Launches} {C : Calls} {t : S.Thread}

/-- The only predicate needed of the loop in a polling instruction. -/
def test (d : Reg) (body : LoopBody Reg) (p : Reg) : Bool :=
  match body with
  | [(.setp _ _ _,q,[.reg a,.reg b])] => p == q && d == a && p != d && b != d
  | _ => false

def check : Instr Reg → Bool
  | .ld _ w .. | .st _ w .. | .atom _ w .. => w != .sp .tmem
  | .spin _ w _ d _ body p _ => w != .sp .tmem && test d body p
  | _ => true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem body : ∀ d ∈ programs, d.body.all (fun p => check p.2) = true := by
  decide +kernel

theorem line (H : History S C) {n : Nat} {g i} (hl : (S.prog.env t).code[n]? = some (g,i)) :
    check i := by
  have h := List.mem_of_getElem? hl
  rw [H.code] at h
  rcases List.mem_append.mp h with h|h
  · exact List.all_eq_true.mp (body _ (H.accepts.2.1 _ (List.getElem_mem t.1.isLt)).1) (g,i) h
  split at h
  · cases h
  simp at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl

def Plain {R : Type} {p : Perf} : Op R p → Prop
  | .read _ (.test c) _ | .read _ (.wait c) _ =>
    c.obj = false ∧ ∀ n, (c.eval (.num n)).isSome
  | .read _ .ret _ | .write .. | .rmw _ (.atom ..) .. => True
  | _ => False

theorem compare {L : Type} {e : Env Reg L} {s : TState Reg}
    {d p : Reg} {body : LoopBody Reg} {pos : Bool} {c : Cond} (h : test d body p)
    (hc : Cond.loop e s d body p pos = some c) :
    c.obj = false ∧ ∀ n, (c.eval (.num n)).isSome := by
  unfold test at h
  split at h
  · rename_i q a b
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
    obtain ⟨⟨⟨rfl,rfl⟩,ne⟩,diff⟩ := h
    rw [Cond.loop_cmp ne (by simp [Src.reg?,diff])] at hc
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hc
    exact ⟨rfl,by simp [Cond.eval_cmp]⟩
  contradiction

end Lachesis.Dispatch.Private
#print axioms Lachesis.Dispatch.Private.line
