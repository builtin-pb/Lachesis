import Kernels.FA4SplitContext.MatrixTensorRoutes
import Kernels.FA4SplitContext.MatrixGateJoin
import Kernels.FA4SplitContext.CorrTensorWait

/-! # Records at the boundaries of a group of lane loads -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record} {i j k n x m pc : Nat}
  {y : Ev Location} {e : H.E}

open Prepare

def Begin (H : History c S p f a) (t : S.Thread) (i : Nat) : Prop :=
  ∃ b < i, Gate.Hit H t b 0 ∧ (H.runs t)[i]? = some ⟨[[.fence .tcAfter]],[]⟩

def End (H : History c S p f a) (t : S.Thread) (i : Nat) : Prop :=
  ∃ (s : State) (u : Told), lineAt s.pc = (none,.tcWait false) ∧
    ((H.runs t)[i]? = some ⟨syncEvs (S.prog.env t) s full 0 false u ++
          [[.asyncWait (.tc false)]],[]⟩ ∨
     (H.runs t)[i]? = some (AllReduce.refused ((S.prog.env t).meet full s.meets)
       ⟨s.pc,0⟩ u.ins))

def LoadsMet (H : History c S p f a) : Prop :=
  ∀ t : S.Thread, t.1.val = 1 → ∀ pc, lineAt pc = (none,.tcWait false) →
    ∀ i m ins, (H.runs t)[i]? =
      some (AllReduce.refused ((S.prog.env t).meet full m) ⟨pc,0⟩ ins) →
      ¬∃ e, H.X.ev e = .own t (t,i) 0 (.meet ((S.prog.env t).meet full m) ⟨pc,0⟩ ins)

theorem met_stall (σ : Stall c S p f a) : LoadsMet σ.H :=
  fun _ _ _ _ _ _ _ => σ.accepts _ _ _

theorem End.done (L : LoadsMet H) (ht : t.1.val = 1)
    (ev : H.X.ev e = .own t (t,i) k y) (lt : j < i) (h : End H t j) :
    ∃ w, H.X.ev w = .own t (t,j) 2 (.asyncWait (.tc false)) := by
  rcases h with ⟨s,u,line,hr|hr⟩
  · have vis := H.visible_before ev lt hr
    exact vis (k:=2) (j:=0) rfl
  have vis := H.visible_before ev lt hr
  exact (L t ht _ line _ _ _ hr (vis (k:=0) (j:=0) rfl)).elim

theorem enter (h : Gate.Standing H t i s) (ht : t.1.val = 1)
    (step : Next (S.prog.env t) s r z) (hr : (H.runs t)[i]? = some r)
    (line : start (lineAt s.pc)) (active : Gate.region s.pc = 7 ∨ Gate.region s.pc = 10) :
    Begin H t i := by
  have one : Gate.rank (t.2.2.val/32) (Gate.region s.pc) = 1 := by
    rcases active with eq|eq <;> rw [eq] <;> rfl
  obtain ⟨j,lt,hit⟩ := h.past.early one
  have yes : lineAt s.pc = (none,.fence .tcAfter) := by
    unfold start at line
    split at line <;> first | assumption | contradiction
  have here := (decoded_step H ht step).2.1
  rw [yes] at here
  have can : Can (S.prog.env t) s (.fence .tcAfter) := ⟨.all,.all,_,_,rfl⟩
  obtain ⟨u,d,did⟩ := took here rfl (Combine.Control.real step (can.valid here rfl))
  cases did
  exact ⟨_,lt,hit,hr⟩

theorem leave (ht : t.1.val = 1)
    (step : Next (S.prog.env t) s r z) (hr : (H.runs t)[i]? = some r)
    (line : stop (lineAt s.pc)) : End H t i ∧ r.unit = [] := by
  have yes : lineAt s.pc = (none,.tcWait false) := by
    unfold stop at line
    split at line <;> first | assumption | contradiction
  have here := (decoded_step H ht step).2.1
  rw [yes] at here
  have perform (u : Told) (v : Pick) :
      Instr.step (S.prog.env t) s u v (.tcWait false) =
        meetStep (S.prog.env t) s (.tcWait false) 0 false u v
          [[.asyncWait (.tc false)]] (some s) := rfl
  have can : Can (S.prog.env t) s (.tcWait false) := by
    refine ⟨.all,.all,?_⟩
    rw [perform]
    simp only [meetStep,Instr.mask,show s.val (S.prog.env t) (.imm full) = some full from rfl,
      Option.bind_eq_bind,Option.bind_some,guard,allLanes,↓reduceIte,Option.pure_def]
    exact ⟨_,_,rfl⟩
  obtain ⟨u,d,did⟩ := took here rfl (Combine.Control.real step (can.valid here rfl))
  rw [perform] at did
  simp only [meetStep,Instr.mask,show s.val (S.prog.env t) (.imm full) = some full from rfl,
    Option.bind_eq_bind,Option.bind_some,guard,show full % 2^32 = full from rfl,
    show full.testBit (S.prog.env t).lane = true from Prepare.allLanes _,
    ↓reduceIte,Bool.and_true,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at did
  rw [← did.1] at hr ⊢
  cases good : MeetOk s u.ins <;> rw [good] at hr
  · exact ⟨⟨_,u,yes,.inr hr⟩,rfl⟩
  exact ⟨⟨_,u,yes,.inl hr⟩,rfl⟩

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.met_stall
