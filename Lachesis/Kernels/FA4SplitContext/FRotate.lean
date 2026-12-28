import Kernels.FA4SplitContext.FLive

/-! # A four-stage ring index in the forward program

At a reset or advance, the live registers at the next instruction
represent the new index. Everywhere else the representation is stable.
The certificate checks every assignment against the decoded operands.
-/
namespace Lachesis.FA4SplitContext.Tile.Live
open Front Flow Combine.Control
open Dispatch (Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record}
  {T : List Live} {pc x : Nat}

def changeValue (pc y : Nat) (d : Live) : Live :=
  ⟨d.reg,pc+1,pc+2,fun _ => d.value y⟩

noncomputable def rotates (T : List Live) (pc x y : Nat) :=
  decide (targets pc 5311 (lineAt pc).2 = [pc+1,5311]) && Nat.blt y 16 &&
    T.all (fun d => !d.on (pc+1) ||
      (d.on pc && !(lineAt pc).2.dsts.contains d.reg && Nat.beq (d.value x) (d.value y)) ||
      birth T x (changeValue pc y d))

theorem rotate {y : Nat} (H : History c S p f a) (ht : t.1.val = 1)
    (rot : rotates T s.pc x y) (cap : ∀ d ∈ T, d.hi ≤ 5309)
    (lo : 31 ≤ s.pc) (hk : Known T x s) (step : Next (S.prog.env t) s r z) :
    y < 16 ∧ Known T y z := by
  obtain ⟨_,_,hz,frame⟩ := decoded_step H ht step
  simp only [rotates,Bool.and_eq_true,decide_eq_true_eq,Nat.blt_eq] at rot
  obtain ⟨⟨op,lt⟩,all⟩ := rot
  refine ⟨lt,?_⟩
  intro d hd active
  have top := (Nat.blt_eq.mp (Bool.and_eq_true_iff.mp active).2).trans_le (cap d hd)
  rw [op] at hz
  have pc : z.pc = s.pc+1 := by simp at hz; omega
  rw [pc] at active
  have ok := List.all_eq_true.mp all _ hd
  simp only [active,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',Nat.beq_eq] at ok
  rcases ok with ⟨⟨on_,no⟩,eq⟩|b
  · exact (frame d.reg (by simpa using no)).trans ((hk d hd on_).trans (congrArg some eq))
  exact born (d:=changeValue s.pc y d) H ht step hk b rfl lo

end Lachesis.FA4SplitContext.Tile.Live
