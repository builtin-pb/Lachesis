import Kernels.FA4SplitContext.MatrixReturned

/-! # Meetings that depend only on available operands

A correct address, plus defined store data, suffices for the issue.
Even a refusal then advances the meeting number. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Prepare Combine.Control
open Dispatch (Record Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record} {pc : Nat}
  {ds : List Reg} {src : Src Reg} {op : Instr Reg}

variable {e : Env Reg Location} {x : Nat}

theorem read_can {a : Nat} (ht : t.1.val=1)
    (room : a + ds.length ≤ 512)
    (addr : s.val (S.prog.env t) src = some (tensorAddr t.2.2.val a)) :
    Can (S.prog.env t) s (.tcLd .s32x32b false ds src 0 0) := by
  have small := addr_fits (tid:=t.2.2.val) (a:=a) (by omega)
  refine ⟨.all,.all,?_⟩
  simp only [Instr.step,addr,Option.bind_eq_bind,Option.bind_some,tmemAt_zero_row,
    Nat.add_zero,Nat.mod_eq_of_lt small,tensorCells ht room,tcIssue,meetStep,Instr.mask,
    show s.val (S.prog.env t) (.imm full) = some full from rfl,
    guard,allLanes,↓reduceIte,Option.pure_def]
  exact ⟨_,_,rfl⟩

theorem write_can {xs : List (Src Reg)} {a : Nat} (ht : t.1.val=1)
    (room : a + xs.length ≤ 512)
    (addr : s.val (S.prog.env t) src = some (tensorAddr t.2.2.val a))
    (ready : ∀ d ∈ xs, ∃ v, s.val (S.prog.env t) d = some v) :
    Can (S.prog.env t) s (.tcSt .s32x32b false src 0 0 xs) := by
  have small := addr_fits (tid:=t.2.2.val) (a:=a) (by omega)
  have vals : xs.mapM (s.val (S.prog.env t)) = some (xs.map (s.num (S.prog.env t))) :=
    Front.mapM_some fun d hd => TState.val_of_isSome (Option.isSome_iff_exists.mpr (ready d hd))
  refine ⟨.all,.all,?_⟩
  simp only [Instr.step,addr,Option.bind_eq_bind,Option.bind_some,tmemAt_zero_row,
    Nat.add_zero,Nat.mod_eq_of_lt small,tensorCells ht room,vals,tcIssue,meetStep,Instr.mask,
    show s.val (S.prog.env t) (.imm full) = some full from rfl,
    guard,allLanes,↓reduceIte,Option.pure_def]
  exact ⟨_,_,rfl⟩

theorem arrive_can (e : Env Reg Location) (s : State)
    (small : x < 16) (addr : s.val e src = some x) :
    Can e s (.bar src (.imm 64) .arrive) := by
  have id : s.barId e src = some ⟨x,small⟩ := by
    have md : x % 2^32 = x := Nat.mod_eq_of_lt (by omega)
    simp only [TState.barId,addr,Option.bind_eq_bind,Option.bind_some,md,small,↓reduceDIte]
  have imm (n : Nat) : s.val e (.imm n) = some n := rfl
  have hc : e.barCount 64 false = some 64 := rfl
  refine ⟨.all,.all,?_⟩
  simp only [Instr.step,id,imm,Option.bind_eq_bind,Option.bind_some,
    show (64 : Nat) % 2^32 = 64 from rfl,
    show ((BarForm.arrive : BarForm Nat) != .arrive) = false from rfl,hc,
    Option.pure_def,meetStep,Instr.mask,guard,allLanes,↓reduceIte]
  exact ⟨_,_,rfl⟩

theorem wait_can (e : Env Reg Location) (s : State) : Can e s (.tcWait false) := by
  refine ⟨.all,.all,?_⟩
  simp only [Instr.step,meetStep,Instr.mask,show s.val e (.imm full) = some full from rfl,
    Option.bind_eq_bind,Option.bind_some,guard,allLanes,↓reduceIte,Option.pure_def]
  exact ⟨_,_,rfl⟩

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.write_can

