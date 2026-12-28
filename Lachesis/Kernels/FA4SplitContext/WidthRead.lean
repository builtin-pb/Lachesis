import Kernels.FA4SplitContext.WidthCursor

/-! # Parameter values in the actual run, including both words of each pair -/
namespace Lachesis.FA4SplitContext.Tile.Width
open Front Flow Prepare
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {z : State} {j pc idx : Nat} {rs : Regs}
  (C : Copy H t z)
include C

private theorem declared (hi : idx < 26) :
    S.launches[t.1].d.params[idx]? = some (argVar S.launches[t.1].d idx) := by
  have len : idx < S.launches[t.1].d.params.length := by
    rw [second H C.ht,Tile.kernel H]; exact hi
  simp only [argVar,List.getElem?_eq_getElem len,Option.getD_some]

theorem one {o size x : Nat} (prev : Cursor H t z j pc 0 rs)
    (hp : Nat.blt pc 744 = true) (hi : idx < 26)
    (line : forward.line pc = (none,.ld .weak (.sp .param) size [x]
      (.imm (2^18*(idx+1)+o))))
    (mem : (S.prog.env t).bytes (.sp .param) size size (2^18*(idx+1)+o) =
        some (field t idx o size)) :
    Cursor H t z (j+1) (pc+1) 0 ((x,(S.launches[t.1].ℓ.arg idx).field o size)::rs) := by
  have lt := Nat.blt_eq.mp hp
  have code := (Tile.text H C.ht).code (Nat.blt_eq.mpr (by omega : pc < 5309))
  obtain ⟨s,r,y,hs,⟨u,d,step⟩,_,vis,tail⟩ :=
    advance C prev (.inl lt) (code.trans (congrArg some line))
  simp only [Instr.step,loadStep,TState.val,List.length_singleton,
    Env.elems_one,mem,Option.bind_eq_bind,Option.bind_some] at step
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj step)
  obtain ⟨e,read⟩ := vis (k:=0) (j:=0) rfl
  refine ⟨(s.set x ((u.own 0).loaded size (d.num 0))).adv,?_,tail⟩
  rw [H.param_load (declared C hi) read,Val.loaded,Nat.mod_eq_of_lt (field_small _ _ _)]
  exact (hs.set _ _).next

theorem two {x w : Nat} (prev : Cursor H t z j pc 0 rs)
    (hp : Nat.blt pc 744 = true) (hi : idx < 26)
    (line : forward.line pc = (none,.ld .weak (.sp .param) 4 [x,w]
      (.imm (2^18*(idx+1)+8))))
    (mem : (S.prog.env t).elems (.sp .param) 4 2 (2^18*(idx+1)+8) =
        some [field t idx 8 4,field t idx 12 4]) :
    Cursor H t z (j+1) (pc+1) 0
      ((w,(S.launches[t.1].ℓ.arg idx).field 12 4)::(x,(S.launches[t.1].ℓ.arg idx).field 8 4)::rs) := by
  have lt := Nat.blt_eq.mp hp
  have code := (Tile.text H C.ht).code (Nat.blt_eq.mpr (by omega : pc < 5309))
  obtain ⟨s,r,y,hs,⟨u,d,step⟩,_,vis,tail⟩ :=
    advance C prev (.inl lt) (code.trans (congrArg some line))
  simp only [Instr.step,loadStep,TState.val,List.length_cons,List.length_nil,
    Nat.zero_add,mem,Option.bind_eq_bind,Option.bind_some] at step
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj step)
  obtain ⟨e,read⟩ := vis (k:=0) (j:=0) rfl
  obtain ⟨e',read'⟩ := vis (k:=0) (j:=1) rfl
  refine ⟨((s.set x ((u.own 0).loaded 4 (d.num 0))).set w ((u.own 1).loaded 4 (d.num 1))).adv,?_,tail⟩
  rw [H.param_load (declared C hi) read,H.param_load (declared C hi) read',
      Val.loaded,Val.loaded,Nat.mod_eq_of_lt (field_small _ _ _),Nat.mod_eq_of_lt (field_small _ _ _)]
  exact ((hs.set _ _).set _ _).next

end Lachesis.FA4SplitContext.Tile.Width
#print axioms Lachesis.FA4SplitContext.Tile.Width.two
