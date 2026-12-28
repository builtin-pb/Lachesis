import Kernels.FA4SplitContext.FInspect

/-! # Keeping the specified final state while advancing the common prefix

The endpoint has no record yet. Seed.boot works from a visible event
and supplies some continuation. Here the caller specifies the run
and its final state, which we retain through the first 33 steps. -/
namespace Lachesis.FA4SplitContext.Tile.Width
open Front Flow Prepare
open Dispatch (Record Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {z : State} {j pc m : Nat} {rs : Regs}

structure Copy (H : History c S p f a) (t : S.Thread) (z : State) : Prop where
  ht : t.1.val = 1
  seen : H.Present t
  lo : 744 ≤ z.pc
  hi : z.pc < 1360

def Cursor (H : History c S p f a) (t : S.Thread) (z : State) (j pc m : Nat) (rs : Regs) :=
  ∃ s, At (fun _ => True) s pc m rs ∧ Run (S.prog.env t) s ((H.runs t).drop j) z

variable (C : Copy H t z)
include C

theorem advance {op : Instr Reg} (prev : Cursor H t z j pc m rs)
    (outside : pc < 744 ∨ 1360 ≤ pc)
    (line : (S.prog.env t).code[pc]? = some (none,op)) :
    ∃ s r y, At (fun _ => True) s pc m rs ∧ Took (S.prog.env t) s op r y ∧
      (H.runs t)[j]? = some r ∧ H.Visible t j r ∧ Run (S.prog.env t) y ((H.runs t).drop (j+1)) z := by
  obtain ⟨s,hs,run⟩ := prev
  have lt : j < (H.runs t).length := by
    by_contra! ge
    rw [List.drop_eq_nil_of_le ge] at run
    have eq : z.pc = pc := (congrArg TState.pc (show z = s from run)).trans hs.pc
    have := C.lo
    have := C.hi
    omega
  rw [List.drop_eq_getElem_cons lt] at run
  obtain ⟨y,hv,tail⟩ := run
  have entry := List.getElem?_eq_getElem lt
  have fetch : (S.prog.env t).code[s.pc]? = some (none,op) := hs.pc.symm ▸ line
  exact ⟨s,_,y,hs,took fetch rfl hv,entry,History.Present.visible H C.seen entry,tail⟩

theorem start (run : Run (S.prog.env t) (S.prog.env t).start (H.runs t) z) :
    Cursor H t z 2 0 0 (initial t.2.2.val t.2.1.val c.grid) := by
  have init : Cursor H t z 0 5309 0 (initial t.2.2.val t.2.1.val c.grid) :=
    ⟨_,beginAt H C.ht,run⟩
  have next : Cursor H t z 1 5310 0 (initial t.2.2.val t.2.1.val c.grid) := by
    obtain ⟨s,r,y,hs,⟨_,_,step⟩,_,_,tail⟩ :=
      advance C init (by decide) (op:=.asyncWait .start) ((lateText H C.ht).code rfl)
    cases step
    exact ⟨_,hs.next,tail⟩
  obtain ⟨s,r,y,hs,⟨_,_,step⟩,_,_,tail⟩ :=
    advance C next (by decide) (op:=.bra 0) ((lateText H C.ht).code rfl)
  cases step
  exact ⟨{s with pc:=0},⟨rfl,hs.mt,hs.kn,trivial⟩,tail⟩

theorem alu {o : AluOp} {x v : Nat} {xs : List (Src Reg)} {vs : List Nat}
    (prev : Cursor H t z j pc m rs)
    (hp : Nat.blt pc 744 = true)
    (hc : forward.line pc = (none,.alu o x xs))
    (args : vals 0 rs xs = some vs)
    (arity : xs.length = o.arity) (quiet : o.unspec vs = none)
    (eq : o.apply vs = v) :
    Cursor H t z (j+1) (pc+1) m ((x,v)::rs) := by
  have lt := Nat.blt_eq.mp hp
  have text := Tile.text H C.ht
  obtain ⟨s,r,y,hs,step,_,_,tail⟩ := advance C prev (.inl lt)
    ((text.code (Nat.blt_eq.mpr (by omega : pc < 5309))).trans (congrArg some hc))
  obtain ⟨_,w,gives,hy⟩ := alu_did text hs args arity step
  rw [(gives_apply quiet).1 gives,eq] at hy
  exact ⟨_,hy,tail⟩

end Lachesis.FA4SplitContext.Tile.Width
#print axioms Lachesis.FA4SplitContext.Tile.Width.alu
