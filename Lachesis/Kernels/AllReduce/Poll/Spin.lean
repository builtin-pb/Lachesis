import Proofs.Kit.Loops
import Kernels.AllReduce.Poll.Read

/-! # The two stages of a scalar poll, followed by an unconditional vector reload -/

namespace Lachesis.AllReduce.Poll
open Front Flow

def spin (d a : Nat) : Instr Reg :=
  .spin (.strong .relaxed .sys) (.sp .global) 4 d (.disp a 64 0)
    [(.setp .eq 32 false,d+1,[.reg d,.imm (2^31)])] (d+1) true

def spinRead (ls : List Location) (u : Told) : Record :=
  let c := Cond.cmp .eq 32 false (2^31) true
  ⟨[[.acc ⟨ls,.read (.strong .relaxed .sys) (.test c) (u.own 0)⟩],
    [.acc ⟨ls,.read (.strong .relaxed .sys) (.wait c) (u.own 1)⟩]],[]⟩

variable {e : Env Reg Location} {good : Record → Prop} {T : Track e good}
  {line : Nat → Flow.Line} {N i j pc m a v d : Nat} {b : Regs} {rs : List (Nat × Record)}

private theorem step {s : State} {ls : List Location}
    (addr : s.val e (.disp a 64 0) = some v) (mem : e.bytes (.sp .global) 4 4 v = some ls)
    (d : Nat) (u : Told) (c : Pick) :
    (spin d a).step e s u c = (do
      guard (c.num 0 < 2^32 ∧ (Cond.cmp .eq 32 false (2^31) true).eval (.num (c.num 0)) = some false)
      let x := reply u c 1
      pure (spinRead ls u, ((s.set d x).set (d+1)
        (AluOp.apply (.setp .eq 32 false) [x,2^31])).adv)) := by
  have diff : (Src.imm (2^31)).reg? ≠ some d := by simp [Src.reg?]
  have src : s.val e (.imm (2^31)) = some (2^31) := rfl
  simp only [spin,Instr.step,addr,mem,Cond.loop_cmp (by omega : d+1 ≠ d) diff,
    iter_cmp diff,src,Option.map_some,Option.bind_some,Option.getD_some,Option.bind_eq_bind]
  rfl

theorem wait (p : T.Walk i j pc m b rs)
    (h : OfText e line N 0) (hp : Nat.blt pc N = true)
    (hc : line pc = (none,spin d a)) (addr : opd 0 b (.disp a 64 0) = some v) :
    ∃ x y r, T.Walk i (j+1) (pc+1) m ((d+1,y)::(d,x)::b) (rs ++ [(j,r)]) ∧
      (r = .fail ⟨[],[]⟩ ∧ e.bytes (.sp .global) 4 4 v = none ∨
        ∃ ls u, e.bytes (.sp .global) 4 4 v = some ls ∧ r = spinRead ls u) := by
  cases mem : e.bytes (.sp .global) 4 4 v with
  | some ls =>
    have addr' := p.here.kn.opd h addr
    have can : Can e (T.state j) (spin d a) := by
      refine ⟨.all,⟨fun _ => 2^31,fun _ _ _ => none⟩,?_⟩
      rw [step addr' mem]
      have stop : (Cond.cmp .eq 32 false 2147483648 true).eval (.num 2147483648) = some false := by
        rw [Cond.eval_cmp]; decide
      simp [stop]
    obtain ⟨u,c,took⟩ := T.took (p.here.fetch h hp hc) can
    rw [step addr' mem] at took
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq] at took
    obtain ⟨_,-,hr,hs⟩ := took
    refine ⟨reply u c 1, AluOp.apply (.setp .eq 32 false) [reply u c 1,2^31],_,⟨p.path.act (p.live h hp) hr.symm,?_⟩,.inr ⟨ls,u,rfl,rfl⟩⟩
    rw [←hs]
    exact ((p.here.set _ _).set _ _).next
  | none =>
    obtain ⟨c,hr,hs⟩ := broken p h hp hc (fun s kn u c => by
      simp only [spin,Instr.step,kn.opd h addr,Option.bind_eq_bind,Option.bind_some,
        mem,Option.bind_none])
    let V := fun r => c.num ([d,d+1].idxOf r)
    refine ⟨V d,V (d+1),_,⟨p.path.act (p.live h hp) hr,?_⟩,.inl ⟨rfl,rfl⟩⟩
    rw [hs]
    refine ⟨p.here.next.pc,p.here.mt,?_,trivial⟩
    intro r y hy
    change (if r ∈ [d,d+1] then some (V r) else (T.state j).regs r) = _
    by_cases ea : r = d+1
    · simp [ea] at hy ⊢
      exact hy
    rw [lookup_ne ea] at hy
    by_cases eb : r = d
    · simp [eb] at hy ⊢
      exact hy
    rw [lookup_ne eb] at hy
    simp [ea,eb,p.here.kn hy]

end Lachesis.AllReduce.Poll
