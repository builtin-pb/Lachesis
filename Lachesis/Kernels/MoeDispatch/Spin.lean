import Proofs.Kit.Loops
import Kernels.MoeDispatch.Entry

/-! # The system-scope wait used by both exchanges

The comparison can fail on the first test, even at wrap. Only the
second load waits. The registers it sets are dead after the poll. -/

namespace Lachesis
open Front Flow Dispatch

def Dispatch.spin (ls : List Location) (phase : Nat) (u : Told) : Record :=
  let c := Cond.cmp .ne 32 true phase true
  ⟨[[.acc ⟨ls,.read (.strong .relaxed .sys) (.test c) (u.own 0)⟩],
    [.acc ⟨ls,.read (.strong .relaxed .sys) (.wait c) (u.own 1)⟩]],[]⟩

def Dispatch.spinOp (d a g : Nat) : Instr Reg :=
  .spin (.strong .relaxed .sys) .generic 4 d (.disp a 64 0)
    [(.setp .ne 32 true,d+1,[.reg d,.reg g])] (d+1) true

namespace AllReduce.Track.Walk
variable {e : Env Reg Location} {good : Record → Prop} {T : Track e good}
  {line : Nat → Flow.Line} {N i j pc m a v d g phase : Nat} {b : Regs} {rs : Actions}
  {ls : List Location}

theorem poll (p : T.Walk i j pc m b rs)
    (h : OfText e line N 0) (hp : Nat.blt pc N = true)
    (hc : line pc = (none,spinOp d a g))
    (addr : opd 0 b (.disp a 64 0) = some v) (mem : e.bytes .generic 4 4 v = some ls)
    (diff : g ≠ d) (src : b.lookup g = some phase) :
    ∃ u x y, T.Walk i (j+1) (pc+1) m ((d+1,y)::(d,x)::b) (rs ++ [(j,spin ls phase u)]) := by
  have ne : (Src.reg g).reg? ≠ some d := by simp [Src.reg?, diff]
  have tag := p.here.kn.opd h (show opd 0 b (.reg g) = some phase from src)
  have step (u : Told) (c : Pick) : (spinOp d a g).step e (T.state j) u c = (do
      guard (c.num 0 < 2^32 ∧ (Cond.cmp .ne 32 true phase true).eval (.num (c.num 0)) = some false)
      let x := reply u c 1
      pure (spin ls phase u, (((T.state j).set d x).set (d+1)
        (AluOp.apply (.setp .ne 32 true) [x,phase])).adv)) := by
    simp only [spinOp,Instr.step,p.here.kn.opd h addr,mem,Cond.loop_cmp (by omega : d+1 ≠ d) ne,
      iter_cmp ne,tag,Option.map_some,Option.bind_some,Option.getD_some,Option.bind_eq_bind]
    rfl
  have can : Can e (T.state j) (spinOp d a g) := by
    have miss : ∃ x < 2^32, (Cond.cmp .ne 32 true phase true).eval (.num x) = some false := by
      by_cases hx : toInt 32 phase = 0
      · exact ⟨1,by decide,by rw [Cond.eval_cmp]; simp only [Cmp.on, hx]; rfl⟩
      · refine ⟨0,by decide,?_⟩
        rw [Cond.eval_cmp]
        simp [Cmp.on,Cmp.test,show toInt 32 0 = 0 by decide,Ne.symm hx]
    obtain ⟨wrong,small,different⟩ := miss
    refine ⟨.all,⟨fun _ => wrong,fun _ _ _ => none⟩,?_⟩
    rw [step]
    change wrong < 4294967296 at small
    simp [guard,small,different]
  obtain ⟨u,c,took⟩ := T.took (p.here.fetch h hp hc) can
  rw [step] at took
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq] at took
  obtain ⟨_,-,hr,hs⟩ := took
  exact ⟨u,_,_,p.path.act (p.live h hp) hr.symm,by rw [← hs]; exact ((p.here.set _ _).set _ _).next⟩

end AllReduce.Track.Walk
end Lachesis
