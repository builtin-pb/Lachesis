import Kernels.AllReduce.Entry
import Kernels.AllReduce.CountEvents
import Proofs.Kit.Loops

/-! # The two reads of the counter

Zero is a witness for the spin's looping input. The final value is determined later from the counter's releases, and neither stage changes the registers used for the rewrite. -/

namespace Lachesis.AllReduce.Norm
open Front Lachesis.Flow

def countRead (κ n : Nat) (u : Told) : Record :=
  let c := Cond.cmp .lt 32 false n true
  let ls := heapBytes κ 8 32 4
  ⟨[[.acc ⟨ls,.read (.strong .relaxed .sys) (.test c) (u.own 0)⟩],
    [.acc ⟨ls,.read (.strong .relaxed .sys) (.wait c) (u.own 1)⟩]],[]⟩

private def countOp : Instr Reg :=
  .spin (.strong .relaxed .sys) (.sp .global) 4 416 (.disp 29 64 32)
    [(.setp .lt 32 false,417,[.reg 416,.reg 415])] 417 true

variable {e : Env Reg Location} {good : Record → Prop} {T : Track e good}
  {i j m κ n a : Nat} {b : Regs} {rs : Actions}

private theorem step {s : State}
    (addr : s.val e (.disp 29 64 32) = some a)
    (mem : e.bytes (.sp .global) 4 4 a = some (heapBytes κ 8 32 4))
    (size : s.val e (.reg 415) = some n) (u : Told) (c : Pick) :
    countOp.step e s u c = (do
      guard (c.num 0 < 2^32 ∧ (Cond.cmp .lt 32 false n true).eval (.num (c.num 0)) = some false)
      let x := reply u c 1
      pure (countRead κ n u, ((s.set 416 x).set 417
        (AluOp.apply (.setp .lt 32 false) [x,n])).adv)) := by
  have diff : (Src.reg 415).reg? ≠ some (416 : Nat) := by decide
  simp only [countOp,Instr.step,addr,mem,Cond.loop_cmp (by decide : (417:Nat) ≠ 416) diff,
    iter_cmp diff,size,Option.map_some,Option.bind_some,Option.getD_some,Option.bind_eq_bind]
  rfl

theorem read_count (p : T.Walk i j Site.countWait m b rs)
    (h : OfText e normText.line Site.normEnd 0)
    (addr : opd 0 b (.disp 29 64 32) = some a)
    (mem : e.bytes (.sp .global) 4 4 a = some (heapBytes κ 8 32 4))
    (size : opd 0 b (.reg 415) = some n) (lo : 0 < n) (hi : n < 2^32) :
    ∃ u x y, T.Walk i (j+1) 402 m ((417,y)::(416,x)::b) (rs ++ [(j,countRead κ n u)]) := by
  have act := step (p.here.kn.opd h addr) mem (p.here.kn.opd h size)
  have can : Can e (T.state j) countOp := by
    refine ⟨.all,⟨fun _ => 0,fun _ _ _ => none⟩,?_⟩
    rw [act]
    have stop : (Cond.cmp .lt 32 false n true).eval (.num 0) = some false := by
      rw [History.count_test hi (by decide)]
      simp [Nat.ne_of_gt lo]
    simp [stop]
  obtain ⟨u,c,took⟩ := T.took (p.here.fetch h rfl rfl) can
  change countOp.step e (T.state j) u c = _ at took
  rw [act] at took
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at took
  obtain ⟨_,-,hr,hs⟩ := took
  refine ⟨u,reply u c 1,AluOp.apply (.setp .lt 32 false) [reply u c 1,n],
    p.path.act (p.live h rfl) hr.symm,?_⟩
  rw [←hs]
  exact ((p.here.set _ _).set _ _).next

end Lachesis.AllReduce.Norm
