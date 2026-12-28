import Kernels.FA4Backward.Main.Rounds

/-! # One register request per thread

Use the launch's warpgroup word and participant mask, as in
FA4Causal.RulesMeet. The join follows a full warp meeting. The
instruction leaves the cluster counter and registers alone.

S:46453–57 requires a common instruction for all four warps. The
front end erases the numerical request (SURFACE, D-SMR), so these
lemmas concern participation, not the available register pool.
-/

namespace Lachesis.Backward.Main
open Front Setup Script Lachesis.Flow

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {t : S.Thread} {n pc m k : Nat}
    {b : Regs} {f : List Act} {done : List Record → Prop} {log : List Record}

theorem Active.wg (h : Active D t) :
    (S.prog.env t).wg = some (some t.1.val,.wg (block t) (tid t / 128)) ∧
    (S.prog.env t).tid % wgThreads = tid t % 128 ∧
    (S.prog.env t).wgLanes = 2^128 - 1 := by
  have raw : (S.prog.env t).wgLanes =
      (((List.range 128).filter fun i =>
        decide (tid t / 128 * 128 + i < (job t).ℓ.nthreads)).map (2 ^ ·)).sum := by
    obtain ⟨κ,c,i⟩ := t
    simp only [Launches.prog]
    split <;> rfl
  have hi := (D.main_bounds t h.launch).1
  rw [raw,h.threads,List.filter_eq_self.2 (by
    intro i hi'
    rw [decide_eq_true_eq]
    have : i < 128 := List.mem_range.mp hi'
    omega)]
  refine ⟨?_,?_,by decide +kernel⟩
  all_goals
    obtain ⟨κ,c,i⟩ := t
    simp only [Launches.prog]
    split <;> rfl

def regJoin (t : S.Thread) (pc : Nat) (u : Told) : List (List (Ev Place)) :=
  [[.acc ⟨[(some t.1.val,.wg (block t) (tid t / 128))],
    .rmw .weak (.wg pc (tid t % 128) (2^128-1)) none (u.own 2)⟩]]

theorem registers (h : Active D t)
    (hp : Nat.blt pc 3164 = true) (hc : backward.line pc = (none,.setmaxnreg))
    (cont : ∀ u, (script t done).Walk t (round k) n (pc+1) (m+1) b f
      (sync t m pc 0 false u (regJoin t pc u) :: log)) :
    (script t done).Walk t (round k) (n+1) pc m b
      (together t pc false (regJoin t pc) :: f) log := by
  refine collective (K':=round k) h hp hc rfl false (regJoin t pc)
    (fun _ => simple_access) ?_ cont
  intro s hs
  refine ⟨s,hs.next,?_⟩
  intro u v
  simp only [Instr.step,h.wg.1,h.wg.2.1,h.wg.2.2,hs.pc,regJoin,
    Option.bind_eq_bind,Option.bind_some]

/-- Group zero reduces dQ. Groups one and two compute. The remaining
four warps decrease their registers together before role dispatch. -/
def regPC (g : Nat) := if g = 3 then 133 else if g = 0 then 2879 else 1613

/-- The tests at 131, 1610–11 and 2877 all depend only on the group.
In particular, subtracting four in the middle test wraps for group zero.
The three branch targets here skip PCs 133, 1613 and 2879 respectively. -/
theorem reg_guards : ∀ w < 16,
    AluOp.apply (.setp .lt 32 false) [w,12] = ind (regPC (w/4) ≠ 133) ∧
    AluOp.apply (.setp .gt 32 false) [AluOp.apply (.add 32) [w,4294967292],7] =
      ind (regPC (w/4) ≠ 1613) ∧
    AluOp.apply (.setp .gt 32 false) [w,3] = ind (regPC (w/4) ≠ 2879) := by
  decide +kernel

theorem reg_sites :
    ((List.range 3164).filter fun p => (backward.line p).2 matches .setmaxnreg) =
      [133,1613,2879] ∧
    ∀ g < 4, backward.line (regPC g) = (none,.setmaxnreg) := by
  decide +kernel

/-- Exactly one lane of the block occupies any given bit of this
group. This also holds for the four warps with disjoint roles. -/
theorem Active.wg_seat (h : Active D t) {j : Nat} (hj : j < 128) :
    ∃! u : S.Thread, Active D u ∧ block u = block t ∧
      tid u / 128 = tid t / 128 ∧ tid u % 128 = j := by
  have hi := (D.main_bounds t h.launch).1
  have small : 128*(tid t/128)+j < (job t).ℓ.nthreads := by rw [h.threads]; omega
  let u : S.Thread := ⟨t.1,t.2.1,⟨_,small⟩⟩
  have ht : tid u = 128*(tid t/128)+j := rfl
  refine ⟨u,⟨⟨h.launch⟩,rfl,by omega,by omega⟩,?_⟩
  rintro v ⟨hv,hb,hg,hj'⟩
  exact Setup.thread_ext (hv.launch.trans h.launch.symm) hb (by omega)

end Lachesis.Backward.Main

#print axioms Lachesis.Backward.Main.registers
#print axioms Lachesis.Backward.Main.reg_guards
#print axioms Lachesis.Backward.Main.reg_sites
#print axioms Lachesis.Backward.Main.Active.wg_seat
