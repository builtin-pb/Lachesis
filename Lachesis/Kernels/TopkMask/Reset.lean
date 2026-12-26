import Kernels.TopkMask.Bar
import Kernels.TopkMask.Instructions
import Kernels.TopkMask.RangeMemory
import Proofs.Kit.Flow.Arith

/-! # What clears the buffer

Only the block which took the reset path arrives here. Each thread
with index below 256 clears that bin in all three slots. A barrier
comes between those stores and the zero at byte 3080. -/

namespace Lachesis.TopkMask
open Front Flow

variable {S : Launches}

/-- The access names seen at the thread's instructions. -/
def stateWord (t : S.Thread) (o : Nat) : List (Option Nat × Loc) :=
  (List.range 4).map fun b => (some t.1.val, .heap 0 (3104 * (t.2.1.val / 3) + o + b))

def groupBase (t : S.Thread) (state : Nat) := state + 3104 * (t.2.1.val / 3)

namespace History
variable (H : History S) {t : S.Thread} {state : Nat}

include H in
theorem state_at (hc : Call state t.1.val S.launches[t.1]) {o : Nat}
    (ho : o + 4 ≤ 3104) (hal : o % 4 = 0) :
    groupBase t state + o + 4 < 2^64 ∧
    (S.prog.env t).bytes (.sp .global) 4 4 (groupBase t state + o) = some (stateWord t o) := by
  have ht := lt_of_lt_of_eq t.2.1.isLt hc.nctas
  exact hc.state_bytes H.accepts t.2 (a := t.2.1.val / 3) (by omega) ho hal

end History
namespace Reset
variable {t : S.Thread} {state m : Nat} {bad : Record → Prop}

def leave : Route := Script.put 788 ⟨[[.exit]], []⟩ Script.finish

def release (t : S.Thread) : Route :=
  if t.2.2.val = 0 then
    Script.put 785 ⟨[[.fence (.thread .acqRel .gpu)]], []⟩
      (Script.put 787 (Action.writes (.strong .release .gpu) [stateWord t 3080] [0]) leave)
  else leave

def slot (t : S.Thread) (j : Nat) (next : Route) : Route :=
  Script.put (778+j) (Action.writes .weak [stateWord t (4 * t.2.2.val + 1024*j)] [0]) next

def clear (t : S.Thread) : Route :=
  let q := Bar.sync (S.prog.env t) Site.cleared (release t)
  if t.2.2.val < 256 then slot t 0 (slot t 1 (slot t 2 q)) else q

/-- A signed comparison with zero. -/
theorem nonzero {u : Nat} (hu : u < 1024) :
    AluOp.apply (.setp .ne 32 true) [u,0] = ind (u ≠ 0) := by
  rw [setp_s32 (by omega) (by decide)]
  simp [Cmp.test, ind]

private theorem release_go (H : History S) (hc : Call state t.1.val S.launches[t.1]) :
    Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) 9 781 m [(16,t.2.2.val), (19,groupBase t state)]
      (Bar.sync (S.prog.env t) Site.cleared (release t)) := by
  have h := H.ofText t
  have hu := lt_of_lt_of_eq t.2.2.isLt hc.nthreads
  refine Go.alu (pc := 781) (ns := [t.2.2.val,0]) h rfl rfl rfl rfl rfl (nonzero hu) ?_
  refine Bar.go (pc := Site.cleared) H rfl rfl ?_
  refine Go.bra (pc := 783) (w := ind (t.2.2.val ≠ 0)) h rfl rfl rfl ?_ ?_
  · intro hw
    have hn : t.2.2.val ≠ 0 := by by_contra eq; exact hw (ind_zero (not_not.mpr eq))
    rw [release, ite_eq_right hn]
    exact Bar.exit h
  · intro hw
    have hz : t.2.2.val = 0 := by
      by_contra ne
      rw [ind_one ne] at hw
      contradiction
    rw [release, ite_eq_left hz]
    obtain ⟨bnd, mem⟩ := H.state_at hc (o := 3080) (by decide) rfl
    have lt : groupBase t state + 3080 < 2^64 := by omega
    have addr := (a_add (w := 64) (x := groupBase t state) (y := 3080)).trans
      (Nat.mod_eq_of_lt lt)
    refine Go.alu (pc := 784) (ns := [groupBase t state,3080]) h rfl rfl rfl rfl rfl addr ?_
    refine Action.fence (pc := 785) (tag := some 785) h rfl rfl Script.puts ?_
    refine Go.alu (pc := 786) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
    have elem : (S.prog.env t).elems (.sp .global) 4 1 (groupBase t state + 3080) =
        some [stateWord t 3080] := by rw [Env.elems_one, mem]; rfl
    refine Action.store (pc := 787) (vs := [0]) (tag := some 787)
      h rfl rfl ?_ rfl elem Script.puts (Bar.exit h)
    change some (ofInt 64 (((groupBase t state + 3080 : Nat) : Int) + 0)) = _
    rw [Int.add_zero, ofInt_nat lt]

private theorem slot_go {n j : Nat} {tail : Route} (H : History S)
    (hc : Call state t.1.val S.launches[t.1]) (hu : t.2.2.val < 256) (hj : j < 3)
    {b : Regs} (base : b.lookup 566 = some (groupBase t state + 4 * t.2.2.val))
    (zero : b.lookup 567 = some 0)
    (cont : Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) n (778+j+1) m b tail) :
    Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) (n+1) (778+j) m b (slot t j tail) := by
  have line : text.line (778+j) = (none, .st .weak (.sp .global) 4
      (.disp 566 64 (1024 * j)) [.reg 567]) := by
    rcases j with _|_|_|j
    all_goals first | rfl | omega
  obtain ⟨bnd, mem⟩ := H.state_at hc (o := 4 * t.2.2.val + 1024*j) (by omega) (by omega)
  have elem : (S.prog.env t).elems (.sp .global) 4 1
      (groupBase t state + (4 * t.2.2.val + 1024*j)) =
      some [stateWord t (4 * t.2.2.val + 1024*j)] := by rw [Env.elems_one, mem]; rfl
  refine Action.store (pc := 778+j) (vs := [0]) (tag := some (778+j))
    (H.ofText t) (Nat.blt_eq.mpr (by unfold Site.length; omega)) line ?_ ?_ elem Script.puts cont
  · simp only [opd, base]
    exact congrArg some (ofInt_add (by omega) (by omega))
  · simp [vals, opd, zero]

theorem clear_go (H : History S) (hc : Call state t.1.val S.launches[t.1]) :
    Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) 17 773 m
      [(16,t.2.2.val), (18,groupBase t state), (19,groupBase t state)] (clear t) := by
  have h := H.ofText t
  have hu := lt_of_lt_of_eq t.2.2.isLt hc.nthreads
  have gt : AluOp.apply (.setp .gt 32 false) [t.2.2.val,255] = ind (255 < t.2.2.val) := by
    rw [a_gtu, Nat.mod_eq_of_lt (by omega : t.2.2.val < 2^32)]
    rfl
  refine Go.alu (pc := 773) (ns := [t.2.2.val,255]) h rfl rfl rfl rfl rfl gt ?_
  refine Go.bra (pc := 774) (w := ind (255 < t.2.2.val)) h rfl rfl rfl ?_ ?_
  · intro hw
    have hn : ¬t.2.2.val < 256 := fun h => hw (ind_zero (by omega))
    rw [clear, ite_eq_right hn]
    exact Go.sel (by exact ⟨rfl, rfl, trivial⟩) ((release_go H hc).mono (by decide))
  · intro hw
    have ht : t.2.2.val < 256 := by
      by_contra ne
      rw [ind_one (by omega : 255 < t.2.2.val)] at hw
      contradiction
    rw [clear, ite_eq_left ht]
    obtain ⟨bnd, _⟩ := H.state_at hc (o := 4*t.2.2.val) (by omega) (by omega)
    have wide : AluOp.apply (.mulWide 32 false) [t.2.2.val, 4] = 4*t.2.2.val :=
      (a_wide (by omega) (by decide)).trans (Nat.mul_comm ..)
    refine Go.alu (pc := 775) (ns := [t.2.2.val,4]) h rfl rfl rfl rfl rfl wide ?_
    refine Go.alu (pc := 776) (ns := [groupBase t state,4*t.2.2.val]) h rfl rfl rfl rfl rfl
      ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
    refine Go.alu (pc := 777) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
    refine slot_go (j := 0) H hc ht (by decide) rfl rfl ?_
    refine slot_go (j := 1) H hc ht (by decide) rfl rfl ?_
    refine slot_go (j := 2) H hc ht (by decide) rfl rfl ?_
    exact Go.sel (by exact ⟨rfl, rfl, trivial⟩) (release_go H hc)

end Reset
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.Reset.clear_go
