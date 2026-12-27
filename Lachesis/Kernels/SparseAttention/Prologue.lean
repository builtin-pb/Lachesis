import Kernels.SparseAttention.PrologueInit
import Kernels.SparseAttention.Load
import Proofs.Kit.Flow.Arith
import Proofs.Kit.StepFacts

/-! # Through the first CTA barrier

Two full-mask shuffles identify the warp and the group of four warps.
Warps zero and one elect the initializing lanes. Warp two reserves the
512 columns, reads the handle and relinquishes the allocation permit.
All paths meet at 125. -/

namespace Lachesis.SparseAttention
open Front Flow
variable {k : KLaunch} {d : KDecoded}

namespace Tree

def reserve (t : Thread k) (q : Tree) : Tree :=
  alloc t 118 (barWarp t 119 (fixed 4 [handle t.1] (fun _ => 0) (relinquish t 124 q)))

def prepare (t : Thread k) (q : Tree) : Tree :=
  if wp t = 2 then reserve t q else
  if wp t = 1 then publish t 54 pipelineWords q else
  if wp t = 0 then publish t 17 controlWords q else q

def prologue (t : Thread k) (q : Tree) : Tree :=
  shfl t 4 (wp t % 2^32) (wp t) (shfl t 7 (t.2.val/128 % 2^32) (t.2.val/128)
    (prepare t (bar t 125 .start q)))

end Tree

namespace Walk
variable {t : Thread k} {n : Nat} {q : Tree}

set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option pp.maxSteps 300

/-- The handle check belongs to the read. A zero reply takes the
branch over the trap at 123. -/
private theorem reserve (h : Setup k d)
    (cont : Walk (env k d t) n 125 5 (common t) q) :
    Walk (env k d t) (n+9) 115 2 (common t) (Tree.reserve t q) := by
  have ht := h.ofText t
  have he : (env k d t).elems (.sp .shared) 4 1 (adr 229648) = some [handle t.1] := by
    rw [Env.elems_one, h.handleBytes t]; rfl
  iterate 3 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine alloc h rfl rfl rfl rfl ?_
  refine barWarp h rfl rfl ?_
  refine fixed h (xs := fun _ => 0) rfl rfl rfl he ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken ht rfl rfl rfl (show 1 ≠ 0 by decide) ?_
  refine relinquish h rfl rfl ?_
  refine Go.sel ?_ cont
  repeat' first | refine And.intro rfl ?_ | exact True.intro

private theorem prepare (h : Setup k d)
    (cont : Walk (env k d t) n 126 (initialMeetings t) (common t) q) :
    Walk (env k d t) (n+118) 8 2 (common t) (Tree.prepare t (Tree.bar t 125 .start q)) := by
  have ht := h.ofText t
  have hw := h.warp t
  unfold Tree.prepare
  refine Go.alu ht rfl rfl rfl rfl rfl (a_eq _ _) ?_
  refine Go.bra ht rfl rfl rfl ?_ ?_
  · intro h₂
    have := ind_ne.mp h₂
    have two : wp t = 2 := by omega
    rw [ite_eq_left two]
    rw [initialMeetings, ite_eq_left two] at cont
    have rest := bar h (x := .start) (m := 5) (pc := 125) rfl rfl rfl rfl cont
    refine Go.mono (Go.sel ?_ (reserve h rest)) (by omega)
    repeat' first | refine And.intro rfl ?_ | exact True.intro
  intro h₂
  have := ind_eq.mp h₂
  have ntwo : wp t ≠ 2 := by omega
  rw [ite_eq_right ntwo]
  refine Go.alu ht rfl rfl rfl rfl rfl (a_eq _ _) ?_
  refine Go.bra ht rfl rfl rfl ?_ ?_
  · intro h₁
    have := ind_ne.mp h₁
    have one : wp t = 1 := by omega
    rw [ite_eq_left one]
    rw [initialMeetings, ite_eq_right ntwo, ite_eq_left (by omega : wp t < 2)] at cont
    have rest := bar h (x := .start) (m := 3) (pc := 125) rfl rfl rfl rfl cont
    refine Go.mono (Go.sel ?_ (publish h rest).2) (by omega)
    repeat' first | refine And.intro rfl ?_ | exact True.intro
  intro h₁
  have := ind_eq.mp h₁
  have none : wp t ≠ 1 := by omega
  rw [ite_eq_right none]
  refine Go.alu ht rfl rfl rfl rfl rfl (a_ne _ _) ?_
  refine Go.bra ht rfl rfl rfl ?_ ?_
  · intro h₀
    have := ind_ne.mp h₀
    have nz : wp t ≠ 0 := by omega
    rw [ite_eq_right nz]
    rw [initialMeetings, ite_eq_right ntwo, ite_eq_right (by omega : ¬ wp t < 2)] at cont
    have rest := bar h (x := .start) (m := 2) (pc := 125) rfl rfl rfl rfl cont
    refine Go.mono (Go.sel ?_ rest) (by omega)
    repeat' first | refine And.intro rfl ?_ | exact True.intro
  intro h₀
  have := ind_eq.mp h₀
  have zero : wp t = 0 := by omega
  rw [ite_eq_left zero]
  rw [initialMeetings, ite_eq_right ntwo, ite_eq_left (by omega : wp t < 2)] at cont
  have rest := bar h (x := .start) (m := 3) (pc := 125) rfl rfl rfl rfl cont
  refine Go.mono (Go.sel ?_ (publish h rest).1) (by omega)
  repeat' first | refine And.intro rfl ?_ | exact True.intro

theorem prologue (h : Setup k d)
    (cont : Walk (env k d t) n 126 (initialMeetings t) (common t) q) :
    Walk (env k d t) (n+126) 0 0 (startRegs t) (Tree.prologue t q) := by
  have ht := h.ofText t
  have bound : t.2.val < 2^32 := (h.thread t).trans (by decide)
  have warp : AluOp.apply (.shr 32 false) [t.2.val,5] = wp t := by
    rw [a_shr_div (P := 32) rfl, Nat.mod_eq_of_lt bound]
  have group : AluOp.apply (.shr 32 false) [t.2.val,7] = t.2.val/128 := by
    rw [a_shr_div (P := 128) rfl, Nat.mod_eq_of_lt bound]
  iterate 3 refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl warp ?_
  refine shfl h (v := wp t) (y := wp t) rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (a_low (x := t.2.val) (w := 32) (k := 5) (y := 31)
    rfl (by decide)) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl group ?_
  refine shfl h (v := t.2.val/128) (y := t.2.val/128) rfl rfl rfl ?_
  refine Go.sel ?_ (prepare h cont)
  repeat' first | refine And.intro rfl ?_ | exact True.intro

end Walk
end Lachesis.SparseAttention

#print axioms Lachesis.SparseAttention.Walk.prologue
