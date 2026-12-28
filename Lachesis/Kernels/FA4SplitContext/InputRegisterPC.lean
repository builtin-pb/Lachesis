import Kernels.FA4SplitContext.FBranch

/-! # Register budget changes and the dispatch guards

A thread cannot return to a change once it has gone past it.
Reaching one of the three instructions requires passing its warp
test. This argument uses neither a successful wait nor an exit. -/

namespace Lachesis.FA4SplitContext.Tile.Input.Reg
open Front Flow Combine.Control
open Dispatch (Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record} {i n : Nat}

def site (group : Nat) : Nat :=
  if group < 2 then 2166 else if group = 2 then 3322 else 180

def part (pc : Nat) : Nat :=
  if Nat.beq pc 5309 || Nat.beq pc 5310 || Nat.ble pc 180 then 0 else if Nat.ble pc 2166 then 1
  else if Nat.ble pc 3322 then 2 else 3

private def change : Instr Front.Reg → Bool
  | .setmaxnreg => true
  | _ => false

private def linear (pc : Nat) :=
  [179,180,2165,2166,3321,3322].contains pc

private noncomputable def check (pc : Nat) :=
  let op := (lineAt pc).2
  (!change op || [180,2166,3322].contains pc) &&
    (targets pc 5311 op).all (fun q =>
      ((Nat.beq pc 5308 && Nat.beq q 5309) || Nat.ble (part pc + (change op).toNat) (part q)) &&
      (!linear q || Nat.beq q (pc+1)))

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 65536 in
private theorem checked :
    (List.range 5311).all check = true := by decide +kernel

private theorem edge (H : History c S p f a) (ht : t.1.val = 1)
    (h : Next (S.prog.env t) s r z) :
    ((lineAt s.pc).2 = .setmaxnreg → s.pc=180 ∨ s.pc=2166 ∨ s.pc=3322) ∧
    part s.pc + (change (lineAt s.pc).2).toNat ≤ part z.pc ∧
    (linear z.pc → z.pc = s.pc+1) := by
  obtain ⟨lt,_,mem,_⟩ := decoded_step H ht h
  have chk := List.all_eq_true.mp checked s.pc (List.mem_range.mpr lt)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp chk
  obtain ⟨l,q⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp b _ mem)
  refine ⟨fun ch => ?_,?_,fun straight => ?_⟩
  · simp [ch,change] at a
    exact a
  · rcases Bool.or_eq_true_iff.mp l with prev|l
    · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp prev
      have bad := inside H ht h (by rw [Nat.beq_eq.mp a]; rfl)
      rw [Nat.beq_eq.mp b] at bad
      contradiction
    exact Nat.ble_eq.mp l
  rw [straight,Bool.not_true,Bool.false_or] at q
  exact Nat.eq_of_beq_eq_true q

theorem mono (H : History c S p f a) (ht : t.1.val = 1)
    (h : Next (S.prog.env t) s r z) : part s.pc ≤ part z.pc :=
  (Nat.le_add_right _ _).trans (edge H ht h).2.1

theorem strict (H : History c S p f a) (ht : t.1.val = 1)
    (h : Next (S.prog.env t) s r z) (adj : (lineAt s.pc).2 = .setmaxnreg) :
    part s.pc < part z.pc := by
  have l := (edge H ht h).2.1
  rw [adj] at l
  exact l

private def early : Live := ⟨142,179,180,fun w => if w < 12 then 1 else 0⟩

private theorem initial {w : Nat} (hw : w < 16) :
    Live.birth Visit.gates w early := by
  have g : (List.range 16).all (fun x => Live.birth Visit.gates x early) := by
    decide +kernel
  exact List.all_eq_true.mp g _ (List.mem_range.mpr hw)

private theorem soft {w : Nat} (hw : w < 16)
    (mem : 2165 ∈ Visit.edges w 2164 (lineAt 2164)) : w < 8 := by
  have g : (List.range 16).all (fun x =>
      !(Visit.edges x 2164 (lineAt 2164)).contains 2165 || Nat.blt x 8) := by
    decide +kernel
  have ok := List.all_eq_true.mp g _ (List.mem_range.mpr hw)
  simpa [mem,Nat.blt_eq] using ok

private theorem fix {w : Nat} (hw : w < 16)
    (mem : 3321 ∈ Visit.edges w 3320 (lineAt 3320)) : w / 4 = 2 := by
  have g : (List.range 16).all (fun x =>
      !(Visit.edges x 3320 (lineAt 3320)).contains 3321 || Nat.beq (x/4) 2) := by
    decide +kernel
  have ok := List.all_eq_true.mp g _ (List.mem_range.mpr hw)
  simpa [mem,Nat.beq_eq] using ok

private structure Reach (w : Nat) (s : State) : Prop where
  bodyPc : body s.pc
  gates : Live.Known Visit.gates w s
  test : s.pc=179 → w<12 → s.regs 142=some 1
  high : s.pc=180 → 12≤w
  low : s.pc=2165 ∨ s.pc=2166 → w<8
  mid : s.pc=3321 ∨ s.pc=3322 → w/4=2

private theorem Reach.next (H : History c S p f a) (ht : t.1.val = 1)
    (R : Reach (t.2.2.val/32) s) (h : Next (S.prog.env t) s r z) :
    Reach (t.2.2.val/32) z := by
  have hw : t.2.2.val/32<16 := by have := (limits H ht).2; omega
  have straight := (edge H ht h).2.2
  have follow := Visit.follow H ht R.gates h
  refine ⟨inside H ht h R.bodyPc, Live.propagate H ht Visit.closed
    (Visit.births hw) R.bodyPc R.gates h, ?_, ?_, ?_, ?_⟩
  · intro pc lt
    have eq := straight (by rw [pc]; rfl)
    have here := Live.born H ht h R.gates (initial hw)
      (show 179 = s.pc+1 by omega) (by omega)
    change z.regs 142 = some (if t.2.2.val/32 < 12 then 1 else 0) at here
    rwa [if_pos lt] at here
  · intro pc
    have eq := straight (by rw [pc]; rfl)
    have at_ : s.pc=179 := by omega
    by_contra! bad
    have code : (S.prog.env t).code[s.pc]? = some (some (142,true),.bra 181) := by
      rw [at_]
      exact (Tile.text H ht).code rfl
    have yes : Guard.eval (S.prog.env t) s (some (142,true)) = some true := by
      simp [Guard.eval,TState.val,R.test at_ bad]
    have can : Can (S.prog.env t) s (.bra 181) := ⟨.all,.all,_,_,rfl⟩
    obtain ⟨_,_,did⟩ := took code yes (real h (can.valid code yes))
    cases did
    cases pc
  · rintro (pc|pc) <;> have eq := straight (by rw [pc]; rfl)
    · rw [pc,show s.pc=2164 by omega] at follow
      exact soft hw follow
    exact R.low (Or.inl (by omega))
  rintro (pc|pc) <;> have eq := straight (by rw [pc]; rfl)
  · rw [pc,show s.pc=3320 by omega] at follow
    exact fix hw follow
  exact R.mid (Or.inl (by omega))

theorem atSite (ht : t.1.val=1) (path : Corr.Route H t i s n z)
    (seed : s.pc=31) (kn : Knows s (baseRegs c t.2.2.val t.2.1.val (t.2.2.val/32)))
    {y : State} (step : Next (S.prog.env t) z r y) (ch : (lineAt z.pc).2 = .setmaxnreg) :
    z.pc = site (t.2.2.val/128) := by
  have base : Reach (t.2.2.val/32) s := by
    refine ⟨by rw [seed]; rfl,Visit.seed seed kn,?_,?_,?_,?_⟩ <;> omega
  have r : Reach (t.2.2.val/32) z := by
    clear seed kn ch step
    induction path with
    | done => exact base
    | step h _ _ ih => exact ih (base.next H ht h)
  unfold site
  rcases (edge H ht step).1 ch with hi|lo|mid
  · have := r.high hi
    split_ifs <;> omega
  · have := r.low (.inr lo)
    split_ifs <;> omega
  have := r.mid (.inr mid)
  split_ifs <;> omega

end Lachesis.FA4SplitContext.Tile.Input.Reg

#print axioms Lachesis.FA4SplitContext.Tile.Input.Reg.atSite
