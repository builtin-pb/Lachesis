import Kernels.FA4SplitContext.FInspect
import Kernels.FA4SplitContext.FLive

/-! # The W14 and W15 branches exclude each other's blocks -/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow
open Dispatch (Record)
variable {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {s z : State} {i n : Nat}

private def dispatch : List Live :=
  [⟨43,31,369,id⟩,⟨310,369,370,fun x => if x = 15 then 0 else 1⟩,
   ⟨309,367,368,fun x => if x = 14 then 1 else 0⟩]

private def block14 (pc : Nat) := Nat.ble 744 pc && Nat.blt pc 1360
private def block15 (pc : Nat) := Nat.ble 370 pc && Nat.blt pc 744

set_option maxHeartbeats 9600000 in
set_option maxRecDepth 65536 in
private theorem edges : (List.range 5309).all (fun pc =>
    let op := (lineAt pc).2
    Live.check dispatch pc op &&
      (Combine.Control.targets pc 5311 op).all (fun q =>
        (!block15 q || block15 pc || Nat.beq pc 369) &&
        (!block14 q || block14 pc || (Nat.beq pc 367 || Nat.beq pc 743)))) = true := by
  decide +kernel

private theorem dispatchClosed : Live.Closed dispatch := by
  intro pc hp
  exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp edges pc (List.mem_range.mpr hp))).1

set_option maxHeartbeats 900000 in
set_option maxRecDepth 16384 in
private theorem dispatchBirth {x : Nat} (hx : x < 16) :
    ∀ d ∈ dispatch, d.hi ≤ 5309 ∧ Live.birth dispatch x d := by
  have all : (List.range 16).all (fun x =>
      dispatch.all (fun d => Nat.ble d.hi 5309 && Live.birth dispatch x d)) = true := by
    decide +kernel
  intro d hd
  have ok := List.all_eq_true.mp (List.all_eq_true.mp all _ (List.mem_range.mpr hx)) _ hd
  exact ⟨Nat.ble_eq.mp (Bool.and_eq_true_iff.mp ok).1,(Bool.and_eq_true_iff.mp ok).2⟩

private noncomputable def bypass :=
  match (forward.line 369).2 with
  | .bra q => q
  | _ => 0

private theorem gate (H : History c S p f a) (ht : t.1.val = 1)
    (reg : Live.Known dispatch (t.2.2.val/32) s) (at_ : s.pc=369)
    {r : Record} (step : Next (S.prog.env t) s r z) (entry : block15 z.pc) :
    t.2.2.val/32 = 15 := by
  by_contra no
  let d : Live := ⟨310,369,370,fun x => if x = 15 then 0 else 1⟩
  have pred := reg d (by simp [d,dispatch]) (by rw [at_]; rfl)
  change s.regs 310 = some (if t.2.2.val/32=15 then 0 else 1) at pred
  rw [if_neg no] at pred
  have code : (S.prog.env t).code[s.pc]? = some (some (310,true),.bra bypass) := by
    rw [at_]
    exact (Tile.text H ht).code rfl
  have yes : Guard.eval (S.prog.env t) s (some (310,true)) = some true := by
    simp [Guard.eval,TState.val,pred]
  have can : Can (S.prog.env t) s (.bra bypass) := ⟨.all,.all,_,_,rfl⟩
  obtain ⟨_,_,did⟩ := took code yes (Combine.Control.real step (can.valid code yes))
  cases did
  have off : block15 bypass = false := by decide +kernel
  cases (show false = true from off.symm.trans entry)

private theorem loader_gate (H : History c S p f a) (ht : t.1.val = 1)
    (reg : Live.Known dispatch (t.2.2.val/32) s) (at_ : s.pc=367)
    {r : Record} (step : Next (S.prog.env t) s r z) (entry : block14 z.pc) :
    t.2.2.val/32 = 14 := by
  by_contra no
  let d : Live := ⟨309,367,368,fun x => if x = 14 then 1 else 0⟩
  have pred := reg d (by simp [d,dispatch]) (by rw [at_]; rfl)
  change s.regs 309 = some (if t.2.2.val/32=14 then 1 else 0) at pred
  rw [if_neg no] at pred
  have code : (S.prog.env t).code[s.pc]? = some (some (309,true),.bra 744) := by
    rw [at_]
    exact (Tile.text H ht).code rfl
  have skip : Guard.eval (S.prog.env t) s (some (309,true)) = some false := by
    simp [Guard.eval,TState.val,pred]
  obtain ⟨can,after⟩ := Flow.skip code skip
  obtain ⟨_,rfl⟩ := after _ _ (Combine.Control.real step ⟨_,_,can⟩)
  change block14 (s.pc+1) at entry
  rw [at_] at entry
  contradiction

theorem atDispatch (ht : t.1.val = 1)
    (path : Corr.Route H t i s n z) (seed : s.pc = 31)
    (kn : Knows s (baseRegs c t.2.2.val t.2.1.val (t.2.2.val/32)))
    : (370 ≤ z.pc → z.pc < 744 → t.2.2.val/32 = 15) ∧
      (744 ≤ z.pc → z.pc < 1360 → t.2.2.val/32 = 14) := by
  have reg : Live.Known dispatch (t.2.2.val/32) s := by
    intro d hd active
    rw [seed] at active
    simp only [dispatch,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · exact kn rfl
    all_goals contradiction
  have ok : body s.pc := by rw [seed]; rfl
  suffices h : (block15 z.pc → t.2.2.val/32 = 15) ∧
      (block14 z.pc → t.2.2.val/32 = 14) from
    ⟨fun lo hi => h.1 (Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr lo,Nat.blt_eq.mpr hi⟩),
     fun lo hi => h.2 (Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr lo,Nat.blt_eq.mpr hi⟩)⟩
  have arrival : (block15 s.pc → t.2.2.val/32 = 15) ∧
      (block14 s.pc → t.2.2.val/32 = 14) := by rw [seed]; constructor <;> intro h <;> contradiction
  clear seed kn
  induction path with
  | done => exact arrival
  | @step _ s _ _ y _ h _ _ ih =>
    obtain ⟨lt,_,mem,frame⟩ := decoded_step H ht h
    have bound : s.pc < 5309 := by
      simp only [body,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq,Bool.and_eq_true,Bool.or_eq_true] at ok
      omega
    have lim := (Tile.limits H ht).2
    refine ih (Live.propagate H ht dispatchClosed (dispatchBirth (by omega)) ok reg h)
      (inside H ht h ok) ?_
    have edge := List.all_eq_true.mp edges s.pc (List.mem_range.mpr bound)
    have here := List.all_eq_true.mp (Bool.and_eq_true_iff.mp edge).2 _ mem
    obtain ⟨fifteen,fourteen⟩ := Bool.and_eq_true_iff.mp here
    constructor
    · intro enter
      rw [enter,Bool.not_true,Bool.false_or,Bool.or_eq_true] at fifteen
      exact fifteen.elim arrival.1 fun new => gate H ht reg (Nat.eq_of_beq_eq_true new) h enter
    intro enter
    rw [enter,Bool.not_true,Bool.false_or,Bool.or_eq_true] at fourteen
    rcases fourteen with same|other
    · exact arrival.2 same
    rcases Bool.or_eq_true_iff.mp other with test|jump
    · exact loader_gate H ht reg (Nat.eq_of_beq_eq_true test) h enter
    have code : (S.prog.env t).code[s.pc]? = some (none,.bra 2163) := by
      rw [Nat.eq_of_beq_eq_true jump]
      exact (Tile.text H ht).code rfl
    have can : Can (S.prog.env t) s (.bra 2163) := ⟨.all,.all,_,_,rfl⟩
    obtain ⟨_,_,did⟩ := took code rfl (Combine.Control.real h (can.valid code rfl))
    cases did
    contradiction

end Lachesis.FA4SplitContext.Tile

#print axioms Lachesis.FA4SplitContext.Tile.atDispatch
