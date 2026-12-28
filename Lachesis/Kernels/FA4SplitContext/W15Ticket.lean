import Kernels.FA4SplitContext.FLive
import Kernels.FA4SplitContext.FInspect
import Kernels.FA4SplitContext.W15Atom

/-! # The only lane that can issue the ticket increment -/

namespace Lachesis.FA4SplitContext.W15
open Front Flow Tile
open Dispatch (Record Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record} {i j m : Nat}

private def laneRegs : List Live :=
  [⟨2,31,373,id⟩,⟨313,373,742,id⟩,
   ⟨470,545,547,fun x => if x = 0 then 0 else 1⟩]

private def reaches (pc : Nat) (op : Instr Reg) : Bool :=
  Nat.beq pc 546 || !((Combine.Control.targets pc 5311 op).contains 547)

set_option maxHeartbeats 5600000 in
set_option maxRecDepth 65536 in
private theorem edges :
    (List.range 5309).all (fun pc =>
      let op := (lineAt pc).2
      Live.check laneRegs pc op && reaches pc op && (Nat.blt pc 31 || !op.dsts.contains 35)) = true := by
  decide +kernel

private theorem laneClosed : Live.Closed laneRegs := by
  intro pc hp
  have := List.all_eq_true.mp edges pc (List.mem_range.mpr hp)
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp this).1).1

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 16384 in
private theorem laneBirth {x : Nat} (hx : x < 32) :
    ∀ d ∈ laneRegs, d.hi ≤ 5309 ∧ Live.birth laneRegs x d := by
  have all : (List.range 32).all (fun x =>
      laneRegs.all (fun d => Nat.ble d.hi 5309 && Live.birth laneRegs x d)) = true := by decide +kernel
  intro d hd
  have ok := List.all_eq_true.mp (List.all_eq_true.mp all _ (List.mem_range.mpr hx)) _ hd
  exact ⟨Nat.ble_eq.mp (Bool.and_eq_true_iff.mp ok).1,(Bool.and_eq_true_iff.mp ok).2⟩

variable (ht : t.1.val = 1)
include ht

private theorem can_issue (H : History c S p f a) (reg : Live.Known laneRegs (t.2.2.val%32) s)
    (step : Next (S.prog.env t) s r z) (eq : s.pc = 546) (after : z.pc = 547) :
    t.2.2.val%32 = 0 := by
  by_contra nonzero
  let d : Live := ⟨470,545,547,fun x => if x = 0 then 0 else 1⟩
  have pred := reg d (by simp [d,laneRegs]) (by rw [eq]; rfl)
  change s.regs 470 = some (if t.2.2.val % 32 = 0 then 0 else 1) at pred
  rw [if_neg nonzero] at pred
  have code : (S.prog.env t).code[s.pc]? = some (some (470,true),.bra 549) := by
    rw [eq]; exact (Tile.text H ht).code rfl
  have yes : Guard.eval (S.prog.env t) s (some (470,true)) = some true := by
    simp [Guard.eval,TState.val,pred]
  have can : Can (S.prog.env t) s (.bra 549) := ⟨.all,.all,_,_,rfl⟩
  obtain ⟨_,_,did⟩ := took code yes (Combine.Control.real step (can.valid code yes))
  cases did
  exact (by decide : ¬(549:Nat) = 547) after

private theorem site (path : Corr.Route H t j s m z)
    (reg : Live.Known laneRegs (t.2.2.val%32) s) (ok : Tile.body s.pc)
    (counter : s.regs 35 = some (c.base .counter)) (enter : s.pc = 547 → t.2.2.val%32 = 0)
    (there : z.pc = 547) :
    t.2.2.val%32 = 0 ∧ z.regs 35 = some (c.base .counter) := by
  induction path with
  | done => exact ⟨enter there,counter⟩
  | @step _ s _ _ y _ step _ _ ih =>
    obtain ⟨lt,_,mem,frame⟩ := Tile.decoded_step H ht step
    have bound : 31 ≤ s.pc ∧ s.pc < 5309 := by
      simp only [Tile.body,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq,Bool.and_eq_true,Bool.or_eq_true] at ok
      omega
    have check := List.all_eq_true.mp edges s.pc (List.mem_range.mpr bound.2)
    simp [reaches,Nat.beq_eq,Nat.blt_eq,show ¬ s.pc < 31 by omega] at check
    refine ih (Live.propagate H ht laneClosed (laneBirth (by omega)) ok reg step)
      (Tile.inside H ht step ok) ((frame _ check.2).trans counter) ?_ there
    intro eq
    rw [eq] at mem
    exact can_issue ht H reg step (check.1.2.resolve_right (fun h => h mem)) eq

omit ht in
set_option maxRecDepth 16384 in
theorem ticketEvent (ht : t.1.val = 1) (warp : t.2.2.val / 32 = 15)
    {s₀ : State} (path : Corr.Route H t j s₀ m s) (seed : s₀.pc = 31)
    (kn : Knows s₀ (baseRegs c t.2.2.val t.2.1.val (t.2.2.val/32)))
    {k : Nat} {e : H.E} {b}
    (hpc : s.pc = 547) (line : (S.prog.env t).code[s.pc]? = some (none,Check.addTicket))
    (hr : (H.runs t)[i]? = some r) (step : Next (S.prog.env t) s r z)
    (ev : H.X.ev e = .own t (t,i) k (.acc b)) :
    ∃ v, t.2.2.val=480 ∧ k=0 ∧ b=⟨Tile.words c p.ℓ .counter 0,
      .rmw (.strong (.relaxed,.relaxed) .gpu) (.atom (.alu (.add 32)) [1] 4) (some .ret) v⟩ := by
  have reg : Live.Known laneRegs (t.2.2.val%32) s₀ := by
    intro d hd active
    rw [seed] at active
    simp only [laneRegs,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · exact kn rfl
    all_goals contradiction
  obtain ⟨lzero,ptr⟩ := site ht path reg (by rw [seed]; rfl) (kn rfl) (by omega) hpc
  let env := S.prog.env t
  have loc := (Tile.layout H ht).data .counter (by simp) 0 le_rfl
  have address : s.val env (.disp 35 64 0) = some (c.base .counter) := by
    rw [TState.val,ptr]
    change some (ofInt 64 (↑(c.base .counter)+(0:Int))) = _
    rw [add_zero,ofInt_nat (show c.base .counter < 2^64 from loc.2)]
  have act (u : Told) (d : Pick) :
      Instr.step env s u d Check.addTicket = some
        (⟨[[.acc ⟨Tile.words c p.ℓ .counter 0,.rmw (.strong (.relaxed,.relaxed) .gpu)
          (.atom (.alu (.add 32)) [1] 4) (some .ret) (u.own 0)⟩]],[]⟩,
          (s.set 472 ((u.own 0).loaded 4 (d.num 0))).adv) := by
    have mem : env.bytes (.sp .global) 4 4 (c.base .counter) = _ := loc.1
    simp only [Check.addTicket,Instr.step,address,mem,Option.bind_eq_bind,Option.bind_some]
    rfl
  have can : Can env s Check.addTicket := ⟨.all,.all,_,_,act .all .all⟩
  obtain ⟨u,d,did⟩ := took line rfl (Combine.Control.real step (can.valid line rfl))
  rw [act] at did
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj did)
  obtain ⟨_,j,eq,hit⟩ := H.own ev
  cases eq
  cases k <;> cases j <;> simp [ownAt,hr] at hit
  exact ⟨_,by omega,rfl,hit.symm⟩

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.ticketEvent
