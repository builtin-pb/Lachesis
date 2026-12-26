import Kernels.GemmFp4.Before
import Kernels.GemmFp4.Worlds

/-! # Which registers are known at barrier 2 -/
namespace Lachesis.GemmFp4
open Front Static Warp
open Flow (Term Valuation State)
set_option maxRecDepth 100000
set_option maxHeartbeats 3500000

def Role.gate (r : Role) : Nat := if r.w = 4 then 378 else 644
def Role.ahead (r : Role) : Nat := if r.w = 4 then 377 else if r.w = 0 then 643 else 641

/-- What the walk asks for at the gate. -/
def Role.asked (r : Role) : List Nat :=
  if r.w = 4 then [35,50,87] else [35,46,47,74,76,97,102,110]

/-- What stands there: every register a number, but the thread's index and its warp. -/
def Role.stands (r : Role) : World :=
  let a := r.rank * 16777216 + 1024
  let known : Nat → Term := fun
    | 35 => .lit a | 46 => .var V.tid | 47 => r.warp | 50 => .lit r.w | 74 | 76 => .lit r.rank | 87 => .lit (a+80)
    | 97 => .lit (a+88) | 102 => .lit (a+96) | _ => .lit (1 - r.rank)
  r.asked.map fun d => (d,some (known d))

noncomputable def Role.way (r : Role) : Option Leg :=
  walk (r.config false true false) (text.program.body[·]?) r.ahead r.asked 800 0 (initial r.start)

deriving instance DecidableEq for Static.Entry

/-- The walk to the gate is the start of the head's. -/
noncomputable def Role.opens (r : Role) : Bool :=
  if r.w = 5 then true else match r.way with
  | none => false
  | some g => g.next == r.gate && decide (g.regs = r.stands) && g.owed.facts.all r.legs.head.owed.facts.contains &&
    g.owed.cuts.all r.legs.head.owed.cuts.contains && decide (r.legs.head.log.take g.log.length = g.log) &&
    ((r.legs.head.log[g.log.length]?).any fun a => a.pc == r.gate && a.op.isSome) &&
    g.log.all (fun a => a.pc != 378 && a.pc != 644) &&
    (r.w != 0 || (g.log.any fun a => a.pc == 643 && a.op.isSome))

theorem Role.Ok.opens {r : Role} (ok : r.Ok) : r.opens = true := by by_roles ok

variable {ℓ : KLaunch} {t : Thread ℓ} {win : Bool}

/-- The head's slots, by their lines. -/
theorem tape_head (t : Thread ℓ) (win : Bool) {m : Nat} (hm : m < (role t win).legs.head.log.length) :
    (tape t win)[m]? = ((role t win).legs.head.log[m]?).map (·.slot (⟨0,0,0,0,·⟩) ((role t win).config false true false)
      (rho ℓ (rank t) (kind t) t.2.val (pair t) 0 0)) := by
  rw [tape,Nest.tape,List.append_assoc,List.getElem?_append_left (by simpa [Role.nest,Leg.slots] using hm)]
  simp only [Role.nest,Leg.slots,List.getElem?_map]; rfl

/-- The two gates at barrier 2. -/
theorem site378 : text.program.body[378]? = some (none,.bar (.imm 2) (.imm 160) .sync) := by by_reduction
theorem site644 : text.program.body[644]? = some (none,.bar (.imm 2) (.imm 160) .sync) := by by_reduction

/-- The place of the gate. -/
def gate (t : Thread ℓ) : Spot := ⟨0,0,0,0,(role t true).gate⟩

/-- **A thread whose records before the gate are known stands at the gate** with what the walk says. -/
theorem gate_at (h : Contract ℓ text.program) (ha : ℓ.Admits text.program) (t : Thread ℓ) (win : Bool) (ne : kind t ≠ 5) : ∃ n : Nat, ∃ c : Slot, (tape t win)[n]? = some c ∧ c.spot = gate t ∧ c.op.isSome ∧
    (∀ m < n, ∀ b : Slot, (tape t win)[m]? = some b → b.spot.pc ≠ 378 ∧ b.spot.pc ≠ 644) ∧
    (kind t = 0 → ∃ j < n, ∃ b, (tape t win)[j]? = some b ∧ b.spot.pc = 643 ∧ b.op.isSome) ∧
    ∀ {rs : List (StepOut Loc)} (x : Flow.Tape ((ℓ.prog text.program).env t) rs), x.st 0 = ((ℓ.prog text.program).env t).start →
      (∀ m < n, ∀ a : Slot, (tape t win)[m]? = some a → a.Good x m) →
      (x.st n).pc = (role t true).gate ∧
        FitsFields (rho ℓ (rank t) (kind t) t.2.val (pair t) 0 0) (role t true).stands (x.st n) := by
  have h' := h.ranges ha t win
  have ok := h'.role
  have way := ok.opens
  rw [Role.opens,ite_eq_right (show (role t win).w ≠ 5 from ne)] at way
  cases hg : (role t win).way with
  | none => rw [hg] at way; cases way
  | some g =>
  rw [hg] at way
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at way
  obtain ⟨⟨⟨⟨⟨⟨⟨next,regs⟩,facts⟩,cuts⟩,same⟩,last⟩,prior⟩,alloc⟩ := way
  obtain ⟨a,ha,la⟩ := (Option.any_eq_true _ _).mp last
  simp only [Bool.and_eq_true,beq_iff_eq] at la
  have lt : g.log.length < (role t win).legs.head.log.length := (List.getElem?_eq_some_iff.mp ha).1
  let slot := fun a : Entry => a.slot (⟨0,0,0,0,·⟩) ((role t win).config false true false) (rho ℓ (rank t) (kind t) t.2.val (pair t) 0 0)
  have pre {j : Nat} (hj : j < g.log.length) : (tape t win)[j]? = some (slot g.log[j]) := by
    rw [tape_head t win (hj.trans lt),← List.getElem?_take_of_lt hj, same,List.getElem?_eq_getElem hj]; rfl
  refine ⟨g.log.length,slot a,by rw [tape_head t win lt,ha]; rfl,by simp only [slot,Entry.slot,la.1]; rfl,la.2,?_,?_,fun {rs} x start good => ?_⟩
  · intro m hm b hb
    obtain rfl := Option.some.inj (hb.symm.trans (pre hm))
    simpa only [slot,Entry.slot,Bool.and_eq_true,bne_iff_ne] using List.all_eq_true.mp prior _ (List.getElem_mem hm)
  · intro zero
    rw [show (role t win).w = 0 from zero, bne_self_eq_false, Bool.false_or] at alloc
    obtain ⟨b,mem,f⟩ := List.any_eq_true.mp alloc
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem
    simp only [Bool.and_eq_true,beq_iff_eq] at f
    exact ⟨j,hj,_,pre hj,f.1,f.2⟩
  have paid : g.owed.Paid (rho ℓ (role t win).rank (role t win).w t.2.val (pair t) 0 0) := by
    have j := ok.joined
    simp only [Legs.joined,Bool.and_eq_true] at j
    have bra := h'.branches
    rw [← ok.crossed.2] at bra
    refine ⟨fun p hp => bra.head p ?_,fun p hp => h'.head_names p ?_⟩
    · exact List.contains_iff_mem.mp (List.all_eq_true.mp facts p hp)
    exact List.contains_iff_mem.mp (List.all_eq_true.mp j.1.1.2 p (List.contains_iff_mem.mp (List.all_eq_true.mp cuts p hp)))
  have on := h.start t win
  rw [← start] at on
  have F := Leg.follows (x := x) (k := 0) (cfg := (role t win).config false true false) (c := ⟨0,(role t win).start⟩) (h.window t).symm size
    hg paid (place := (⟨0,0,0,0,·⟩)) (fun _ => rfl) on
  have := F.2 fun m b hb => by
    rw [Nat.zero_add]
    have hm : m < g.log.length := by simpa [Leg.slots] using (List.getElem?_eq_some_iff.mp hb).1
    refine good m hm b ?_
    rw [tape_head t win (hm.trans lt),← hb,Leg.slots,List.getElem?_map,← same,List.getElem?_take,ite_eq_left hm]; rfl
  simp only [Leg.slots,List.length_map,Nat.zero_add,next,regs] at this
  exact this

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.gate_at
