import Proofs.Snapshot.Fp4Gemm.Front
import Proofs.Snapshot.Fp4Gemm.ByRoles
import Proofs.Snapshot.Fp4Gemm.Static.Worlds

/-! # The gate before the address is loaded

Until it loads Tensor Memory's address a thread's records are known. Its gate is the line just before: barrier 2, or for a
loader, which loads none, its last arrival at the cluster's barrier. A walk to the gate says which registers hold what there. -/
namespace Lachesis.Fp4
open Front Static Project Warp
open Flow (Term Valuation State)

/-- The gate's line, and the last line passed before it. -/
def Role.gate (r : Role) : Nat := if r.w = 5 then 125 else if r.w = 4 then 378 else 644
def Role.ahead (r : Role) : Nat := if r.w = 5 then 124 else if r.w = 4 then 377 else if r.w = 0 then 643 else 641

/-- What the walk asks for at the gate. -/
def Role.asked (r : Role) : List Nat :=
  if r.w = 5 then [50] else if r.w = 4 then [35,50,87] else [35,46,47,74,76,97,102,110]

/-- What stands there: every register a number, but the thread's index and its warp. -/
def Role.stands (r : Role) : World :=
  let a := r.rank * 16777216 + 1024
  let known : Nat → Term := fun
    | 35 => .lit a | 46 => .var V.tid | 47 => r.warp | 50 => .lit r.w | 74 | 76 => .lit r.rank | 87 => .lit (a+80)
    | 97 => .lit (a+88) | 102 => .lit (a+96) | _ => .lit (1 - r.rank)
  r.asked.map fun d => (d,some (known d))

noncomputable def Role.way (r : Role) : Option Leg :=
  walk (r.config false true false) (program.body[·]?) r.ahead r.asked 800 0 (initial r.start)

deriving instance DecidableEq for Static.Entry

/-- The walk to the gate is the start of the head's. -/
noncomputable def Role.opens (r : Role) : Bool := match r.way with
  | none => false
  | some g => g.next == r.gate && decide (g.regs = r.stands) && g.owed.facts.all r.legs.head.owed.facts.contains &&
    g.owed.cuts.all r.legs.head.owed.cuts.contains && decide (r.legs.head.log.take g.log.length = g.log) &&
    (r.legs.head.log[g.log.length]?).any fun a => a.pc == r.gate && a.op.isSome

theorem Role.Ok.opens {r : Role} (ok : r.Ok) : r.opens = true := by by_roles ok

variable {ℓ : KLaunch} {t : Thread ℓ} {win : Bool}

/-- The head's slots, by their lines. -/
theorem tape_head (t : Thread ℓ) (win : Bool) {m : Nat} (hm : m < (role t win).legs.head.log.length) :
    (tape t win)[m]? = ((role t win).legs.head.log[m]?).map (·.slot (⟨0,0,0,0,·⟩) ((role t win).config false true false)
      (rho ℓ (rank t) (kind t) t.2.val (pair t) 0 0)) := by
  rw [tape,Nest.tape,List.append_assoc,List.getElem?_append_left (by simpa [Role.nest,Leg.slots] using hm)]
  simp only [Role.nest,Leg.slots,List.getElem?_map]; rfl

/-- The two gates at barrier 2. -/
theorem site378 : program.body[378]? = some (none,.bar (.imm 2) (.imm 160) .sync) := by by_computation
theorem site644 : program.body[644]? = some (none,.bar (.imm 2) (.imm 160) .sync) := by by_computation

/-- The place of the gate. -/
def gate (t : Thread ℓ) : Spot := ⟨0,0,0,0,(role t true).gate⟩

/-- **A thread whose records before the gate are known stands at the gate** with what the walk says. -/
theorem gate_at (h : Host ℓ) (t : Thread ℓ) (win : Bool) : ∃ n : Nat, ∃ c : Slot, (tape t win)[n]? = some c ∧ c.spot = gate t ∧ c.op.isSome ∧
    ∀ {rs : List (StepOut Loc)} (x : Trace ((ℓ.prog program).env t) rs), x.st 0 = ((ℓ.prog program).env t).start →
      (∀ m < n, ∀ a : Slot, (tape t win)[m]? = some a → a.Good x m) →
      (x.st n).pc = (role t true).gate ∧ (x.st n).fault = false ∧
        FitsFields (rho ℓ (rank t) (kind t) t.2.val (pair t) 0 0) (role t true).stands (x.st n) := by
  have h' := h.ranges t win
  have ok := h'.role
  have way := ok.opens
  unfold Role.opens at way
  cases hg : (role t win).way with
  | none => rw [hg] at way; cases way
  | some g =>
  rw [hg] at way
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at way
  obtain ⟨⟨⟨⟨⟨next,regs⟩,facts⟩,cuts⟩,same⟩,last⟩ := way
  obtain ⟨a,ha,la⟩ := (Option.any_eq_true _ _).mp last
  simp only [Bool.and_eq_true,beq_iff_eq] at la
  have lt : g.log.length < (role t win).legs.head.log.length := (List.getElem?_eq_some_iff.mp ha).1
  let slot := fun a : Entry => a.slot (⟨0,0,0,0,·⟩) ((role t win).config false true false) (rho ℓ (rank t) (kind t) t.2.val (pair t) 0 0)
  refine ⟨g.log.length,slot a,by rw [tape_head t win lt,ha]; rfl,by simp only [slot,Entry.slot,la.1]; rfl,la.2,fun {rs} x start good => ?_⟩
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

end Lachesis.Fp4
