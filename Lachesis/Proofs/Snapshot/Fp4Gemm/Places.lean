import Proofs.Snapshot.Fp4Gemm.Undefined
import Proofs.Snapshot.Fp4Gemm.ByRoles
import Proofs.Snapshot.Fp4Gemm.Static.Nest

/-! # Where a thread makes its calls

`on_tape`: the slots of a thread's tape are its role's legs, each at its place, so a call is at a line that its leg calls
(`made_legs`). One table (`Role.inHead` … `Role.inTail`) lists the lines the proof speaks of, by the part of a run in which a role calls
them: those that touch an mbarrier, a barrier of the CTA, the two rings or Tensor Memory, that order such accesses, or that end the
run. `made_iff` turns it into both directions: what a call at such a line says of its thread and place, and which calls there are.

`fills` are the twelve copies of factors, the `q`-th into the columns `464 + 4q`; `sums` the four multiplies, the `j`-th reading the
factors of `A` from column `464 + 4j` and those of `B` from `480 + 8j`. -/
namespace Lachesis.Fp4
open Front Static Project Warp
open Flow (Term Valuation State)

variable {ℓ : KLaunch} {t : Thread ℓ} {win : Bool} {p : Spot} {o : Option (Instr Term)}

/-! ## Places -/

/-- Line `p` of the head, of step `N` of all turns, of turn `i` before its steps and after them, and of the tail. -/
def heading (p : Nat) : Spot := ⟨0,0,0,0,p⟩
def inStep (ℓ : KLaunch) (N p : Nat) : Spot := ⟨1,N / steps ℓ,1,N % steps ℓ,p⟩
def opening (i p : Nat) : Spot := ⟨1,i,0,0,p⟩
def closing (i p : Nat) : Spot := ⟨1,i,2,0,p⟩
def farewell (t : Thread ℓ) (p : Nat) : Spot := ⟨2,turns ℓ (pair t),0,0,p⟩

/-- One place comes before another, by its numbers. -/
macro "earlier" : tactic => `(tactic| (rw [Spot.lt_def]; dsimp only [heading,opening,inStep,closing,farewell]; omega))

/-- The leg of a step. -/
noncomputable def Role.bodyLeg (ℓ : KLaunch) (r : Role) (k : Nat) : Leg := if r.early k then r.legs.early else if k+1 < r.bodies ℓ then r.legs.more else r.legs.final

/-- What each leg's slots are, all the tape's are. -/
theorem on_tape {P : Slot → Prop} {Q : Leg → (Nat → Spot) → Prop} (leg : ∀ {l place cfg ρ}, (∀ q, (place q).pc = q) → ((∃ c ∈ l.slots place cfg ρ, P c) ↔ Q l place)) :
    (∃ c ∈ tape t win, P c) ↔ Q (role t win).legs.head (⟨0,0,0,0,·⟩) ∨ (∃ i < turns ℓ (pair t), Q (role t win).legs.before (⟨1,i,0,0,·⟩) ∨
      (∃ k < (role t win).bodies ℓ, Q ((role t win).bodyLeg ℓ k) (⟨1,i,1,k,·⟩)) ∨
      Q (if i+1 < turns ℓ (pair t) then (role t win).legs.after else (role t win).legs.last) (⟨1,i,2,0,·⟩)) ∨ Q (role t win).legs.tail (farewell t) := by
  refine Nest.exists_tape.trans (or_congr (leg fun _ => rfl) (or_congr (exists_congr fun i => and_congr_right fun _ => or_congr (leg fun _ => rfl)
    (or_congr (exists_congr fun k => and_congr_right fun _ => ?_) ?_)) (leg fun _ => rfl)))
  · simp only [Role.nest,Role.bodyLeg]
    split
    · exact leg fun _ => rfl
    split <;> exact leg fun _ => rfl
  · simp only [Role.nest]
    split <;> exact leg fun _ => rfl

/-- **The slots of a tape are the entries of its legs**, each at its step. -/
theorem tape_iff : (∃ c ∈ tape t win, c.spot = p ∧ c.op = o) ↔
    (∃ a ∈ (role t win).legs.head.log, a.op = o ∧ p = ⟨0,0,0,0,a.pc⟩) ∨
    (∃ i < turns ℓ (pair t), (∃ a ∈ (role t win).legs.before.log, a.op = o ∧ p = ⟨1,i,0,0,a.pc⟩) ∨
      (∃ k < (role t win).bodies ℓ, ∃ a ∈ ((role t win).bodyLeg ℓ k).log, a.op = o ∧ p = ⟨1,i,1,k,a.pc⟩) ∨
      ∃ a ∈ (if i+1 < turns ℓ (pair t) then (role t win).legs.after else (role t win).legs.last).log, a.op = o ∧ p = ⟨1,i,2,0,a.pc⟩) ∨
    ∃ a ∈ (role t win).legs.tail.log, a.op = o ∧ p = farewell t a.pc :=
  on_tape (Q := fun l place => ∃ a ∈ l.log, a.op = o ∧ p = place a.pc) fun _ => Leg.exists_slots

/-- Thread `t` makes a call at place `p`, `win` saying whether its lane is elected. -/
def Made (t : Thread ℓ) (win : Bool) (p : Spot) : Prop := ∃ c ∈ tape t win, c.op.isSome ∧ c.spot = p

/-- **A call is at a line that its leg calls**, and there it is. -/
theorem made_legs : Made t win p ↔ (p = ⟨0,0,0,0,p.pc⟩ ∧ p.pc ∈ (role t win).legs.head.calls) ∨
    (∃ i < turns ℓ (pair t), (p = ⟨1,i,0,0,p.pc⟩ ∧ p.pc ∈ (role t win).legs.before.calls) ∨
      (∃ k < (role t win).bodies ℓ, p = ⟨1,i,1,k,p.pc⟩ ∧ p.pc ∈ ((role t win).bodyLeg ℓ k).calls) ∨
      (p = ⟨1,i,2,0,p.pc⟩ ∧ p.pc ∈ (if i+1 < turns ℓ (pair t) then (role t win).legs.after else (role t win).legs.last).calls)) ∨
    (p = farewell t p.pc ∧ p.pc ∈ (role t win).legs.tail.calls) :=
  on_tape (Q := fun l place => p = place p.pc ∧ p.pc ∈ l.calls) Leg.made

/-! ## The table -/

/-- The lines that initialize an mbarrier, with its place in the array and its count: warp 0's, then the loader's. -/
def seeds0 : List (Nat × Nat × Nat) := [(75,0,1),(76,8,1),(77,16,1),(78,24,1),(79,32,1),(85,40,1),(86,48,1),(87,56,1),(88,64,1),(89,72,1),
  (104,80,1),(111,88,256)]
def seeds5 : List (Nat × Nat × Nat) := [(122,96,32)]
def drains : List Nat := [338,347,356,365,374]
def ships : List Nat := [257,266,279,291,301]

def fills : List Nat := [475,482,489,496,504,511,518,525,532,539,546,553]
def sums : List Nat := [568,580,592,604]
/-- What the MMA warp's elected lane does with a stage. -/
def feeds : List Nat := fills ++ sums
/-- The input ring's lines: the loader's wait and its loads, the MMA warp's wait and its fences, its commit and its reads. -/
def ringLines : List Nat := 238 :: ships ++ [464,465,466,467,611] ++ feeds

namespace Stage
/-- The stores of a strip's row, and the lines of the lane that ships it. -/
def rows : List Nat := [811,813,815,817]
def shipping : List Nat := [830,831,832,833]
def outLines : List Nat := rows ++ 818 :: shipping
end Stage

/-- The lines of the table: the mbarriers' and the cluster barrier's last round before their use, the two rings', the waits and barriers,
the epilogue's of a turn and a strip, the allocator's and the exit. -/
def control : List Nat := (seeds0 ++ seeds5).map (·.1) ++ [124,125,156,244] ++ ringLines ++ Stage.outLines ++ drains ++
  [378,455,628,637,643,644,724,725,734,753,754,757,819,834,869,870,872,873,878,879,881,883]

/-- Which of them a role calls: in its head, before a turn's steps, in a step (`early`: the epilogue's second strip), after the steps, and in its tail. -/
def Role.inHead (r : Role) (q : Nat) : Bool := [124,125,156].contains q || r.w == 0 && q == 643 || r.w == 4 && q == 378 || r.w != 4 && r.w != 5 && q == 644 ||
  r.win && (r.w == 0 && (seeds0.map (·.1)).contains q || r.w == 5 && (seeds5.map (·.1)).contains q)
def Role.inOpening (r : Role) (q : Nat) : Bool :=
  r.w == 4 && r.rank == 0 && q == 455 || r.w != 4 && r.w != 5 && (q == 724 || q == 725)
def Role.inStep (r : Role) (early : Bool) (q : Nat) : Bool :=
  r.w == 5 && (q == 238 || r.win && (ships.contains q || r.rank == 0 && q == 244)) ||
  r.w == 4 && r.rank == 0 && ([464,465,466,467].contains q || r.win && (q == 611 || feeds.contains q)) ||
  r.w != 4 && r.w != 5 && ([734,818,819,834].contains q || Stage.rows.contains q || r.w == 0 && Stage.shipping.contains q || early && [753,754,757].contains q)
def Role.inClosing (r : Role) (q : Nat) : Bool := r.w == 4 && r.rank == 0 && r.win && q == 628
def Role.inTail (r : Role) (q : Nat) : Bool := q == 883 ||
  r.w == 5 && drains.contains q || r.w == 4 && r.rank == 0 && q == 637 || r.w == 0 && [872,878,879,881].contains q ||
  r.w != 4 && r.w != 5 && [869,870,873].contains q

def Leg.fits (l : Leg) (f : Nat → Bool) : Bool := control.all fun p => l.calls.contains p == f p

noncomputable def Role.sited (r : Role) : Bool := Leg.fits r.legs.head r.inHead && Leg.fits r.legs.before r.inOpening &&
  (Leg.fits r.legs.more (r.inStep false) && Leg.fits r.legs.final (r.inStep false) && (r.w == 4 || r.w == 5 || Leg.fits r.legs.early (r.inStep true))) &&
  Leg.fits r.legs.after r.inClosing && Leg.fits r.legs.last r.inClosing && Leg.fits r.legs.tail r.inTail

theorem Role.Ok.sited {r : Role} (ok : r.Ok) : r.sited = true := by by_roles ok

/-- **The calls at these lines, and no others.** -/
theorem made_iff (line : p.pc ∈ control) : Made t win p ↔ (p = heading p.pc ∧ (role t win).inHead p.pc) ∨
    (∃ i < turns ℓ (pair t), (p = opening i p.pc ∧ (role t win).inOpening p.pc) ∨
      (∃ k < (role t win).bodies ℓ, p = ⟨1,i,1,k,p.pc⟩ ∧ (role t win).inStep (k = 1) p.pc) ∨
      (p = closing i p.pc ∧ (role t win).inClosing p.pc)) ∨ (p = farewell t p.pc ∧ (role t win).inTail p.pc) := by
  have fits {l : Leg} {f : Nat → Bool} (h : Leg.fits l f = true) : p.pc ∈ l.calls ↔ f p.pc := by
    have := List.all_eq_true.mp h p.pc line
    rwa [beq_iff_eq,Bool.eq_iff_iff,List.contains_iff_mem] at this
  have ok := Host.kind_role t win
  have S := ok.sited
  simp only [Role.sited,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at S
  obtain ⟨⟨⟨⟨⟨sh,sb⟩,⟨sm,sf⟩,se⟩,sa⟩,sl⟩,st⟩ := S
  have body (k : Nat) : p.pc ∈ ((role t win).bodyLeg ℓ k).calls ↔ (role t win).inStep (k = 1) p.pc := by
    unfold Role.bodyLeg
    split
    · rename_i e
      obtain ⟨w,one⟩ : (role t win).w < 4 ∧ k = 1 := of_decide_eq_true e
      rw [decide_eq_true one]; exact fits (se.resolve_left (by omega))
    · rename_i e
      have same : (role t win).inStep (k = 1) = (role t win).inStep false := by
        by_cases one : k = 1
        · have w : (role t win).w = 4 ∨ (role t win).w = 5 := by
            have := ok.2; have : ¬(role t win).w < 4 := fun h => e (decide_eq_true ⟨h,one⟩)
            simp at *; omega
          funext q; rcases w with w | w <;> simp [Role.inStep,w]
        · rw [decide_eq_false one]
      rw [same]; split <;> [exact fits sm; exact fits sf]
  have after (i : Nat) : p.pc ∈ (if i+1 < turns ℓ (pair t) then (role t win).legs.after else (role t win).legs.last).calls ↔ (role t win).inClosing p.pc := by
    split <;> [exact fits sa; exact fits sl]
  rw [made_legs]
  simp only [fits sh,fits sb,body,after,fits st]; rfl

/-- What the table says of a call at a given line. -/
macro "locate" made:ident line:ident "with" h:ident : tactic => `(tactic| (
  have $h := (made_iff (by rw [$line:ident]; decide)).mp $made
  rw [$line:ident] at $h:ident
  simp [role,Role.inHead,Role.inOpening,Role.inStep,Role.inClosing,Role.inTail,seeds0,seeds5,drains,ships,feeds,fills,sums,Stage.rows,
    Stage.shipping,ite_and,Role.bodies] at $h:ident))

/-- Lines that only the elected lane passes with a call. -/
def single : List Nat := [244,257,266,279,291,301,611,628]

theorem elected {c : Slot} (hc : c ∈ tape t win) (op : c.op.isSome) (line : c.spot.pc ∈ single) : win = true := by
  have made : Made t win c.spot := ⟨c,hc,op,rfl⟩
  simp only [single,List.mem_cons,List.not_mem_nil,or_false] at line
  by_contra no
  rcases line with line | line | line | line | line | line | line | line <;> (locate made line with w; simp_all)

end Lachesis.Fp4
