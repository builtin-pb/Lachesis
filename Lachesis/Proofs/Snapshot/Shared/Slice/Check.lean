import Proofs.Snapshot.Shared.Slice.Bind

/-!
# Induction over issued states

A line either preserves every value needed on each possible edge or
establishes the value of one register for its unique successor. Branch
targets, failed meetings, and arbitrary later effects past a stuck
point are all covered without an assumption on the data they return.
-/

namespace Lachesis.Slice

open Flow Project Warp

def Table.carries (b : Table) (pc : Nat) (g : Guard Nat) (i : Instr Nat) : Bool :=
  (pc :: (pc+1) :: succs pc g i).all fun q =>
    b.passes pc q && (b.live q).all fun d => (b.live pc).contains d && !(Instr.dsts i).contains d

/-- A result supplied by a separate proof on the same trace: a line, its register and the register's term. -/
abbrev Supply := List (Nat × Nat × Term)

def Supply.Holds (xs : Supply) (s z : State) (ρ : Valuation) : Prop :=
  ∀ d t, (s.pc,d,t) ∈ xs → z.pc = s.pc+1 ∧ z.regs d = some (t.eval ρ)

@[simp] theorem Supply.holds_nil {s z : State} {ρ : Valuation} : Supply.Holds [] s z ρ := by simp [Supply.Holds]

def Table.receives (b : Table) (cap : Valuation) (xs : Supply) (pc : Nat) (i : Instr Nat) : Bool :=
  (xs.lookup pc).any fun (d,t) => b.binds cap pc d t &&
    (b.live (pc+1)).all fun a => a == d || !(Instr.dsts i).contains a

def Table.line (b : Table) (cap : Valuation) (pc : Nat) (g : Guard Nat) (i : Instr Nat) (xs : Supply := []) : Bool :=
  b.carries pc g i || b.receives cap xs pc i || (b.produce cap pc (g,i)).any fun (d,t) => b.binds cap pc d t

def Table.check (b : Table) (cap : Valuation) (code : List Line) (xs : Supply := []) : Bool :=
  ((b.live code.length).isEmpty && (b.extra code.length).isEmpty) && code.zipIdx.all fun ⟨(g,i),p⟩ => b.line cap p g i xs

variable {L : Type} [DecidableEq L] {b : Table} {e : Env Nat L} {cap : Valuation}
    {rs : List (StepOut L)} {j : Nat} {xs : Supply}

theorem Table.invariant (x : Trace e rs) (start : x.st 0 = e.start)
    (cfg : Layout e cap) (init : Sat b e cap e.start)
    (ok : b.check cap e.code xs) (le : j ≤ rs.length)
    (given : ∀ j < rs.length, (x.st (j+1)).fault = false → ∀ ρ, Fixed e cap ρ → xs.Holds (x.st j) (x.st (j+1)) ρ := by simp) : Sat b e cap (x.st j) := by
  obtain ⟨empty,checked⟩ := Bool.and_eq_true_iff.mp ok
  induction j with
  | zero => rwa [start]
  | succ j ih =>
    obtain ⟨ρ,fix,localIn,h⟩ := ih (by omega)
    have next := x.step (List.getElem?_eq_getElem (show j < rs.length from le))
    obtain ⟨g,i,site,follow,frame⟩ := Issued.frame next
    have good := List.all_eq_true.mp checked ((g,i),(x.st j).pc)
      (List.mk_mem_zipIdx_iff_getElem?.2 site)
    change b.line cap (x.st j).pc g i xs = true at good
    rcases Bool.or_eq_true_iff.mp good with skip | assigned
    rcases Bool.or_eq_true_iff.mp skip with skip | said
    · by_cases shut : (x.st (j+1)).pc = e.code.length
      · have emp := Bool.and_eq_true_iff.mp empty
        refine ⟨ρ,fix,?_,?_⟩
        · simp [Local,shut,List.isEmpty_iff.mp emp.2]
        · simp [Holds,shut,List.isEmpty_iff.mp emp.1]
      have edge : (x.st (j+1)).pc ∈
          ((x.st j).pc :: ((x.st j).pc+1) :: succs (x.st j).pc g i) := by
        rw [List.mem_cons,List.mem_cons]
        rcases follow with hp | hp | ⟨hp,_⟩ | hp
        · exact .inl hp
        · exact .inr (.inl hp)
        · contradiction
        · exact .inr (.inr hp)
      obtain ⟨pass,mem⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp skip _ edge)
      refine ⟨ρ,fix,localIn.pass pass,?_⟩
      intro d m
      have both := List.all_eq_true.mp mem _ m
      have facts : d ∈ b.live (x.st j).pc ∧ d ∉ Instr.dsts i := by simpa using both
      exact (frame _ facts.2).trans (h _ facts.1)
    · obtain ⟨⟨d,t⟩,found,ok⟩ := (Option.any_eq_true _ _).mp said
      obtain ⟨bound,rest⟩ := Bool.and_eq_true_iff.mp ok
      cases hf : (x.st (j+1)).fault with
      | true =>
        rcases next with actual|⟨_,_,past⟩
        · rw [Warp.fault_state actual hf]
          exact ⟨ρ,fix,localIn,h⟩
        rw [past.1] at hf
        contradiction
      | false =>
        obtain ⟨_,_,he,_⟩ := List.lookup_eq_some_iff.mp found
        obtain ⟨pc,val⟩ := given j (by omega) hf ρ fix d t (by rw [he]; simp)
        obtain ⟨ν,fix',localOut,h'⟩ := Table.binds_ok h fix localIn bound
        refine ⟨ν,fix',by rwa [pc],fun a m => ?_⟩
        rw [pc] at m
        rw [← h' a m]
        by_cases same : a = d
        · simp [TState.adv,TState.set,same,val]
        have good := List.all_eq_true.mp rest a m
        simp only [TState.adv,TState.set,same,ite_false]
        exact frame a (by simpa [same] using good)
    · cases haveProd : b.produce cap (x.st j).pc (g,i) with
      | none => rw [haveProd] at assigned; contradiction
      | some pair =>
        obtain ⟨d,t⟩ := pair
        rw [haveProd] at assigned
        rw [Table.produce_ok h fix cfg site haveProd (x.unfaulted start (by omega) site) next]
        exact Table.binds_ok h fix localIn assigned

end Lachesis.Slice
