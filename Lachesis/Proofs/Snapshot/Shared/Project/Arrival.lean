import Proofs.Snapshot.Shared.Project.Cursor
import Proofs.Kit.Warp.Answer
import Proofs.Kit.Warp.Frame

/-!
# Warp arrivals in a stalled run

The stopped lane's dynamic meeting count is a lower bound on its
actual contributions, even if its peers took different numbers of
steps and even if the suffix after the cursor is arbitrary.
-/
namespace Lachesis.Project.Stall
open Front Warp Flow

variable {ℓ : KLaunch} {d : KDecoded} {c : Stall (ℓ.prog d)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i j m : Nat}

abbrev clock (c : Stall (ℓ.prog d)) (t : Fin ℓ.nctas × Fin ℓ.nthreads) (i : Nat) :=
  ((c.tape t).st i).meets

theorem tick (lt : i < (c.runs t).length) :
    c.clock t i ≤ c.clock t (i+1) ∧
    (c.clock t i < c.clock t (i+1) →
     c.clock t (i+1) = c.clock t i + 1 ∧ ∃ out : StepOut Loc, ∃ o ins,
        (c.runs t)[i]? = some out ∧
        MeetR out (((ℓ.prog d).env t).meet (c.clock t i)) o ins) := by
  have atI := List.getElem?_eq_getElem lt
  have step := (c.tape t).step atI
  obtain ⟨_,g,k,_,facts⟩ := stepFacts step
  unfold clock
  cases fault : ((c.tape t).st (i+1)).fault with
  | true => rw [fault_meets step fault]; simp
  | false =>
    rw [facts.meets fault]
    split
    next yes =>
      obtain ⟨o,ins,msg⟩ := facts.fires yes.1 yes.2
      exact ⟨Nat.le_succ _,fun _ => ⟨rfl,_,_,_,atI,msg⟩⟩
    simp

theorem mono (le : i ≤ j) (live : j ≤ (c.runs t).length) : c.clock t i ≤ c.clock t j := by
  induction le with
  | refl => exact le_rfl
  | step _ ih => exact (ih (Nat.le_of_succ_le live)).trans (tick live).1

theorem before (low : m < c.clock t i) (le : i ≤ (c.runs t).length) :
    ∃ j < i, c.clock t j = m ∧ ∃ out : StepOut Loc, ∃ o ins,
      (c.runs t)[j]? = some out ∧ MeetR out (((ℓ.prog d).env t).meet m) o ins := by
  induction i with
  | zero =>
    simp only [clock,(c.tape t).start] at low
    exact (Nat.not_lt_zero _ low).elim
  | succ i ih =>
    by_cases lt : m < c.clock t i
    · obtain ⟨j,hj,h⟩ := ih lt (Nat.le_of_succ_le le)
      exact ⟨j,hj.trans (Nat.lt_succ_self _),h⟩
    obtain ⟨step,r⟩ := (tick le).2 (by omega)
    obtain rfl : m = c.clock t i := by omega
    exact ⟨i,Nat.lt_succ_self _,rfl,r⟩

theorem Cursor.arrived (p : c.Cursor t i)
    (plain : ∀ g a b, (g, Instr.cpFenceProxy a b) ∉ d.body)
    (low : m < c.clock t i) :
    Early c.X c.D t (.meet t.1 (t.2.val/32) m) := by
  obtain ⟨j,lt,number,out,_,_,row,meeting⟩ := before low p.bound
  have step := (c.tape t).step row
  obtain ⟨k,short,sm,v,there⟩ := (arrival_or_fault step meeting).resolve_right (by
    rintro ⟨fault,_,_⟩
    have last := (c.tape t).fault_last (lt.trans_le p.bound) fault
    have endAt : i = j+1 := by have := p.bound; omega
    rw [endAt] at low
    unfold clock at number low
    rw [fault_meets step fault,number] at low
    exact low.false)
  have limited := short.resolve_right (by
    rintro ⟨a,b,z,here⟩
    exact plain a b z (List.mem_of_getElem? here))
  have event : ownAt c.runs t j k 1 =
      some (.acc ⟨[.meet t.1 (t.2.val/32) m],.rmw sm .rendezvousArrive none v⟩) := by
    rw [ownAt,row]
    exact there
  obtain ⟨a,ha⟩ := p.earlier lt event
  exact ⟨a.1,_,k,sm,v,a.2,limited,Prog.ev_own c.index.atName ha event⟩

end Lachesis.Project.Stall
