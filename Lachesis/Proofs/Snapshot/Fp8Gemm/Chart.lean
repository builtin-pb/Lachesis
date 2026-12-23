import Proofs.Snapshot.Shared.Project.Tally
import Proofs.Snapshot.Shared.Project.Stretch

/-! # Counting marked instructions of a loop by a chart of its program counters

A thread repeats a body whose jumps, apart from one lap instruction, are forward. Suppose every path of the body from
one site to another crosses the same number of marked instructions. Then the marked instructions a thread has executed
are `gain` for each finished lap and the height of where it stands. The paths may depend on branch conditions the
caller knows, and a decided branch also shows which sites are never reached. -/
namespace Lachesis.Project
open Flow Warp

/-- `choice` holds the known branch conditions, `live` the sites the thread can reach. -/
structure Chart where
  choice : Nat → Option Bool := fun _ => none
  live : Nat → Bool := fun _ => true
  mark : Nat → Bool
  lap : Nat
  gain : Nat
  height : Nat → Nat

/-- Where a line that does not fail can lead. -/
def after (choice : Option Bool) (len p : Nat) (g : Guard Nat) (i : Instr Nat) : List Nat :=
  match i, choice with
  | .bra q, some b => [if b then q else p+1]
  | .exit, _ => len :: succs p g i
  | _, _ => succs p g i

namespace Chart

def step (c : Chart) (len p : Nat) (l : Line) : Bool :=
  !c.live p || (after (c.choice p) len p l.1 l.2).all fun q => c.live q &&
    if p == c.lap then !c.mark p && c.height p == c.gain && c.height q == 0
    else c.height q == c.height p + (c.mark p).toNat

def check (c : Chart) (code : List Line) : Bool :=
  c.live 0 && c.height 0 == 0 && code.zipIdx.all fun (l,p) => c.step code.length p l

end Chart

/-- Within `(a, a+n]` the code is entered only from the line above. -/
def descends (code : List Line) (a n : Nat) : Bool :=
  code.zipIdx.all fun (l,p) => (after none code.length p l.1 l.2).all fun q =>
    decide (q ≤ a) || decide (a+n < q) || q == p+1

variable {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)} {s z : State} {r : StepOut L}
  {k m a n : Nat} {g : Guard Nat} {i : Instr Nat} {choice : Option Bool}

/-- The records of a thread that never passed a failed instruction. -/
def Trace.Sound (x : Trace e rs) : Prop := ∀ ⦃i r⦄, rs[i]? = some r → Valid e (x.st i) r (x.st (i+1))

theorem Valid.after (v : Valid e s r z) (site : e.code[s.pc]? = some (g,i)) (clean : z.fault = false)
    (known : ∀ b, choice = some b → ∀ q, i = .bra q → g.eval e s = some b) :
    z.pc ∈ after choice e.code.length s.pc g i := by
  obtain ⟨_,_,_,site',facts⟩ := stepFacts v
  cases site.symm.trans site'
  have next := facts.pc clean
  unfold nextPc at next
  unfold Project.after
  split at next
  · rename_i q on
    have eq := Option.some.inj next
    cases choice with
    | none => simp only [succs]; split <;> simp [eq]
    | some b =>
      cases on.symm.trans (known b rfl _ rfl)
      simp [eq]
  · obtain ⟨a,_,ha⟩ := Option.bind_eq_some_iff.mp next
    simp only [succs]
    split <;> simp [List.mem_of_getElem? ha]
  · simp [← Option.some.inj next]
  · contradiction
  · rename_i i _ _ b on n1 n2 n3 n4
    have eq := Option.some.inj next
    cases i with
    | bra q =>
      cases b with
      | true => exact (n1 q rfl rfl).elim
      | false =>
        cases choice with
        | none => cases g <;> simp_all [succs,Guard.eval]
        | some c =>
          cases on.symm.trans (known c rfl _ rfl)
          simp [eq]
    | _ => cases b <;> cases g <;> simp_all [succs,Guard.eval]
  contradiction

/-- From `a` to below `b` the code only moves forward. -/
def forwards (code : List Line) (a b : Nat) : Bool :=
  code.zipIdx.all fun (l,p) => !(a ≤ p && p < b) || (after none code.length p l.1 l.2).all fun q => p < q

namespace Trace
variable (x : Trace e rs) (start : (x.st 0).pc = 0) (real : x.Sound)

include real in
omit [DecidableEq L] in
theorem Sound.clean (lt : k < rs.length) : (x.st k).fault = false :=
  (real (List.getElem?_eq_getElem lt)).fault

include real in
theorem Sound.line (lt : k < rs.length) : ∃ g i, e.code[(x.st k).pc]? = some (g,i) := by
  obtain ⟨_,g,i,site,_⟩ := stepFacts (real (List.getElem?_eq_getElem lt))
  exact ⟨g,i,site⟩

include start real

/-- The number of marked instructions before a record, by its lap and its site. -/
theorem charted (c : Chart) (ok : c.check e.code)
    (known : ∀ k < rs.length, ∀ g q b, e.code[(x.st k).pc]? = some (g,.bra q) → c.choice (x.st k).pc = some b →
      c.live (x.st k).pc → g.eval e (x.st k) = some b) (lt : k < rs.length) :
    c.live (x.st k).pc ∧ tally (fun j => c.mark (x.st j).pc) k =
      c.gain * tally (fun j => (x.st j).pc == c.lap) k + c.height (x.st k).pc := by
  simp only [Chart.check,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨live,base⟩,lines⟩ := ok
  induction k with
  | zero => rw [start]; exact ⟨live,by simp [tally,base]⟩
  | succ k ih =>
    obtain ⟨here,count⟩ := ih (by omega)
    have before : k < rs.length := by omega
    obtain ⟨g,i,site⟩ := real.line x before
    have good := List.all_eq_true.mp lines ((g,i),(x.st k).pc) (List.mk_mem_zipIdx_iff_getElem?.2 site)
    have go := Valid.after (real (List.getElem?_eq_getElem before)) site (real.clean x lt)
      (choice := c.choice (x.st k).pc) (fun b hb q hq => known k before g q b (hq ▸ site) hb here)
    simp only [Chart.step,here,Bool.not_true,Bool.false_or,List.all_eq_true,Bool.and_eq_true] at good
    obtain ⟨l,h⟩ := good _ go
    refine ⟨l,?_⟩
    simp only [tally,count]
    split at h <;> rename_i lap
    · simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at h
      rw [h.1.1,h.1.2,h.2,lap]
      simp [Nat.mul_add]
    simp only [beq_iff_eq] at h
    rw [h,Bool.eq_false_iff.mpr lap]
    simp
    omega

/-- Straight code is reached from its top, one record a line. -/
theorem descend (ok : descends e.code a n) (lt : k < rs.length) (pc : (x.st k).pc = a+n) (le : m ≤ n) :
    m ≤ k ∧ (x.st (k-m)).pc = a+n-m := by
  induction m with
  | zero => exact ⟨by omega,pc⟩
  | succ m ih =>
    obtain ⟨le',at_⟩ := ih (by omega)
    have pos : k-m ≠ 0 := by
      intro z
      rw [z,start] at at_
      omega
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero pos
    have before : j < rs.length := by omega
    obtain ⟨g,i,site⟩ := real.line x before
    have go := Valid.after (real (List.getElem?_eq_getElem before)) site (real.clean x (by omega))
      (choice := none) (by simp)
    have good := List.all_eq_true.mp (List.all_eq_true.mp ok ((g,i),(x.st j).pc)
      (List.mk_mem_zipIdx_iff_getElem?.2 site)) _ go
    rw [show j+1 = k-m by omega,at_] at good
    simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at good
    refine ⟨by omega,?_⟩
    rw [show k-(m+1) = j by omega]
    omega

omit start in
/-- Forward code is crossed in order. -/
theorem forward {b j : Nat} (ok : forwards e.code a b) (inside : ∀ i, m ≤ i → i < j → a ≤ (x.st i).pc ∧ (x.st i).pc < b)
    (lt : j < rs.length) (lo : m ≤ k) (hi : k < j) : (x.st k).pc < (x.st j).pc := by
  induction j,hi using Nat.le_induction with
  | base =>
    have here := inside k lo (Nat.lt_succ_self _)
    obtain ⟨g,i,site⟩ := real.line x (show k < rs.length by omega)
    have go := Valid.after (real (List.getElem?_eq_getElem (show k < rs.length by omega))) site (real.clean x lt)
      (choice := none) (by simp)
    have good := List.all_eq_true.mp ok ((g,i),(x.st k).pc) (List.mk_mem_zipIdx_iff_getElem?.2 site)
    simp only [here,decide_true,Bool.and_self,Bool.not_true,Bool.false_or,List.all_eq_true,decide_eq_true_eq] at good
    exact good _ go
  | succ j hj ih =>
    refine (ih (fun i l r => inside i l (by omega)) (by omega)).trans ?_
    have here := inside j (by omega) (Nat.lt_succ_self _)
    obtain ⟨g,i,site⟩ := real.line x (show j < rs.length by omega)
    have go := Valid.after (real (List.getElem?_eq_getElem (show j < rs.length by omega))) site (real.clean x lt)
      (choice := none) (by simp)
    have good := List.all_eq_true.mp ok ((g,i),(x.st j).pc) (List.mk_mem_zipIdx_iff_getElem?.2 site)
    simp only [here,decide_true,Bool.and_self,Bool.not_true,Bool.false_or,List.all_eq_true,decide_eq_true_eq] at good
    exact good _ go

omit start in
/-- A line that no way leads back to is met once. -/
theorem once {p : Nat} (head : Interval.check ⟨0,p,[]⟩ e.code) (on : forwards e.code p (p+1)) (lt : k < rs.length) (lt' : j < rs.length)
    (pc : (x.st k).pc = p) (pc' : (x.st j).pc = p) : k = j := by
  have never {k j : Nat} (lt' : j < rs.length) (pc : (x.st k).pc = p) (pc' : (x.st j).pc = p) : ¬k < j := fun lt => by
    have go := x.forward real on (m := k) (k := k) (j := k+1) (fun i lo hi => by rw [show i = k by omega]; omega) (by omega) le_rfl (Nat.lt_succ_self k)
    have := x.past_head head (k := k+1) (j := j) (by omega) lt lt'.le
    omega
  have a := never lt' pc pc'
  have b := never lt pc' pc
  omega

end Trace
end Lachesis.Project
