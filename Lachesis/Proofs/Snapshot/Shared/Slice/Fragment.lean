import Proofs.Snapshot.Shared.Project.Edge
import Proofs.Snapshot.Shared.Project.Passage
import Proofs.Snapshot.Shared.Slice.Check
import Proofs.Snapshot.Shared.Slice.Parts

/-!
# A register slice across one pass

One valuation names the inputs. A register may acquire a different
expression at each assignment. Incoming edges must agree on every live
expression at a join. Optional arms can therefore expose arbitrary
effects without splitting the proof of the suffix. External edges can
leave at any point. The trace justifies which prefix stays in the
region. A backedge belongs to the caller, which can reapply the pass
at a new valuation.
-/
namespace Lachesis.Slice
open Flow Project Warp

/-- Check only the indicated half-open range of the decoded program. -/
def sectionOK (code : List Line) (a b : Nat) (test : Nat → Line → Bool) :=
  (((code.drop a).take (b-a)).zipIdx).all fun (l,j) => test (a+j) l

theorem sectionOK.line {code : List Line} {a b p : Nat} {l : Line} {test : Nat → Line → Bool}
    (h : sectionOK code a b test) (lo : a ≤ p) (hi : p < b) (site : code[p]? = some l) :
    test p l := by
  have inst := List.all_eq_true.mp h (l,p-a) (List.mk_mem_zipIdx_iff_getElem?.mpr (by
    rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop,Nat.add_sub_of_le lo]
    exact site))
  simpa only [Nat.add_sub_of_le lo] using inst

def Index.map {A B : Type} (f : A → B) : Index A → Index B
  | .empty => .empty
  | .node k a l r => .node k (f a) (l.map f) (r.map f)

structure Fragment where
  first : Nat
  last : Nat
  uses : Index (List Nat)
  versions : Index (List (Nat × Term))
  supplied : Supply
  deriving Lean.ToExpr

namespace Fragment

def select (p : Nat) (vs : List (Nat × Term)) : Term :=
  ((vs.find? fun a => a.1 ≤ p).map Prod.snd).getD (.lit 0)

def view (b : Fragment) (p : Nat) : Table := ⟨b.versions.map (select p),b.uses,.empty⟩

def live (b : Fragment) (p : Nat) : List Nat := b.uses.get p []

/-- Looking up a variable before selecting its version avoids repeatedly
building a table for all registers when the proposal runs. -/
def form (b : Fragment) (p d : Nat) := select p (b.versions.get d [])

theorem form_eq (b : Fragment) (p d : Nat) : b.form p d = (b.view p).form d := by
  change select p (b.versions.get d []) =
    (b.versions.map (select p)).get d (.lit 0)
  induction b.versions with
  | empty => rfl
  | node k a l r ihl ihr =>
    simp only [Index.map,Index.get]
    split
    · exact ihl
    split
    · exact ihr
    rfl

private def unchanged (p q : Nat) (vs : List (Nat × Term)) :=
  vs.all fun x => decide (x.1 ≤ p) == decide (x.1 ≤ q)

private theorem unchanged_eq {p q : Nat} {vs : List (Nat × Term)}
    (h : unchanged p q vs) : select p vs = select q vs := by
  have same : (vs.find? fun x => x.1 ≤ p) = (vs.find? fun x => x.1 ≤ q) := by
    induction vs with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨eq,tail⟩ := Bool.and_eq_true_iff.mp (show ((decide (x.1 ≤ p) == decide (x.1 ≤ q)) && unchanged p q xs) = true from h)
      simp only [List.find?_cons,beq_iff_eq.mp eq,ih tail]
  unfold select
  rw [same]

def keeps (b : Fragment) (p q d : Nat) :=
  (b.live p).contains d &&
    (unchanged p q (b.versions.get d []) || decide (b.form p d = b.form q d))

def carries (b : Fragment) (p len : Nat) (g : Guard Nat) (o : Instr Nat) :=
  edges (fun q => (b.live q).all fun d => !(Instr.dsts o).contains d && b.keeps p q d) len p g o

def assigns (b : Fragment) (cap : Valuation) (p : Nat) (l : Line) : Bool :=
  ((b.view p).produce cap p l).any fun (d,t) =>
    (b.live (p+1)).all fun a => if d = a then decide ((b.view (p+1)).form a = t)
      else b.keeps p (p+1) a

/-- A register written by a call, a load or a query can be supplied
by a separate proof on the same trace. Other live registers must be
preserved, including on instructions with several destinations. -/
def receives (b : Fragment) (p : Nat) (o : Instr Nat) :=
  (b.supplied.lookup p).any fun (d,t) =>
    (b.live (p+1)).all fun a => if d = a then decide ((b.view (p+1)).form a = t)
      else !(Instr.dsts o).contains a && b.keeps p (p+1) a

def splits (b : Fragment) (p : Nat) (l : Line) :=
  ((b.view p).unpack p l).any fun u =>
    (b.live (p+1)).all fun d =>
      if (Instr.dsts l.2).contains d then decide (u[d]? = some (some ((b.view (p+1)).form d)))
      else b.keeps p (p+1) d

def forward (b : Fragment) (len p : Nat) (g : Guard Nat) (o : Instr Nat) :=
  edges (fun q => decide (p ≤ q ∨ q < b.first)) len p g o

def test (b : Fragment) (cap : Valuation) (len p : Nat) (l : Line) :=
  b.forward len p l.1 l.2 && (b.carries p len l.1 l.2 || b.receives p l.2 || b.assigns cap p l || b.splits p l)

def check (b : Fragment) (cap : Valuation) (code : List Line) :=
  decide (b.first ≤ b.last) && sectionOK code b.first b.last (b.test cap code.length)

def Knows (b : Fragment) (s : State) (ρ : Valuation) : Prop := Holds (b.view s.pc) s ρ

variable {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)}
  {s z : State} {g : Guard Nat} {o : Instr Nat} {r : StepOut L}
  {p q d : Nat} {ρ cap : Valuation} {b : Fragment} {x : Trace e rs} {i j k : Nat}

omit [DecidableEq L] in
theorem kept (h : b.Knows s ρ) (keep : b.keeps s.pc q d) :
    s.regs d = some (((b.view q).form d).eval ρ) := by
  obtain ⟨active,eq⟩ := Bool.and_eq_true_iff.mp keep
  have same : b.form s.pc d = b.form q d :=
    (Bool.or_eq_true_iff.mp eq).elim unchanged_eq of_decide_eq_true
  rw [form_eq,form_eq] at same
  rw [← same]
  exact h d (by change d ∈ b.live s.pc; simpa using active)

omit [DecidableEq L] in
theorem assigned (h : b.Knows s ρ) (fix : Fixed e cap ρ) (cfg : Layout e cap)
    (site : e.code[s.pc]? = some (g,o))
    (ok : b.assigns cap s.pc (g,o)) (fault : o.mask = none → s.fault = false)
    (next : Issued e s r z) : b.Knows z ρ := by
  unfold assigns at ok
  cases found : (b.view s.pc).produce cap s.pc (g,o) with
  | none => rw [found] at ok; contradiction
  | some pair =>
    obtain ⟨d,t⟩ := pair
    rw [found] at ok
    have result := Table.produce_ok h fix cfg site found fault next
    rw [result]
    intro a ha
    have good := List.all_eq_true.mp ok _ ha
    by_cases eq : d = a
    · subst a
      simp only [ite_true,decide_eq_true_eq] at good
      change ((s.set d (t.eval ρ)).regs d) = some (((b.view (s.pc+1)).form d).eval ρ)
      simp [TState.set,good]
    simp only [ite_eq_right eq] at good
    simpa [TState.adv,TState.set,eq,Ne.symm eq] using kept h good

omit [DecidableEq L] in
theorem split_fields (h : b.Knows s ρ) (fix : Fixed e cap ρ) (cfg : Layout e cap)
    (site : e.code[s.pc]? = some (g,o)) (ok : b.splits s.pc (g,o))
    (fault : o.mask = none → s.fault = false) (next : Issued e s r z)
    (frame : ∀ a ∉ Instr.dsts o, z.regs a = s.regs a) :
    b.Knows z ρ := by
  obtain ⟨u,parts,check⟩ := (Option.any_eq_true _ _).mp ok
  obtain ⟨pc,after⟩ := Table.unpack_ok h fix cfg site parts fault next
  intro d hd
  change d ∈ b.live z.pc at hd
  rw [pc] at hd ⊢
  have test := List.all_eq_true.mp check _ hd
  change (if (Instr.dsts o).contains d then
    decide (u[d]? = some (some ((b.view (s.pc+1)).form d))) else b.keeps s.pc (s.pc+1) d) = true at test
  split at test
  · obtain ⟨x,v,fit⟩ := after (of_decide_eq_true test)
    rwa [fits_term.mp fit]
  rename_i miss
  exact (frame _ (by simpa using miss)).trans (kept h test)

def Supplied (b : Fragment) (s z : State) (ρ : Valuation) : Prop :=
  b.supplied.Holds s z ρ

omit [DecidableEq L] in
theorem received (h : b.Knows s ρ) (ok : b.receives s.pc o)
    (outside : b.Supplied s z ρ) (frame : ∀ a ∉ Instr.dsts o, z.regs a = s.regs a) :
    b.Knows z ρ := by
  unfold receives at ok
  cases eq : b.supplied.lookup s.pc with
  | none => rw [eq] at ok; contradiction
  | some pair =>
    obtain ⟨d,t⟩ := pair
    rw [eq,Option.any_some] at ok
    obtain ⟨pc,v⟩ := outside d t (by
      obtain ⟨_,_,he,_⟩ := List.lookup_eq_some_iff.mp eq; rw [he]; simp)
    intro a ha
    change a ∈ b.live z.pc at ha
    rw [pc] at ha
    have good := List.all_eq_true.mp ok a ha
    rw [pc]
    by_cases same : d = a
    · subst a
      simp only [ite_true,decide_eq_true_eq] at good
      rwa [good]
    simp only [ite_eq_right same,Bool.and_eq_true,Bool.not_eq_true'] at good
    exact (frame a (by simpa using good.1)).trans (kept h good.2)

theorem step (start : x.st 0 = e.start) (fix : Fixed e cap ρ) (cfg : Layout e cap)
    (ok : b.check cap e.code) (extra : (x.st (k+1)).fault = false → b.Supplied (x.st k) (x.st (k+1)) ρ) (lt : k < rs.length)
    (lo : b.first ≤ (x.st k).pc) (hi : (x.st k).pc < b.last) (h : b.Knows (x.st k) ρ) :
    ((x.st k).pc ≤ (x.st (k+1)).pc ∨ (x.st (k+1)).pc < b.first) ∧
    b.Knows (x.st (k+1)) ρ := by
  have next := x.step (List.getElem?_eq_getElem lt)
  obtain ⟨g,o,site,_,frame⟩ := next.frame
  have line := sectionOK.line (Bool.and_eq_true_iff.mp ok).2 lo hi site
  obtain ⟨adv,go⟩ := Bool.and_eq_true_iff.mp line
  refine ⟨of_decide_eq_true (next.edge site adv),?_⟩
  rcases Bool.or_eq_true_iff.mp go with go | pieces
  case inr => exact split_fields h fix cfg site pieces (x.unfaulted start lt.le site) next frame
  rcases Bool.or_eq_true_iff.mp go with localStep | write
  · rcases Bool.or_eq_true_iff.mp localStep with keep | outside
    · intro d live
      have c := List.all_eq_true.mp (next.edge site keep) _ live
      obtain ⟨skip,carry⟩ := Bool.and_eq_true_iff.mp c
      exact (frame d (by simpa using skip)).trans (kept h carry)
    cases hf : (x.st (k+1)).fault with
    | false => exact received h outside (extra hf) frame
    | true =>
      rcases next with actual|⟨_,_,past⟩
      · rw [Warp.fault_state actual hf]
        exact h
      rw [past.1] at hf
      contradiction
  exact assigned h fix cfg site write (x.unfaulted start lt.le site) next

/-- Include the first unexecuted instruction. Its operands may give
the very reason a participant is blocked. -/
structure Image (b : Fragment) (x : Trace e rs) (i j : Nat) (ρ : Valuation) : Prop where
  start : i ≤ rs.length → (x.st i).pc = b.first
  walk : x.Passage i j b.first b.last
  holds : ∀ ⦃k⦄, i ≤ k → k ≤ j → k ≤ rs.length → b.Knows (x.st k) ρ
  mono : ∀ ⦃u v⦄, i ≤ u → u ≤ v → v ≤ j → v ≤ rs.length → (x.st u).pc ≤ (x.st v).pc

theorem project (start : x.st 0 = e.start) (fix : Fixed e cap ρ) (cfg : Layout e cap)
    (ok : b.check cap e.code) (enter : i ≤ rs.length → (x.st i).pc = b.first ∧ b.Knows (x.st i) ρ)
    (w : x.Passage i j b.first b.last)
    (extra : ∀ k, i ≤ k → k < j → k < rs.length → (x.st (k+1)).fault = false →
      b.Supplied (x.st k) (x.st (k+1)) ρ) :
    b.Image x i j ρ := by
  have facts (k : Nat) (lo : i ≤ k) (hi : k ≤ j) (live : k ≤ rs.length) :
      b.Knows (x.st k) ρ ∧ ∀ u, i ≤ u → u ≤ k → (x.st u).pc ≤ (x.st k).pc := by
    induction k,lo using Nat.le_induction with
    | base => exact ⟨(enter live).2,fun _ h g => by rw [le_antisymm g h]⟩
    | succ k lo ih =>
      obtain ⟨h,prev⟩ := ih (by omega) (by omega)
      obtain ⟨p,q⟩ := w.inside lo hi (by omega)
      obtain ⟨edge,after⟩ := step start fix cfg ok (extra k lo hi live) live p q h
      have go := edge.resolve_right (not_lt.mpr (w.bounds (by omega) hi live).1)
      refine ⟨after,fun u l m => ?_⟩
      rcases m.eq_or_lt with rfl | lt
      · exact le_rfl
      exact (prev _ l (by omega)).trans go
  exact ⟨fun h => (enter h).1,w,fun _ l h k => (facts _ l h k).1,fun _ _ l m h k =>
    (facts _ (l.trans m) h k).2 _ l m⟩

end Fragment
end Lachesis.Slice
