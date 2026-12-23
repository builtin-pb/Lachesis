import Tools.Runner
import Tools.ExtendRel
import Mathlib.Data.FinEnum

/-!
# The audit: the checker's verdicts against the model's definitions

The checker restates the model's relations over numbers (`Check.lean`, `Search.lean`). The audit (`evtchk --audit`)
decides the model's own definitions on the execution each checker candidate is (`execOf`, `subExec`) and compares the
verdicts. It is an untrusted tool: an agreement it reports holds of the candidates it audited and is not a proof,
though the bounded forms it decides are proved equal to the definitions.

Each definition is decided by an instance derived from it: `unfold` it, split the events it matches on, and let instance
search decide the rest. `WF`'s and `Admitted`'s fields, `HangAt`'s body and its last conjunct's parts are taken from the
definitions by unification (`concl`, `hangParts`, `waitParts`), so a changed definition changes the audit or stops it
compiling. Two pieces are the audit's own. One is a final condition's meaning, which no model definition states: the
coherence-last writes of its bytes return its value, as `HangAt` reads a wait's (`finalHolds`). The other is the list of
`Admitted`'s fields and `Faulty`'s disjuncts (`judge`), beside `admitted_iff`, `wf_iff` and `faulty_iff`, which fail to
compile if a field or disjunct is added. Expensive relations are tabled once per execution (`tab`, `tabTransGen`) and
passed to the instances that read them.

Where a definition quantifies over an unbounded type, the audit decides a bounded form proved equal, or says which
direction it decides:
* `Relation.TransGen` over a finite type, by saturation (`mem_reach`, from `Check.sat_spec`).
* `ScPerLoc`'s sets `S : Set E`, by the cliques of events mutually atomic with each other (`scPerLoc_iff`). This
  is exponential, so it is decided only where `cliqueBound` is within the cap, and is otherwise counted undecided.
* `HangAt`'s `D` and its `∃ H`: the checker's stall candidates give them (`Prog.stalls`, `Prog.sub`, `admittedRuns`),
  and the audit judges `HangAt`'s body there. Its `∃ v` ranges over too many values to enumerate, so it is tried at
  candidate values, which decides one direction only (`waits_of`; "The parts of a wait that does not return").

What is compared, and in which direction, is set out under "Auditing a program". **Not compared:** that the checker's
candidates are every execution (`cands` tries only values the program writes and one order of a rendezvous's arrivals,
`Prog.oneOrder`) and its stall candidates every `D`; a candidate or stall realization reading leftover contents, whose
checker value `.leftover` stands for every number (`onLeftover`; counted); a program whose runs give no outcome
conditions (counted); and what the cap or the deadline cuts (counted). That a program's events are an execution of its
threads' runs (`Prog.Executes`), `Prog.Undefined`'s conditions on runs (`Run`, `Met`, `Stuck`) and the thread steps the
search follows (`Valid`) are left to the check of each run claimed (`Tools/Cert.lean`).
-/

namespace Lachesis.Audit

open Lachesis Lachesis.Check

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false
set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096

/-! ## Deciding over a finite type -/

section Finite

variable {α : Type} [FinEnum α]

/-- `Fin n` enumerated by itself (Mathlib's instance, `FinEnum.ofList`, dedups its list at each use). -/
instance (priority := high) finEnumFin (n : Nat) : FinEnum (Fin n) := ⟨n, Equiv.refl _⟩

/-- A subtype of `Fin n` enumerated by its filtered list, which has no duplicates (Mathlib's instance dedups it at
each use). -/
instance (priority := high) finEnumSub (n : Nat) (p : Fin n → Prop) [DecidablePred p] : FinEnum {x // p x} :=
  FinEnum.ofNodupList ((List.finRange n).filterMap fun x => if h : p x then some ⟨x, h⟩ else none)
    (fun ⟨x, h⟩ => by simp [h])
    ((List.nodup_finRange n).filterMap fun a a' b ha ha' => by
      by_cases h : p a <;> by_cases h' : p a' <;> simp_all [Option.mem_def]
      subst ha; exact (congrArg Subtype.val ha').symm)

/-- `p` holds below `n`, looped. -/
def allBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => allBelow p k && p k

theorem allBelow_iff (p : Nat → Bool) (n : Nat) : allBelow p n = true ↔ ∀ k < n, p k = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih => simp only [allBelow, Bool.and_eq_true, ih]; exact ⟨fun ⟨h, h'⟩ k hk => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      exacts [h k hk, h'], fun h => ⟨fun k hk => h k (by omega), h n (by omega)⟩⟩

/-- `∀` over an enumerated type decided along its enumeration, allocating nothing (Mathlib's goes through a
`Finset`). Declared before the instances below, so theirs are tried first. -/
instance decForallFE (p : α → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff (allBelow (fun k => if h : k < FinEnum.card α then decide (p (FinEnum.equiv.symm ⟨k, h⟩))
    else true) (FinEnum.card α) = true) (by
    rw [allBelow_iff]
    exact ⟨fun h x => by simpa using h (FinEnum.equiv x) (FinEnum.equiv x).2,
      fun h k hk => by simp [hk, h]⟩)

instance decExistsFE (p : α → Prop) [DecidablePred p] : Decidable (∃ x, p x) :=
  decidable_of_iff (¬∀ x, ¬p x) (by simp)

/-- A saturation from a set ends within `|α| + 1 - |S|` rounds (`Exact.sat_isSome`'s proof over any finite type). -/
theorem sat_isSome (succ : α → List α) :
    ∀ (f : Nat) (S : List α), Fintype.card α < f + S.toFinset.card → (sat succ f S).isSome := by
  intro f
  induction f with
  | zero =>
    intro S hlt
    have := Finset.card_le_univ S.toFinset
    omega
  | succ f ih =>
    intro S hlt
    simp only [sat]
    split
    · rfl
    · rename_i hne
      have hne' : newOf succ S ≠ [] := by simpa using hne
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne'
      have hy' := hy
      simp only [newOf, List.mem_filter] at hy'
      obtain ⟨_, hyS⟩ := hy'
      apply ih
      have hsub : insert y S.toFinset ⊆ (S ++ (newOf succ S).dedup).toFinset := by
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact List.mem_toFinset.2 (List.mem_append.2 (Or.inr (List.mem_dedup.2 hy)))
        · exact List.mem_toFinset.2 (List.mem_append.2 (Or.inl (List.mem_toFinset.1 hz)))
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (fun h => by simp at hyS; exact hyS (List.mem_toFinset.1 h))] at h1
      omega

/-- The successors of `a` under `r`. -/
def succs (r : α → α → Prop) [DecidableRel r] (a : α) : List α := (FinEnum.toList α).filter fun b => r a b

theorem mem_succs (r : α → α → Prop) [DecidableRel r] (a b : α) : b ∈ succs r a ↔ r a b := by
  simp [succs, FinEnum.mem_toList]

/-- What `a` reaches in one or more steps of `r` (`Check.sat_spec`). -/
def reach (r : α → α → Prop) [DecidableRel r] (a : α) : List α :=
  (sat (succs r) (Fintype.card α + 1) (succs r a)).getD []

theorem mem_reach (r : α → α → Prop) [DecidableRel r] (a b : α) : b ∈ reach r a ↔ Relation.TransGen r a b := by
  have hs := sat_isSome (succs r) (Fintype.card α + 1) (succs r a) (by omega)
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 hs
  have := sat_spec (succs r) a _ _ T (fun y hy => .single hy) (fun _ hy => hy) hT b
  have hrel : (fun x y => y ∈ succs r x) = r := by funext x y; exact propext (mem_succs r x y)
  rw [hrel] at this
  simp [reach, hT, this]

/-- `Relation.TransGen` of a decidable relation on a finite type, decided by saturation. -/
instance decTransGen (r : α → α → Prop) [DecidableRel r] : DecidableRel (Relation.TransGen r) := fun a b =>
  decidable_of_iff _ (mem_reach r a b)

instance decReflGen (r : α → α → Prop) [DecidableRel r] : DecidableRel (Relation.ReflGen r) := fun a b =>
  decidable_of_iff (a = b ∨ r a b) (by rw [Relation.reflGen_iff]; exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩)

/-- A table of relation `R`: its value at each pair, with the proof that it is `R`'s. A table is data, so one bound
once is built once (a definition whose value is a function is compiled at full arity, and would rebuild its table at
each query). -/
def Tab (R : α → α → Prop) : Type :=
  {t : Array (Array Bool) // ∀ a b, (t.getD (FinEnum.equiv a) #[]).getD (FinEnum.equiv b) false = true ↔ R a b}

/-- `R` tabled: each pair decided once by its instance. -/
def tab (R : α → α → Prop) [DecidableRel R] : Tab R :=
  ⟨Array.ofFn fun i : Fin (FinEnum.card α) => Array.ofFn fun j : Fin (FinEnum.card α) =>
    decide (R (FinEnum.equiv.symm i) (FinEnum.equiv.symm j)), fun a b => by simp [Array.getD, Fin.is_lt]⟩

/-- A table's decisions: looked up. -/
def Tab.dec {R : α → α → Prop} (t : Tab R) : DecidableRel R := fun a b => decidable_of_iff _ (t.2 a b)

/-- A table of `Relation.TransGen r`: what each element reaches. -/
def TabT (r : α → α → Prop) : Type :=
  {t : Array (List α) // ∀ a b, b ∈ t.getD (FinEnum.equiv a) [] ↔ Relation.TransGen r a b}

/-- `Relation.TransGen r` tabled: `r` decided once at each pair (`tab`), then each element's closure saturated once
over the table, so a step is decided `N²` times, not at each saturation's visit. -/
def tabTransGen (r : α → α → Prop) [DecidableRel r] : TabT r :=
  let _ : DecidableRel r := (tab r).dec
  ⟨Array.ofFn fun i : Fin (FinEnum.card α) => reach r (FinEnum.equiv.symm i), fun a b => by
    simp [Array.getD, Fin.is_lt, mem_reach]⟩

def TabT.dec {r : α → α → Prop} (t : TabT r) : DecidableRel (Relation.TransGen r) := fun a b =>
  decidable_of_iff _ (t.2 a b)

/-- That `r` has no cycle, its closure tabled once (`tabTransGen`), where deciding each `x` apart would saturate from
each and decide `r` at each visit. -/
instance (priority := high) decAcyclic (r : α → α → Prop) [DecidableRel r] :
    Decidable (∀ x, ¬Relation.TransGen r x x) :=
  let t := tabTransGen r
  decidable_of_iff (∀ x, x ∉ t.1.getD (FinEnum.equiv x) []) (forall_congr' fun x => not_congr (t.2 x x))

end Finite

/-! ## The model's definitions decided

Each instance is the definition's own: `unfold` it, split the events it matches on, and let instance search decide
what remains. A definition reading an expensive relation takes that relation's instance as an argument, so the audit
passes tables (`tab`, `tabTransGen`) built once, bottom-up, and a default derived instance stands where none is
passed. -/

/-- An existential witnessed by an option's value. -/
instance decExSome {β : Type} (o : Option β) (P : β → Prop) [DecidablePred P] : Decidable (∃ x, o = some x ∧ P x) :=
  match o with
  | some x => decidable_of_iff (P x) (by simp)
  | none => isFalse (by simp)

/-- A universal over the values an option holds. -/
instance decAllSome {β : Type} (o : Option β) (P : β → Prop) [DecidablePred P] : Decidable (∀ x, o = some x → P x) :=
  match o with
  | some x => decidable_of_iff (P x) (by simp)
  | none => isTrue (by simp)

/-- A universal over the positions of a list holding `a`. -/
instance decAllIdx {β : Type} [DecidableEq β] (xs : List β) (a : β) (P : Nat → Prop) [DecidablePred P] :
    Decidable (∀ i, xs[i]? = some a → P i) :=
  decidable_of_iff (∀ i ∈ List.range xs.length, xs[i]? = some a → P i) (by
    constructor
    · intro h i hi
      exact h i (List.mem_range.2 (List.getElem?_eq_some_iff.1 hi).1) hi
    · intro h i _ hi; exact h i hi)

/-- A pair is some pair. -/
instance decExPair {α β : Type} (p : α × β) : Decidable (∃ x y, p = (x, y)) := isTrue ⟨p.1, p.2, rfl⟩

instance decExNumLt (v : Val) (B : Nat) : Decidable (∃ n, v = .num n ∧ n < B) := by
  cases v <;> simp <;> infer_instance

variable {I : Ids} [DecidableEq I.Th] [DecidableEq I.Rec] [DecidableEq I.Cta] [DecidableEq I.Clu]

instance {E : Type} [DecidableEq E] [DecidableEq I.Loc] : DecidableEq (Event I E) := fun a b => by
  cases a <;> cases b <;> simp <;> infer_instance

section Decide

variable {E : Type} [FinEnum E] [FinEnum I.Th] [FinEnum I.Loc] (G : Exec I E)

instance (e : E) (l : I.Loc) : Decidable (G.In e l) := inferInstanceAs (Decidable (l ∈ G.fp e))
instance (a b : E) : Decidable (G.Overlap a b) := by unfold Exec.Overlap; infer_instance
instance (a b : E) : Decidable (G.SameFp a b) := by unfold Exec.SameFp; infer_instance
instance (e : E) : Decidable (G.Reads e) := by unfold Exec.Reads; infer_instance
instance (e : E) : Decidable (G.Writes e) := by unfold Exec.Writes; split <;> infer_instance
instance (e : E) : Decidable (G.IsMemOp e) := by unfold Exec.IsMemOp; infer_instance
instance (e : E) : Decidable (G.IsInit e) := by unfold Exec.IsInit; cases G.ev e <;> simp <;> infer_instance
instance (e : E) : Decidable (G.IsThread e) := by unfold Exec.IsThread; cases G.ev e <;> simp <;> infer_instance
instance (e : E) : Decidable (G.IsNc e) := by
  unfold Exec.IsNc; cases G.ev e with
  | own t r k x => cases x with
    | acc a => rcases a with ⟨fp, a⟩; cases a <;> simp <;> infer_instance
    | _ => simp <;> infer_instance
  | _ => simp <;> infer_instance
instance (e : E) : Decidable (G.ScFence e) := by
  unfold Exec.ScFence; cases G.ev e with
  | own t r k x => cases x with
    | fence f => cases f with
      | thread o s => cases o <;> simp <;> infer_instance
      | _ => simp <;> infer_instance
    | _ => simp <;> infer_instance
  | _ => simp <;> infer_instance
instance (u i : E) (c : AsyncOp) : Decidable (G.Issued u i c) := by unfold Exec.Issued; infer_instance
instance (a b : E) : Decidable (G.SameUnit a b) := by unfold Exec.SameUnit; infer_instance
instance (e : E) : Decidable (G.IsExit e) := by
  unfold Exec.IsExit; cases G.ev e with
  | own t r k x => cases x <;> simp <;> infer_instance
  | _ => simp <;> infer_instance
instance (x : E) : Decidable (G.IsMbarInit x) := by
  unfold Exec.IsMbarInit; cases G.ev x with
  | own t r k x => cases x with
    | acc a => rcases a with ⟨fp, a⟩; cases a <;> simp <;> infer_instance
    | _ => simp <;> infer_instance
  | _ => simp <;> infer_instance
instance (bulk : Bool) (c : E) : Decidable (G.IsCommitGroup bulk c) := by
  unfold Exec.IsCommitGroup; cases G.ev c with
  | own t r k x => cases x <;> simp <;> infer_instance
  | _ => simp <;> infer_instance
instance (x : E) : Decidable (G.IsBulk x) := by unfold Exec.IsBulk; infer_instance
instance (a b : E) : Decidable (G.SameThread a b) := by
  unfold Exec.SameThread; cases G.ev a <;> cases G.ev b <;> simp <;> infer_instance
instance (a b : E) : Decidable (G.MorallyStrong a b) := by unfold Exec.MorallyStrong; infer_instance
instance (a b : E) : Decidable (G.AtomicWith a b) := by unfold Exec.AtomicWith; infer_instance
instance (b : E) : Decidable (G.Effect b) := by unfold Exec.Effect; infer_instance
instance (b : E) : Decidable (G.WriteOnly b) := by unfold Exec.WriteOnly; infer_instance
instance (a b : E) : Decidable (G.SameWrite a b) := by unfold Exec.SameWrite; infer_instance
instance (e : E) : Decidable (G.mbUpdate e) := by
  unfold Exec.mbUpdate
  cases G.upd? e with
  | none => exact isFalse (by simp)
  | some u => cases u <;> first | exact isTrue (.inl ⟨_, _, rfl⟩) | exact isTrue (.inr rfl) | exact isFalse (by simp)

variable [DecidableRel G.ro] [∀ w l r, Decidable (G.rf w l r)] [DecidableRel G.co] [DecidableRel G.sc]

instance (a b : E) : Decidable (G.po a b) := by
  unfold Exec.po; cases G.ev a <;> cases G.ev b <;> simp <;> infer_instance
instance (f x : E) : Decidable (G.Restricts f x) := by
  unfold Exec.Restricts; cases G.ev f with
  | own t r k y => cases y with
    | fence f => cases f with
      | restricted c => cases c <;> simp <;> infer_instance
      | _ => simp <;> infer_instance
    | _ => simp <;> infer_instance
  | _ => simp <;> infer_instance
instance (w r : E) : Decidable (G.Hop w r) := by unfold Exec.Hop; infer_instance
instance (x w : E) : Decidable (∃ t r k k' a b, G.ev x = .own t r k a ∧ G.ev w = .own t r k' b ∧ k < k') := by
  cases G.ev x <;> cases G.ev w <;> simp <;> infer_instance
instance (x s : E) : Decidable (G.Joins x s) := by unfold Exec.Joins; infer_instance
/-- The relation of `Obs`'s second closure: reads-from between steps atomic with each other. -/
def RfAt (a b : E) : Prop := (∃ l, G.rf a l b) ∧ G.AtomicWith a b
instance (a b : E) : Decidable (RfAt G a b) := by unfold RfAt; infer_instance
/-- `Obs`, its closures passed (`tabTransGen`), a default saturating each query where none is. -/
instance decObs [DecidableRel (Relation.TransGen G.Hop)] [DecidableRel (Relation.TransGen (RfAt G))] :
    DecidableRel G.Obs := fun a b => by unfold Exec.Obs; exact inferInstanceAs (Decidable (_ ∨ Relation.TransGen (RfAt G) a b ∧ _))

/-- `Exec.CommitsBetween`, by its recursion. -/
def decCommits (bulk : Bool) (b : E) : (k : Nat) → (c : E) → Decidable (G.CommitsBetween bulk c b k)
  | 0, _ => by unfold Exec.CommitsBetween; infer_instance
  | k + 1, c => by
    have := fun c' => decCommits bulk b k c'
    unfold Exec.CommitsBetween; infer_instance
instance (bulk : Bool) (c b : E) (k : Nat) : Decidable (G.CommitsBetween bulk c b k) := decCommits G bulk b k c
instance (a j : E) (c : AsyncOp) (b : E) : Decidable (G.TrackedByArm a j c b) := by
  unfold Exec.TrackedByArm; split <;> infer_instance
instance (a s : E) : Decidable (G.CompletedBy a s) := by
  unfold Exec.CompletedBy Exec.Issued; simp only [and_assoc, exists_and_left]; infer_instance
instance (x y : E) : Decidable (G.Pipe x y) := by
  unfold Exec.Pipe Exec.Issued; simp only [and_assoc, exists_and_left]; infer_instance
instance (x w : E) : Decidable (G.RelPattern x w) := by unfold Exec.RelPattern; infer_instance
instance (r y : E) : Decidable (G.AcqPattern r y) := by unfold Exec.AcqPattern; infer_instance
/-- A release side observed: `x`'s release side holds a write an observation chain carries to `r` (`Sync`'s first two
conjuncts, tabled apart by `withTables`). -/
def RelObs (x r : E) : Prop := ∃ w, G.RelPattern x w ∧ G.Obs w r
instance decRelObs [DecidableRel G.Obs] : DecidableRel (RelObs G) := fun x r => by unfold RelObs; infer_instance
theorem sync_iff (x y : E) : G.Sync x y ↔ (G.sc x y ∨ ∃ r, RelObs G x r ∧ G.AcqPattern r y) ∧ G.MorallyStrong x y ∧
    x ≠ y := by
  unfold Exec.Sync RelObs
  exact ⟨fun ⟨h, h4⟩ => ⟨h.imp id fun ⟨w, r, h1, h2, h3⟩ => ⟨r, ⟨w, h1, h2⟩, h3⟩, h4⟩,
    fun ⟨h, h4⟩ => ⟨h.imp id fun ⟨r, ⟨w, h1, h2⟩, h3⟩ => ⟨w, r, h1, h2, h3⟩, h4⟩⟩
/-- `Sync`, one existential at a time through `RelObs` (`N³` with it tabled, not `N⁴`). -/
instance decSync [DecidableRel (RelObs G)] : DecidableRel G.Sync := fun x y => decidable_of_iff _ (sync_iff G x y).symm
instance (t t' : I.Th) : Decidable (G.Prereq t t') := by unfold Exec.Prereq; infer_instance
instance (w : E) (a : AsyncWait) : Decidable (∃ t r k, G.ev w = .own t r k (.asyncWait a)) := by
  cases G.ev w with
  | own t r k x => cases x <;> simp <;> infer_instance
  | _ => simp <;> infer_instance
instance (w : E) : Decidable (G.IsStart w) := by unfold Exec.IsStart; infer_instance
/-- `AfterGrid`, its threads read off the two events. -/
theorem afterGrid_iff (u w : E) : G.AfterGrid u w ↔ G.IsStart w ∧
    ((G.thOf w).any fun t' => (G.thOf u).any fun t => decide (G.Prereq t t')) = true := by
  simp only [Exec.AfterGrid, Option.any_eq_true, decide_eq_true_eq]
  exact and_congr_right fun _ => ⟨fun ⟨t, t', h, h', hp⟩ => ⟨t', h', t, h, hp⟩, fun ⟨t', h', t, h, hp⟩ => ⟨t, t', h, h', hp⟩⟩
instance (u w : E) : Decidable (G.AfterGrid u w) := decidable_of_iff _ (afterGrid_iff G u w).symm
instance (a : E) : Decidable (G.IsWait a) := by unfold Exec.IsWait; infer_instance
/-- `Ended`, read off each event. -/
theorem ended_iff (D : E → Prop) [DecidablePred D] (t : I.Th) : G.Ended D t ↔ ∃ e, D e ∧ (match G.ev e with
    | .own t' _ _ .exit => decide (t' = t)
    | .own _ _ _ (.issue (.tryCancel r)) => decide (G.answer r = some (some (G.clu (G.cta t))))
    | _ => false) = true := by
  unfold Exec.Ended
  refine exists_congr fun e => and_congr_right fun _ => ?_
  cases G.ev e with
  | own t' r k x => cases x with
    | issue c => cases c <;> simp
    | _ => simp
  | _ => simp
instance (D : E → Prop) [DecidablePred D] (t : I.Th) : Decidable (G.Ended D t) := decidable_of_iff _ (ended_iff G D t).symm
instance decWaitsFor : DecidableRel G.Enables := fun a b => by
  unfold Exec.Enables
  rw [and_left_comm]
  infer_instance
instance (a b : E) : Decidable (G.Dep a b) := by unfold Exec.Dep; infer_instance
instance decBefore [DecidableRel G.Enables] : DecidableRel G.Before := fun a b =>
  decTransGen (fun a b => G.Enables a b ∨ G.Dep a b) a b
instance (u v : E) : Decidable (G.CausalPo u v) := by unfold Exec.CausalPo; infer_instance
/-- `TcSync`'s write side observed by `r` (tabled apart by `withTables`). -/
def TcRelObs (u r : E) : Prop := ∃ w, (u = w ∨ G.po u w) ∧ G.Obs w r
instance decTcRelObs [DecidableRel G.Obs] : DecidableRel (TcRelObs G) := fun u r => by unfold TcRelObs; infer_instance
theorem tcSync_iff (u v : E) : G.TcSync u v ↔
    G.tcBeforeFence u ∧ G.tcAfterFence v ∧ ∃ r, TcRelObs G u r ∧ G.blocks r ∧ G.po r v := by
  unfold Exec.TcSync TcRelObs
  exact and_congr_right fun _ => and_congr_right fun _ => ⟨fun ⟨w, r, hw, ho, hb, hp⟩ => ⟨r, ⟨w, hw, ho⟩, hb, hp⟩,
    fun ⟨r, ⟨w, hw, ho⟩, hb, hp⟩ => ⟨w, r, hw, ho, hb, hp⟩⟩
/-- `TcSync`, one existential at a time through `TcRelObs` (`N³` with it tabled). -/
instance decTcSync [DecidableRel (TcRelObs G)] : DecidableRel G.TcSync := fun u v =>
  decidable_of_iff _ (tcSync_iff G u v).symm

instance decCarries [DecidableRel G.Sync] [DecidableRel G.TcSync] (x : E) : DecidableRel (G.Carries x) := fun u v => by
  unfold Exec.Carries; infer_instance

/-- The synchronizations' ends that order `x`, and whether it accesses Tensor Memory, which `tcgen05`'s order. -/
def kind (x : E) : List Bool × Bool :=
  ((FinEnum.toList E).map fun f => decide (G.Restricts f x), decide (∃ l, G.In x l ∧ G.space l = .tmem))
theorem carries_kind {x y : E} (h : kind G x = kind G y) : G.Carries x = G.Carries y := by
  have hc : ∀ f, G.Restricts f x ↔ G.Restricts f y := fun f =>
    decide_eq_decide.1 (List.map_inj_left.1 (congrArg Prod.fst h) f (FinEnum.mem_toList f))
  have ht := decide_eq_decide.1 (congrArg Prod.snd h)
  funext u v
  simp only [Exec.Carries, hc, ht]
/-- Every event's paths, tabled: one closure for each `kind`. -/
def PathT : Type := {t : Array (Array (List E)) // ∀ x a b,
  b ∈ (t.getD (FinEnum.equiv x) #[]).getD (FinEnum.equiv a) [] ↔ Relation.TransGen (G.Carries x) a b}
def tabPaths [DecidableRel G.Sync] [DecidableRel G.TcSync] : PathT G :=
  let ks := Array.ofFn fun i : Fin (FinEnum.card E) => kind G (FinEnum.equiv.symm i)
  let k : E → List Bool × Bool := fun x => ks.getD (FinEnum.equiv x) ([], false)
  have hk : ∀ x, k x = kind G x := fun x => by simp [k, ks, Array.getD, Fin.is_lt]
  let reps := (FinEnum.toList E).foldl (fun r x => if r.any (k · == k x) then r else x :: r) []
  let tabs := reps.map fun r => (r, (tabTransGen (G.Carries r)).1)
  let row : E → Array (List E) := fun x =>
    ((tabs.find? fun p => k p.1 == k x).map (·.2)).getD (tabTransGen (G.Carries x)).1
  have hr : ∀ x a b, b ∈ (row x).getD (FinEnum.equiv a) [] ↔ Relation.TransGen (G.Carries x) a b := fun x a b => by
    simp only [row]
    cases hf : tabs.find? fun p => k p.1 == k x with
    | none => exact (tabTransGen (G.Carries x)).2 a b
    | some p =>
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hf)
      have he := List.find?_some hf
      simp only [beq_iff_eq, hk] at he
      simp only [Option.map_some, Option.getD_some]
      exact ((tabTransGen (G.Carries r)).2 a b).trans (by rw [carries_kind G he])
  let t := Array.ofFn fun i : Fin (FinEnum.card E) => row (FinEnum.equiv.symm i)
  ⟨t, fun x a b => by
    have ht : t.getD (FinEnum.equiv x) #[] = row x := by simp [t, Array.getD, Fin.is_lt]
    rw [ht]; exact hr x a b⟩
def PathT.dec {G : Exec I E} (t : PathT G) (x : E) : DecidableRel (Relation.TransGen (G.Carries x)) := fun a b =>
  decidable_of_iff _ (t.2 x a b)
instance decAlong [∀ x, DecidableRel (Relation.TransGen (G.Carries x))] (x : E) : DecidableRel (G.Along x) := fun a b =>
  decidable_of_iff (b = a ∨ Relation.TransGen (G.Carries x) a b) Relation.reflTransGen_iff_eq_or_transGen.symm
instance decAloneBefore [DecidableRel G.CompletedBy] [DecidableRel G.Joins] : DecidableRel G.AloneBefore := fun x s => by
  unfold Exec.AloneBefore; infer_instance
instance decReach [DecidableRel G.AloneBefore] [∀ x, DecidableRel (G.Along x)] : DecidableRel G.BaseCause := fun x y => by
  unfold Exec.BaseCause; infer_instance
instance (o : Option AsyncOperand) (a : Nat) : Decidable (∃ ok, o = some (.map a ok)) :=
  decidable_of_iff (o = some (.map a true) ∨ o = some (.map a false))
    ⟨fun h => h.elim (⟨_, ·⟩) (⟨_, ·⟩), fun ⟨ok, h⟩ => by cases ok; exacts [.inr h, .inl h]⟩
instance (q f a : E) : Decidable (G.ProxyFence q f a) := by
  unfold Exec.ProxyFence
  refine @instDecidableAnd _ _ inferInstance ?_
  split
  · rename_i w _ _
    cases w <;> infer_instance
  all_goals infer_instance
/-- `f` is no `.read` wait (`Exec.Surfaces`). -/
instance (f : E) : Decidable (∀ t r k n, G.ev f ≠ .own t r k (.asyncWait (.groupRead n))) := by
  cases G.ev f with
  | own t r k x => cases x with
    | asyncWait d => cases d <;> simp <;> infer_instance
    | _ => simp <;> infer_instance
  | _ => simp <;> infer_instance
instance decSurfaces [DecidableRel G.CompletedBy] : DecidableRel G.Surfaces := fun x f => by
  unfold Exec.Surfaces; infer_instance
/-- `x` reaches `z` ordered as a generic access is (`ProxyPreserved`'s first half, tabled apart by `withTables`). -/
def Up (x z : E) : Prop := ∃ f, G.BaseCause x f ∧ G.Surfaces x f ∧ G.Along x f z
theorem up_iff (x z : E) : Up G x z ↔ if G.proxy x = .generic then G.BaseCause x z else
    ∃ f, G.Surfaces x f ∧ G.BaseCause x f ∧ G.Along x f z := by
  unfold Up
  split
  · rename_i hx
    exact ⟨fun ⟨_, ⟨s, hs, hf⟩, _, hz⟩ => ⟨s, hs, hf.trans hz⟩, fun h => ⟨z, h, .inl hx, .refl⟩⟩
  · exact exists_congr fun f => and_left_comm
/-- `Up`, a generic `x`'s read off `BaseCause`. -/
instance decUp [DecidableRel G.Surfaces] [DecidableRel G.BaseCause] [∀ x, DecidableRel (G.Along x)] : DecidableRel (Up G) :=
  fun x z => decidable_of_iff _ (up_iff G x z).symm
instance (f : E) : Decidable (∃ t r k, G.ev f = .own t r k (.fence .aliased)) := by
  cases G.ev f with
  | own t r k x => cases x with
    | fence f => cases f <;> simp <;> infer_instance
    | _ => simp <;> infer_instance
  | _ => simp <;> infer_instance
/-- `x`, surfaced, reaches `z` in the generic proxy at `y`'s address (`Exec.Across`). -/
def To (x y z : E) : Prop := G.address x = G.address y ∧ Up G x z ∨
  ∃ a, ((∃ t r k, G.ev a = .own t r k (.fence .aliased)) ∨ G.IsStart a) ∧ Up G x a ∧ G.Along x a z
theorem to_iff (x y z : E) : To G x y z ↔ ∃ f, G.BaseCause x f ∧ G.Surfaces x f ∧ G.Across x y f z := by
  constructor
  · rintro (⟨ha, f, hf, hs, hz⟩ | ⟨a, ha, ⟨f, hf, hs, hz⟩, h⟩)
    exacts [⟨f, hf, hs, .inl ⟨ha, hz⟩⟩, ⟨f, hf, hs, .inr ⟨a, ha, hz, h⟩⟩]
  · rintro ⟨f, hf, hs, ⟨ha, hz⟩ | ⟨a, ha, hz, h⟩⟩
    exacts [.inl ⟨ha, f, hf, hs, hz⟩, .inr ⟨a, ha, ⟨f, hf, hs, hz⟩, h⟩]
instance [DecidableRel (Up G)] [∀ x, DecidableRel (G.Along x)] (x y z : E) : Decidable (To G x y z) := by
  unfold To; infer_instance
/-- `g` ends a proxy fence of `y` (tabled apart by `withTables`). -/
def Fences (g y : E) : Prop := ∃ q, G.ProxyFence q g y
instance : DecidableRel (Fences G) := fun g y => by unfold Fences; infer_instance
theorem pp_iff (x y : E) : G.ProxyPreserved x y ↔ x ≠ y ∧
    (G.BaseCause x y ∧ G.proxy x = G.proxy y ∧ G.ctaOf x = G.ctaOf y ∧ G.address x = G.address y ∨
    G.proxy y = .generic ∧ To G x y y ∨
      ∃ g, Fences G g y ∧ G.Along x g y ∧ ∃ q, G.ProxyFence q g y ∧ To G x y q ∧ G.Along x q g) := by
  unfold Exec.ProxyPreserved Fences
  simp only [to_iff]
  refine and_congr_right fun _ => or_congr_right ⟨?_, ?_⟩
  · rintro ⟨f, hf, hs, ⟨hy, h⟩ | ⟨q, g, hp, h1, h2, h3⟩⟩
    exacts [.inl ⟨hy, f, hf, hs, h⟩, .inr ⟨g, ⟨q, hp⟩, h3, q, hp, ⟨f, hf, hs, h1⟩, h2⟩]
  · rintro (⟨hy, f, hf, hs, h⟩ | ⟨g, -, h3, q, hp, ⟨f, hf, hs, h1⟩, h2⟩)
    exacts [⟨f, hf, hs, .inl ⟨hy, h⟩⟩, ⟨f, hf, hs, .inr ⟨q, g, hp, h1, h2, h3⟩⟩]
/-- `ProxyPreserved`, one existential at a time through `Up` and `Fences`. -/
instance decPPBase [DecidableRel (Up G)] [DecidableRel (Fences G)] [DecidableRel G.BaseCause]
    [∀ x, DecidableRel (G.Along x)] : DecidableRel G.ProxyPreserved := fun x y => decidable_of_iff _ (pp_iff G x y).symm
instance decInitSignal [DecidableRel G.BaseCause] : DecidableRel G.MbarInitSignal := fun x s => by
  unfold Exec.MbarInitSignal; infer_instance
instance decCause [DecidableRel G.Obs] [DecidableRel G.ProxyPreserved] [DecidableRel G.MbarInitSignal] : DecidableRel G.Cause :=
  fun x y => by unfold Exec.Cause; infer_instance
instance decPrior [DecidableRel G.BaseCause] [DecidableRel G.Before] : DecidableRel G.BaseOrBefore := fun x y => by
  unfold Exec.BaseOrBefore; infer_instance

end Decide

/-! ## Bounded forms

`ScPerLoc` quantifies over every set of events (`S : Set E`); it equals the same statement over the cliques of
events pairwise atomic with each other, enumerated as sublists (`cliques`, complete by `mem_cliques`):
`scPerLoc_iff`. -/

section Cliques

variable {α : Type} (adj : α → α → Bool)

/-- The sublists of a list whose members are pairwise `adj`, each member before the later ones. -/
def cliques : List α → List (List α)
  | [] => [[]]
  | x :: xs => cliques xs ++ (cliques (xs.filter (adj x))).map (x :: ·)
termination_by l => l.length
decreasing_by
  all_goals simp_wf
  · have := List.length_filter_le (adj x) xs; omega

theorem cliques_cons (x : α) (xs : List α) :
    cliques adj (x :: xs) = cliques adj xs ++ (cliques adj (xs.filter (adj x))).map (x :: ·) := by
  rw [cliques]

theorem mem_cliques : ∀ (n : Nat) (l s : List α), l.length ≤ n →
    (s ∈ cliques adj l ↔ s.Sublist l ∧ s.Pairwise (fun a b => adj a b = true)) := by
  intro n
  induction n with
  | zero =>
    intro l s hl
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp only [cliques, List.mem_singleton, List.sublist_nil]
    constructor
    · rintro rfl; simp
    · exact fun h => h.1
  | succ n ih =>
    intro l s hl
    cases l with
    | nil =>
      simp only [cliques, List.mem_singleton, List.sublist_nil]
      constructor
      · rintro rfl; simp
      · exact fun h => h.1
    | cons x xs =>
      have hxs : xs.length ≤ n := by simp at hl; omega
      have hf : (xs.filter (adj x)).length ≤ n := le_trans (List.length_filter_le _ _) hxs
      rw [cliques_cons, List.mem_append, List.mem_map, ih xs s hxs]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨r, hr, rfl⟩)
        · exact ⟨h1.cons x, h2⟩
        · rw [ih _ r hf] at hr
          refine ⟨hr.1.trans (List.filter_sublist) |>.cons₂ x, List.pairwise_cons.2 ⟨fun b hb => ?_, hr.2⟩⟩
          exact (List.mem_filter.1 (hr.1.subset hb)).2
      · rintro ⟨hs, hp⟩
        rcases List.sublist_cons_iff.1 hs with h | ⟨r, rfl, hr⟩
        · exact Or.inl ⟨h, hp⟩
        · rw [List.pairwise_cons] at hp
          refine Or.inr ⟨r, (ih _ r hf).2 ⟨?_, hp.2⟩, rfl⟩
          have := hr.filter (adj x)
          rwa [List.filter_eq_self.2 (fun b hb => hp.1 b hb)] at this

/-- An upper bound on how many cliques `cliques` gives: one more than, for each member, two to the number of later
members it is `adj` to. -/
def cliqueBound : List α → Nat
  | [] => 1
  | x :: xs => cliqueBound xs + 2 ^ (xs.filter (adj x)).length

end Cliques

section Decide2

variable {E : Type} [FinEnum E] [FinEnum I.Th] [FinEnum I.Loc] (G : Exec I E)
  [DecidableRel G.ro] [∀ w l r, Decidable (G.rf w l r)] [DecidableRel G.co] [DecidableRel G.sc]

/-- Ask which writes precede `b` before looking through their bytes for a from-read edge. -/
instance (a b : E) : Decidable (G.Com a b) := by
  unfold Exec.Com
  simp only [← and_assoc, exists_and_right]
  simp only [@and_comm _ (G.co _ b)]
  infer_instance

/-- Events eligible for `ScPerLoc`, in the enumeration's order. -/
def eligible : List E := (FinEnum.toList E).filter fun a => G.AtomicWith a a

/-- Two events atomic with each other both ways, the relation `ScPerLoc`'s sets are pairwise in. -/
def atomicBoth (a b : E) : Bool := decide (G.AtomicWith a b ∧ G.AtomicWith b a)

theorem scPerLoc_iff : G.ScPerLoc ↔ ∀ S ∈ cliques (atomicBoth G) (eligible G),
    ∀ x : {a // a ∈ S}, ¬Relation.TransGen (fun a b : {a // a ∈ S} => G.po a b ∨ G.Com a b) x x := by
  have hnd : (FinEnum.toList E).Nodup := FinEnum.nodup_toList
  have hsymm : Std.Symm (fun a b => G.AtomicWith a b ∧ G.AtomicWith b a) := ⟨fun _ _ h => ⟨h.2, h.1⟩⟩
  constructor
  · intro h S hS x
    rw [mem_cliques _ _ _ _ le_rfl] at hS
    have hp : S.Pairwise (fun a b => G.AtomicWith a b ∧ G.AtomicWith b a) :=
      hS.2.imp fun hab => by simpa [atomicBoth] using hab
    refine h {a | a ∈ S} ?_ x
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    by_cases he : a = b
    · subst b
      simpa using (List.mem_filter.1 (hS.1.subset ha)).2
    exact (hp.forall ha hb he).1
  · intro h S hms x hx
    classical
    let s := (FinEnum.toList E).filter fun a => decide (a ∈ S)
    have hmem : ∀ a, a ∈ s ↔ a ∈ S := fun a => by simp [s, FinEnum.mem_toList]
    have hsub : s.Sublist (eligible G) := by
      have : s = (eligible G).filter (fun a => decide (a ∈ S)) := by
        unfold eligible
        rw [List.filter_filter]
        apply List.filter_congr
        intro a _
        by_cases h : a ∈ S
        · have := hms ⟨a, h⟩ ⟨a, h⟩; simp [h, this]
        · simp [h]
      rw [this]; exact List.filter_sublist
    have hpw : s.Pairwise (fun a b => atomicBoth G a b = true) :=
      (hnd.filter _).pairwise_of_forall_ne fun a ha b hb _ => by
        simp only [atomicBoth, decide_eq_true_eq]
        exact ⟨hms ⟨a, (hmem a).1 ha⟩ ⟨b, (hmem b).1 hb⟩, hms ⟨b, (hmem b).1 hb⟩ ⟨a, (hmem a).1 ha⟩⟩
    let f : S → {a // a ∈ s} := fun a => ⟨a, (hmem _).2 a.property⟩
    exact h s ((mem_cliques _ _ _ _ le_rfl).2 ⟨hsub, hpw⟩) (f x)
      (Relation.TransGen.lift f (fun _ _ he => he) _ _ hx)

end Decide2

/-! ## The axioms, the faults and progress decided

`WF` and `Admitted` are structures. Each field's statement is taken from its projection's type by unification
(`concl`), so no statement is copied, and `wf_iff` and `admitted_iff` decide each structure by its fields; adding or
removing a field breaks them. `HangAt` quantifies over unbounded sets and executions. Its last conjunct, an existential
over the execution of the events done, is found by unifying the definition with its conjunction (`splitLast`), so the
audit decides it at the checker's own sets and executions. -/

/-- The conclusion of an implication, found by unification: a structure field's statement from its projection. -/
abbrev concl {P T : Prop} (_ : P → T) : Prop := T

/-- A conjunction of five propositions and an existential, split into the five and the existential's predicate. -/
abbrev splitLast {β : Type} {A B C D F : Prop} {p : β → Prop} {P : Prop}
    (_ : P = (A ∧ B ∧ C ∧ D ∧ F ∧ Exists p)) :
    Prop × (β → Prop) := (A ∧ B ∧ C ∧ D ∧ F, p)

section Decide3

variable {E : Type} [FinEnum E] [FinEnum I.Th] [FinEnum I.Loc] (G : Exec I E)
  [DecidableRel G.ro] [∀ w l r, Decidable (G.rf w l r)] [DecidableRel G.co] [DecidableRel G.sc]

instance (src : E → I.Loc → Prop) [∀ w l, Decidable (src w l)] (fp : List I.Loc) (v : Val) :
    Decidable (G.Returns src fp v) := by
  unfold Exec.Returns; simp only [← imp_forall_iff]; infer_instance

instance : Decidable (concl (@Exec.WF.rf_wf I E G)) := by unfold concl; infer_instance
instance : Decidable (concl (@Exec.WF.rf_total I E G)) := by unfold concl; infer_instance
/-- `rf_unique` with its quantifiers in its premises' order (the definition's order tests them innermost, `N³·L`). -/
theorem rfUnique_iff : concl (@Exec.WF.rf_unique I E G) ↔ ∀ r l w, G.rf w l r → ∀ w', G.rf w' l r → w = w' :=
  ⟨fun h r l w hw w' hw' => h w w' l r hw hw', fun h w w' l r hw hw' => h r l w hw w' hw'⟩
instance : Decidable (concl (@Exec.WF.rf_unique I E G)) := decidable_of_iff _ (rfUnique_iff G).symm
instance : Decidable (concl (@Exec.WF.rv_wf I E G)) := by unfold concl; infer_instance
instance : Decidable (concl (@Exec.WF.co_wf I E G)) := by unfold concl; infer_instance
instance : Decidable (concl (@Exec.WF.co_irrefl I E G)) := by unfold concl; infer_instance
instance : Decidable (concl (@Exec.WF.co_trans I E G)) := by unfold concl; infer_instance
instance : Decidable (concl (@Exec.WF.co_total I E G)) := by unfold concl; infer_instance
instance : Decidable (concl (@Exec.WF.co_init I E G)) := by unfold concl; infer_instance
instance : Decidable (concl (@Exec.WF.sc_wf I E G)) := by unfold concl; infer_instance
instance : Decidable (concl (@Exec.WF.sc_total I E G)) := by unfold concl; infer_instance

theorem wf_iff : G.WF ↔ concl (@Exec.WF.rf_wf I E G) ∧ concl (@Exec.WF.rf_total I E G) ∧
    concl (@Exec.WF.rf_unique I E G) ∧ concl (@Exec.WF.rv_wf I E G) ∧ concl (@Exec.WF.co_wf I E G) ∧
    concl (@Exec.WF.co_irrefl I E G) ∧ concl (@Exec.WF.co_trans I E G) ∧ concl (@Exec.WF.co_total I E G) ∧
    concl (@Exec.WF.co_init I E G) ∧ concl (@Exec.WF.sc_wf I E G) ∧ concl (@Exec.WF.sc_total I E G) :=
  ⟨fun h => ⟨h.rf_wf, h.rf_total, h.rf_unique, h.rv_wf, h.co_wf, h.co_irrefl, h.co_trans, h.co_total, h.co_init,
      h.sc_wf, h.sc_total⟩,
   fun ⟨a, b, c, d, e, f, g, i, j, k, m⟩ => ⟨a, b, c, d, e, f, g, i, j, k, m⟩⟩

instance : Decidable G.WF := decidable_of_iff _ (wf_iff G).symm

instance [DecidableRel G.Before] : Decidable G.NoThinAir := by unfold Exec.NoThinAir; infer_instance
instance : Decidable G.WaitsSatisfied := by unfold Exec.WaitsSatisfied; simp only [Option.mem_def]; infer_instance
theorem gridsEnded_iff : G.GridsEnded ↔
    ∀ w, G.IsStart w → ∀ t' ∈ G.thOf w, ∀ t, G.Prereq t t' → G.Ended (fun _ => True) t :=
  ⟨fun h w hw t' ht t => h w t t' hw ht, fun h w t t' hw ht => h w hw t' ht t⟩
instance : Decidable G.GridsEnded := decidable_of_iff _ (gridsEnded_iff G).symm
/-- `CohCause` with `Cause` asked first, a table lookup, so `Com`'s from-read arm (an existential over writes and
locations) is decided only where causality runs back. -/
theorem cohCause_iff : G.CohCause ↔ ∀ a b, G.Cause b a → ¬G.IsNc a → ¬G.IsNc b → ¬G.Com a b := by
  unfold Exec.CohCause
  exact forall_congr' fun a => forall_congr' fun b => by tauto
instance [DecidableRel G.Cause] : Decidable G.CohCause := by
  rw [cohCause_iff]; infer_instance
instance (f : E) : Decidable (∃ t r k c, G.ev f = .own t r k (.fence (.restricted c))) := by
  cases G.ev f with
  | own t r k x => cases x with
    | fence a => cases a <;> simp <;> infer_instance
    | _ => simp <;> infer_instance
  | _ => simp <;> infer_instance
/-- `BaseAcyclic`. Where no operation comes back to itself by steps that carry it, whose closures are tabled, no event
does by steps that carry every operation; elsewhere those steps are closed, read off their kinds (`Exec.every_iff`). -/
instance [DecidableRel G.Sync] [∀ x, DecidableRel (Relation.TransGen (G.Carries x))] : Decidable G.BaseAcyclic :=
  if h : ∀ x, ¬Relation.TransGen (G.Carries x) x x then
    isTrue fun x hx => h x (Relation.TransGen.mono (fun _ _ hs => hs x) _ _ hx)
  else
    let _ : DecidableRel fun u v => ∀ z, G.Carries z u v := fun _ _ => decidable_of_iff _ Exec.every_iff.symm
    inferInstanceAs (Decidable (∀ x, ¬Relation.TransGen (fun u v => ∀ z, G.Carries z u v) x x))

instance decRmwAfterSource : Decidable G.RmwAfterSource := by unfold Exec.RmwAfterSource; infer_instance

/-- A sufficient check for `ScPerLoc`. On a cycle from one of its sets, each edge joins a pair `AtomicWith`. -/
def AtomicRel (a b : E) : Prop := G.AtomicWith a b ∧ (G.po a b ∨ G.Com a b)
instance : DecidableRel (AtomicRel G) := fun a b => by unfold AtomicRel; infer_instance

/-- A cycle in a clique can start at a memory operation if it contains one. From there all the
other memory operations must be atomic with it, even if a fence lies in between. -/
theorem scPerLoc_of (h : ∀ x, ¬Relation.TransGen (fun a b => AtomicRel G a b ∧
    (G.IsMemOp b → G.IsMemOp x ∧ G.AtomicWith x b)) x x) : G.ScPerLoc := by
  intro S hms x hx
  let r := fun a b : S => G.po a b ∨ G.Com a b
  by_cases m : ∃ y : S, G.IsMemOp y ∧ Relation.TransGen r y y
  · obtain ⟨y, hy, p⟩ := m
    exact h y (Relation.TransGen.lift Subtype.val (fun a b e => ⟨⟨hms a b, e⟩, fun _ => ⟨hy, hms y b⟩⟩) y y p)
  have go : ∀ a b : S, Relation.TransGen r a b → Relation.TransGen r b a →
      Relation.TransGen (fun a b => AtomicRel G a b ∧ (G.IsMemOp b → G.IsMemOp x ∧ G.AtomicWith x b))
        a.val b.val := by
    intro a b p
    induction p with
    | single q =>
      exact fun t => .single ⟨⟨hms _ _, q⟩, fun v => (m ⟨_, v, t.tail q⟩).elim⟩
    | tail p q ih =>
      exact fun t => (ih (t.head q)).tail ⟨⟨hms _ _, q⟩, fun v => (m ⟨_, v, (t.trans p).tail q⟩).elim⟩
  exact h x (go _ _ hx hx)

/-- `ScPerLoc` by `scPerLoc_of` where it suffices, else by the cliques (`scPerLoc_iff`). -/
instance : Decidable G.ScPerLoc :=
  let _ := (tab (AtomicRel G)).dec
  let _ := (tab G.AtomicWith).dec
  if h : ∀ x, ¬Relation.TransGen (fun a b => AtomicRel G a b ∧
      (G.IsMemOp b → G.IsMemOp x ∧ G.AtomicWith x b)) x x then isTrue (scPerLoc_of G h)
  else decidable_of_iff _ (scPerLoc_iff G).symm

theorem admitted_iff : G.Admitted ↔ concl (@Exec.Admitted.wf I E G) ∧ concl (@Exec.Admitted.noThinAir I E G) ∧
    concl (@Exec.Admitted.waitsSatisfied I E G) ∧ concl (@Exec.Admitted.gridsEnded I E G) ∧
    concl (@Exec.Admitted.cohCause I E G) ∧
    concl (@Exec.Admitted.baseAcyclic I E G) ∧ concl (@Exec.Admitted.rmwAfterSource I E G) ∧
    concl (@Exec.Admitted.scPerLoc I E G) :=
  ⟨fun h => ⟨h.wf, h.noThinAir, h.waitsSatisfied, h.gridsEnded, h.cohCause, h.baseAcyclic, h.rmwAfterSource, h.scPerLoc⟩,
   fun ⟨a, b, c, d, e, f, i, j⟩ => ⟨a, b, c, d, e, f, i, j⟩⟩

instance [DecidableRel G.Cause] [Decidable G.BaseAcyclic] [DecidableRel G.Enables] : Decidable G.Admitted :=
  decidable_of_iff _ (admitted_iff G).symm

instance (y : E) (l : I.Loc) : Decidable (G.Remote y l) := by unfold Exec.Remote; infer_instance
instance [DecidableRel G.BaseOrBefore] (c : I.Cta) (y : E) : Decidable (G.InLifetime c y) := by
  unfold Exec.InLifetime; infer_instance
instance (y : E) (l : I.Loc) : Decidable (G.CancelIn y l) :=
  decidable_of_iff (G.In y l ∧ ∃ i, G.issueOf y = some i ∧
      (match G.asyncOp i with | some (.tryCancel _) => true | _ => false) = true) <| by
    unfold Exec.CancelIn Exec.Issued
    refine and_congr_right fun _ => exists_congr fun i => ?_
    cases G.asyncOp i with
    | none => simp
    | some c => cases c <;> simp
instance [DecidableRel G.BaseOrBefore] : Decidable G.OutsideLifetime := by unfold Exec.OutsideLifetime; infer_instance
instance (i : E) : Decidable (G.ReadsLeftover i) := by unfold Exec.ReadsLeftover; infer_instance
/-- An existential over pairs, its body found by unification (as with `splitLast`). -/
abbrev pairBody {α : Type} {p : α → α → Prop} {Q : Prop} (_ : Q = ∃ a b, p a b) : α → α → Prop := p

/-- The racing pair the runner prints, obtained from `Exec.RaceAt` by fixing its events and ranging over locations. -/
abbrev RacePair (a b : E) : Prop := ∃ l, pairBody (Q := G.RaceAt l) rfl a b

theorem race_iff : G.Race ↔ ∃ a b, RacePair G a b :=
  ⟨fun ⟨l, a, b, h⟩ => ⟨a, b, l, h⟩, fun ⟨a, b, l, h⟩ => ⟨l, a, b, h⟩⟩

instance [DecidableRel G.AtomicWith] [DecidableRel G.Cause] (a b : E) : Decidable (RacePair G a b) := by
  simp only [RacePair, pairBody, exists_and_left]; infer_instance

instance [DecidableRel G.Cause] : Decidable G.Race := decidable_of_iff _ (race_iff G).symm
instance [DecidableRel G.BaseOrBefore] : Decidable G.UnwaitedPhase := by
  unfold Exec.UnwaitedPhase; simp only [Option.mem_def]; infer_instance
instance : Decidable G.Invalid := by unfold Exec.Invalid; simp only [Option.mem_def]; infer_instance
instance : Decidable G.NcWritten := by unfold Exec.NcWritten; infer_instance
instance : Decidable G.Leak := by unfold Exec.Leak; infer_instance
/-- `RetryCancel` with its quantifiers in its premises' order (avoiding `N⁴·L` enumeration in `Cert.verdict`). -/
theorem retryCancel_iff : G.RetryCancel ↔
    ∃ w, ¬G.Reads w ∧ ∃ i₁, G.issueOf w = some i₁ ∧
      (∃ t₁ q₁ k₁ r₁, G.ev i₁ = .own t₁ q₁ k₁ (.issue (.tryCancel r₁)) ∧ G.answer r₁ = some none) ∧
      ∃ i₂, (∃ t₁ q₁ k₁ r₁ t₂ q₂ k₂ r₂, G.ev i₁ = .own t₁ q₁ k₁ (.issue (.tryCancel r₁)) ∧ G.answer r₁ = some none ∧
          G.ev i₂ = .own t₂ q₂ k₂ (.issue (.tryCancel r₂)) ∧ (t₁, q₁) ≠ (t₂, q₂)) ∧
        ∃ rd, G.IsThread rd ∧ G.ctaOf rd = G.ctaOf i₂ ∧ ¬G.BaseOrBefore i₂ rd ∧ ∃ l, G.rf w l rd := by
  constructor
  · rintro ⟨i₁, w, l, rd, i₂, hu, hp, hrf, hth, hc, hpr, t₁, q₁, k₁, r₁, t₂, q₂, k₂, r₂, h₁, ha, h₂, hne⟩
    exact ⟨w, hp, i₁, hu, ⟨t₁, q₁, k₁, r₁, h₁, ha⟩, i₂, ⟨t₁, q₁, k₁, r₁, t₂, q₂, k₂, r₂, h₁, ha, h₂, hne⟩,
      rd, hth, hc, hpr, l, hrf⟩
  · rintro ⟨w, hp, i₁, hu, -, i₂, hpair, rd, hth, hc, hpr, l, hrf⟩
    exact ⟨i₁, w, l, rd, i₂, hu, hp, hrf, hth, hc, hpr, hpair⟩

instance [DecidableRel G.BaseOrBefore] :
    Decidable G.RetryCancel := by
  have : ∀ i₁, Decidable (∃ t₁ q₁ k₁ r₁, G.ev i₁ = .own t₁ q₁ k₁ (.issue (.tryCancel r₁)) ∧ G.answer r₁ = some none) :=
    fun i₁ => by
      cases G.ev i₁ with
      | own t₁ q₁ k₁ x₁ => cases x₁ with
        | issue c₁ => cases c₁ with
          | tryCancel r₁ => simp; infer_instance
          | _ => simp; infer_instance
        | _ => simp; infer_instance
      | _ => simp; infer_instance
  have : ∀ i₁ i₂, Decidable (∃ t₁ q₁ k₁ r₁ t₂ q₂ k₂ r₂,
      G.ev i₁ = .own t₁ q₁ k₁ (.issue (.tryCancel r₁)) ∧ G.answer r₁ = some none ∧
      G.ev i₂ = .own t₂ q₂ k₂ (.issue (.tryCancel r₂)) ∧ (t₁, q₁) ≠ (t₂, q₂)) := fun i₁ i₂ => by
    cases G.ev i₁ with
    | own t₁ q₁ k₁ x₁ => cases x₁ with
      | issue c₁ => cases c₁ with
        | tryCancel r₁ => cases G.ev i₂ with
          | own t₂ q₂ k₂ x₂ => cases x₂ with
            | issue c₂ => cases c₂ with
              | tryCancel r₂ => simp; infer_instance
              | _ => simp; infer_instance
            | _ => simp; infer_instance
          | _ => simp; infer_instance
        | _ => simp; infer_instance
      | _ => simp; infer_instance
    | _ => simp; infer_instance
  exact decidable_of_iff _ (retryCancel_iff G).symm

end Decide3

/-! ### Progress -/

section Progress

variable {E : Type} (G : Exec I E)

/-- `HangAt`'s body at the events done `D` and the clusters held `R`: what it asks of them alone, and of an execution of
`D`'s events. -/
abbrev hangParts (D : E → Prop) (R : I.Clu → Prop) : Prop × (Exec I {e // D e} → Prop) :=
  splitLast (P := G.HangAt D R) rfl

/-- The parts are `HangAt`'s: a set and an execution meeting them make a hang. -/
theorem hang_of (D : E → Prop) (R : I.Clu → Prop) (H : Exec I {e // D e}) (h1 : (hangParts G D R).1)
    (h2 : (hangParts G D R).2 H) : G.HangAt D R :=
  ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, H, h2⟩

variable [FinEnum E] [FinEnum I.Th] [FinEnum I.Loc] [DecidableRel G.ro] [∀ w l r, Decidable (G.rf w l r)] [DecidableRel G.co]
  [DecidableRel G.sc]

instance (D : E → Prop) [DecidablePred D] (b : E) : Decidable (G.WaitsAt D b) := by
  unfold Exec.WaitsAt; infer_instance

instance (D : E → Prop) [DecidablePred D] (R : I.Clu → Prop) [DecidablePred R] : Decidable (G.Holds D R) := by
  unfold Exec.Holds; infer_instance
/-- `KeptBack`, its thread read off the event. -/
theorem keptBack_iff (D : E → Prop) (R : I.Clu → Prop) (e : E) : G.KeptBack D R e ↔ ∃ t' ∈ G.thOf e,
    ¬R (G.clu (G.cta t')) ∧ ((∃ t, G.Prereq t t' ∧ ¬G.Ended D t) ∨ ∃ t, R (G.clu (G.cta t)) ∧ ¬G.Ended D t ∧
      G.launchOf t ≠ G.launchOf t' ∧ I.host.device (G.launchOf t) = I.host.device (G.launchOf t')) := Iff.rfl
instance (D : E → Prop) [DecidablePred D] (R : I.Clu → Prop) [DecidablePred R] (e : E) : Decidable (G.KeptBack D R e) :=
  decidable_of_iff _ (keptBack_iff G D R e).symm

instance decHangD (D : E → Prop) [DecidablePred D] (R : I.Clu → Prop) [DecidablePred R] :
    Decidable (hangParts G D R).1 := by
  simp only [hangParts, splitLast]; infer_instance

end Progress

/-! ### The parts of a wait that does not return

`HangAt` asks for values returned on coherence-last writes that fail the condition. A grant
needs a last value for every allocator and a failed common room test. Values are fixed except on leftover contents,
where each may give any slice (`Returns`: a number below the footprint's total width). These are too many to enumerate,
so the audit tries candidates, the values the checker computes (`waits_of`: a candidate found is such a value). "None
among them" is the checker's argument, not a proof. -/

/-- Extract the footprint and value tests and the test of the whole grant from `Exec.Blocked`. -/
abbrev splitWait {E K : Type} {W : Prop} {F : Val → Prop} {A : K → List (E × Val) → Prop}
    {P : Prop} (key : Option K) (_ : P = (key.elim (W ∧ Exists F) fun g => Exists (A g))) :
    Prop × (Val → Prop) × (K → List (E × Val) → Prop) := (W, F, A)

section Waits

variable {E : Type} (G : Exec I E)

/-- The parts of the blocked test, by unification. -/
abbrev waitParts (D : E → Prop) (H : Exec I {e // D e}) (b : E) :=
  splitWait (E := E) (P := G.Blocked D H b) (G.grant? b) rfl

/-- One candidate per allocator, including values of the wrong sort. The model checks group
membership, the existence of a last write and the value it returns. -/
def states (es : List E) (vc : E → List Val) (g : (I.Th × I.Rec) × Nat) :=
  (es.filter fun e => (G.grant? e).map Prod.fst == some g.1).filterMap fun e =>
    (vc e).head?.map (e, ·)

/-- An ordinary wait tries the candidate values. A grant tries the list of its members with their states. -/
abbrev blockedAmong (D : E → Prop) (H : Exec I {e // D e}) (vc : E → List Val) (es : List E) (b : E) : Prop :=
  let p := waitParts G D H b
  (G.grant? b).elim (p.1 ∧ ∃ v ∈ vc b, p.2.1 v) fun g => p.2.2 g (states G es vc g)

/-- `HangAt`'s last conjunct with each value found among candidates `vc`. -/
abbrev WaitsAmong (D : E → Prop) (R : I.Clu → Prop) (H : Exec I {e // D e}) (vc : E → List Val) : Prop :=
  G.RestrictsTo D H ∧ H.Admitted ∧ ∃ es, ∀ b, G.WaitsAt D b → R (G.cluOf b) → blockedAmong G D H vc es b

theorem waits_of (D : E → Prop) (R : I.Clu → Prop) (H : Exec I {e // D e}) (vc : E → List Val)
    (h : WaitsAmong G D R H vc) : (hangParts G D R).2 H := by
  obtain ⟨hr, ha, es, hw⟩ := h
  refine ⟨hr, ha, fun b hb hR => ?_⟩
  have test := hw b hb hR
  unfold blockedAmong at test
  unfold Exec.Blocked
  cases hk : G.grant? b with
  | none =>
    rw [hk] at test
    obtain ⟨w, v, _, hv⟩ := test
    exact ⟨w, v, hv⟩
  | some g =>
    rw [hk] at test
    exact ⟨states G es vc g, test⟩

/-- `RestrictsTo` of an execution with `G`'s runs and layout: its events are `G`'s. -/
theorem performs_iff (D : E → Prop) (H : Exec I {e // D e}) (hro : H.ro = G.ro) (hcta : H.cta = G.cta)
    (hclu : H.clu = G.clu) (hsp : H.space = G.space) (hhome : H.home = G.home) (hans : H.answer = G.answer) :
    G.RestrictsTo D H ↔ ∀ x, (H.ev x).mapE Subtype.val = G.ev x.1 :=
  ⟨fun h => h.1, fun h => ⟨h, hro, hcta, hclu, hsp, hhome, hans⟩⟩

/-- `Faulty`'s disjuncts, which the audit decides one by one (a fault added fails this). -/
theorem faulty_iff : G.Faulty ↔
    G.Race ∨ G.OutsideLifetime ∨ (∃ i, G.ReadsLeftover i) ∨ G.UnwaitedPhase ∨ G.Invalid ∨ G.NcWritten ∨ G.Leak ∨ G.RetryCancel := by
  unfold Exec.Faulty Exec.Wrong; tauto

end Waits

/-! ## Judging one execution -/

/-- The model's verdicts on an execution, each named (`none`: not decided): `Admitted`'s fields (`WF`'s among them,
`admitted_iff`, `wf_iff`) and `Faulty`'s disjuncts (`faulty_iff`). -/
structure Verdicts where
  adm : List (String × Option Bool)
  faults : List (String × Option Bool)

def Verdicts.all (v : Verdicts) : List (String × Option Bool) := v.adm ++ v.faults

/-- **The relations the judgments read, each tabled once** (`tab`, `tabTransGen`), bottom-up, handed to `k`: the one
set of tables the audit's `judge` and the check (`Tools/Cert.lean`) read. -/
def withTables {α : Type} {E : Type} [FinEnum E] [FinEnum I.Th] [FinEnum I.Loc] (G : Exec I E) [DecidableRel G.ro]
    [∀ w l r, Decidable (G.rf w l r)] [DecidableRel G.co] [DecidableRel G.sc]
    (k : [DecidableRel G.Obs] → [DecidableRel G.AtomicWith] → [DecidableRel G.Sync] → [DecidableRel G.BaseCause] →
      [Decidable G.BaseAcyclic] → [DecidableRel G.ProxyPreserved] → [DecidableRel G.Cause] →
      [DecidableRel G.Enables] → [DecidableRel G.Before] → [DecidableRel G.BaseOrBefore] → α) : α :=
  let _ := (tabTransGen G.Hop).dec
  let _ := (tabTransGen (RfAt G)).dec
  let _ := (tab G.Obs).dec
  let _ := (tab G.AtomicWith).dec
  let _ := (tab (RelObs G)).dec
  let _ := (tab G.Sync).dec
  let _ := (tab (TcRelObs G)).dec
  let _ := (tab G.TcSync).dec
  let paths := tabPaths G
  let _ := paths.dec
  let _ := (tab G.CompletedBy).dec
  let _ := (tab G.Joins).dec
  let _ := (tab G.AloneBefore).dec
  let _ := (tab G.BaseCause).dec
  let _ : Decidable G.BaseAcyclic := inferInstance
  let _ := (tab G.Surfaces).dec
  let _ := (tab (Up G)).dec
  let _ := (tab (Fences G)).dec
  let _ := (tab G.ProxyPreserved).dec
  let _ := (tab G.MbarInitSignal).dec
  let _ := (tab G.Cause).dec
  let _ := (tab G.Enables).dec
  let _ : DecidableRel G.Before := (tabTransGen fun a b => G.Enables a b ∨ G.Dep a b).dec
  let _ := (tab G.BaseOrBefore).dec
  k

/-- The model's verdicts on execution `G`, its relations tabled once (`withTables`); `ScPerLoc` only where the
cliques are at most `cap` (`cliqueBound`), else `none`. -/
def judge {E : Type} [FinEnum E] [FinEnum I.Th] [FinEnum I.Loc]
    (G : Exec I E) [DecidableRel G.ro] [∀ w l r, Decidable (G.rf w l r)] [DecidableRel G.co]
    [DecidableRel G.sc] (cap : Nat) : Verdicts :=
  withTables G
  { adm := [("WF.rf_wf", some (decide (concl (@Exec.WF.rf_wf I E G)))),
   ("WF.rf_total", some (decide (concl (@Exec.WF.rf_total I E G)))),
   ("WF.rf_unique", some (decide (concl (@Exec.WF.rf_unique I E G)))),
   ("WF.rv_wf", some (decide (concl (@Exec.WF.rv_wf I E G)))),
   ("WF.co_wf", some (decide (concl (@Exec.WF.co_wf I E G)))),
   ("WF.co_irrefl", some (decide (concl (@Exec.WF.co_irrefl I E G)))),
   ("WF.co_trans", some (decide (concl (@Exec.WF.co_trans I E G)))),
   ("WF.co_total", some (decide (concl (@Exec.WF.co_total I E G)))),
   ("WF.co_init", some (decide (concl (@Exec.WF.co_init I E G)))),
   ("WF.sc_wf", some (decide (concl (@Exec.WF.sc_wf I E G)))),
   ("WF.sc_total", some (decide (concl (@Exec.WF.sc_total I E G)))),
   ("NoThinAir", some (decide G.NoThinAir)),
   ("WaitsSatisfied", some (decide G.WaitsSatisfied)),
   ("GridsEnded", some (decide G.GridsEnded)),
   ("CohCause", some (decide G.CohCause)),
   ("BaseAcyclic", some (decide G.BaseAcyclic)),
   ("RmwAfterSource", some (decide G.RmwAfterSource)),
   ("ScPerLoc", if decide (cliqueBound (atomicBoth G) (eligible G) ≤ cap) then some (decide G.ScPerLoc) else none)],
    faults := [("Race", some (decide G.Race)),
   ("OutsideLifetime", some (decide G.OutsideLifetime)),
   ("ReadsLeftover", some (decide (∃ i, G.ReadsLeftover i))),
   ("UnwaitedPhase", some (decide G.UnwaitedPhase)),
   ("Invalid", some (decide G.Invalid)),
   ("NcWritten", some (decide G.NcWritten)),
   ("Leak", some (decide G.Leak)),
   ("RetryCancel", some (decide G.RetryCancel))] }

/-- `Admitted` from `judge`'s verdicts, by `admitted_iff` and `wf_iff`: every field (`none` where one is undecided
and none is false). -/
def admittedOf (v : Verdicts) : Option Bool :=
  if v.adm.any (·.2 == some false) then some false else if v.adm.all (·.2 == some true) then some true else none

/-- The verdicts of `judge` that are false, by name. -/
def failing (v : Verdicts) : List String := (v.all.filter (·.2 == some false)).map (·.1)

/-! ## The execution a candidate is -/

/-- The identities of an audited program of `k + 1` threads and `m` locations, its launches `host`'s: its threads
finite, its locations finite (one more, which no event accesses, keeps the type inhabited), the others numbered as the
checker numbers them. -/
abbrev AIds (k m : Nat) (host : HostProgram Nat (Fin (m + 1))) : Ids :=
  { Th := Fin (k + 1), Rec := Nat, Cta := Nat, Clu := Nat, Loc := Fin (m + 1), host }

def locOf (m l : Nat) : Fin (m + 1) := ⟨min l m, Nat.lt_succ_of_le (Nat.min_le_right l m)⟩

/-- The addresses the checker's program names bytes at, each once (`Layout.vias`); none where each byte has one. -/
def addresses (P : Check.Prog) : List Nat := (P.vias.toList.filterMap id).eraseDups

/-- The last location of the audited program: location `l`, and past the last of those, `l` at each further address. -/
def lastLoc (P : Check.Prog) : Nat := (P.locs + 1) * max 1 (addresses P).length - 1

/-- The audited program's launches: the checker's, a location at an address being its byte there. -/
def hostOf (P : Check.Prog) : HostProgram Nat (Fin (lastLoc P + 1)) :=
  { launch := P.host.launch, device := P.host.device, prereqs := P.host.prereqs,
    mapped := if (addresses P).isEmpty then none else
      some fun i => (locOf _ (i.val % (P.locs + 1)), i.val / (P.locs + 1)) }

/-- A checker's event on the audited identities, its bytes named at address number `a` (`hostOf`). -/
def evOf {n : Nat} (k : Nat) (P : Check.Prog) (f : Nat → Fin n) (a : Nat) :
    Event NatIds Nat → Event (AIds k (lastLoc P) (hostOf P)) (Fin n)
  | .init l v => .init (locOf _ l) v
  | .own t r i x => .own (locOf k t) r i (x.mapL fun l => locOf _ (a * (P.locs + 1) + min l P.locs))
  | .unit i b => .unit (f i) ⟨b.fp.map fun l => locOf _ (a * (P.locs + 1) + min l P.locs), b.op.mapR f⟩

/-- A realization's reads-from: read `r` returns byte `l` from `w` (`Check.Real.srcs`). -/
def rfB (P : Check.Prog) (R : Check.Real) (w l r : Nat) : Bool := (Check.Real.srcs P R r).contains (l, w)

/-- A realization's coherence: `a` before `b` in the sequence of some byte `a` writes (one relation, so sequences
that disagree make it fail `WF`). -/
def coB (P : Check.Prog) (R : Check.Real) (a b : Nat) : Bool :=
  (P.fp a).any fun l => let c := R.co.getD l []; c.contains a && c.contains b && decide (c.idxOf a < c.idxOf b)

def scB (R : Check.Real) (a b : Nat) : Bool := R.sc.contains a && R.sc.contains b && decide (R.sc.idxOf a < R.sc.idxOf b)

/-- `rfB`, `coB` and `scB` of a realization of `P`, tabled once (data: a function-valued definition would recompute
them at each query). -/
structure Rels where
  srcs : Array (List (Nat × Nat))
  co : Array (Array Bool)
  sc : Array (Array Bool)

def relsOf (P : Check.Prog) (R : Check.Real) : Rels :=
  { srcs := (P.rng.map (Check.Real.srcs P R)).toArray,
    co := (P.rng.map fun a => (P.rng.map (coB P R a)).toArray).toArray,
    sc := (P.rng.map fun a => (P.rng.map (scB R a)).toArray).toArray }

def Rels.rf (T : Rels) (w l r : Nat) : Bool := (T.srcs.getD r []).contains (l, w)
def Rels.coR (T : Rels) (a b : Nat) : Bool := (T.co.getD a #[]).getD b false
def Rels.scR (T : Rels) (a b : Nat) : Bool := (T.sc.getD a #[]).getD b false

/-- Program `P`'s events, with values `val`, as an execution of the model on `Fin n`, with reads-from, coherence and
Fence-SC order `rf`, `co`, `sc`. -/
def execOf (P : Check.Prog) (hn : 0 < P.n) (val : Nat → Val) (rf : Nat → Nat → Nat → Bool) (co sc : Nat → Nat → Bool) :
      Exec (AIds (P.ctas.size - 1) (lastLoc P) (hostOf P)) (Fin P.n) :=
  let evs := Array.ofFn fun i : Fin P.n => evOf (P.ctas.size - 1) P (fun j => ⟨j % P.n, Nat.mod_lt _ hn⟩)
    ((P.via i.val).elim 0 (addresses P).idxOf) ((P.ev i.val).withVal (val i.val))
  { ev := fun i => evs[i.val]'(by simp [evs])
    ro := fun a b => a < b
    rf := fun w l r => rf w.val l.val r.val = true
    co := fun a b => co a.val b.val = true
    sc := fun a b => sc a.val b.val = true
    cta := fun t => P.ctas.getD t.val 0
    clu := P.clu
    space := fun l => P.space (l.val % (P.locs + 1))
    home := fun l => P.owner (l.val % (P.locs + 1))
    answer := P.answer }

section ExecOf
variable (P : Check.Prog) (hn : 0 < P.n) (val : Nat → Val) (rf : Nat → Nat → Nat → Bool) (co sc : Nat → Nat → Bool)
instance : DecidableRel (execOf P hn val rf co sc).ro := fun a b => inferInstanceAs (Decidable (a < b))
instance : ∀ w l r, Decidable ((execOf P hn val rf co sc).rf w l r) := fun _ _ _ => inferInstanceAs (Decidable (_ = true))
instance : DecidableRel (execOf P hn val rf co sc).co := fun _ _ => inferInstanceAs (Decidable (_ = true))
instance : DecidableRel (execOf P hn val rf co sc).sc := fun _ _ => inferInstanceAs (Decidable (_ = true))
end ExecOf

/-- The execution of the events `D` of `G` (`Exec.RestrictsTo`): `G`'s events, references kept within `D` where they
lie there, runs and layout, with reads-from, coherence and Fence-SC order `rf`, `co`, `sc` on numbers `num` gives
them. -/
def subExec {k m n : Nat} {h : HostProgram Nat (Fin (m + 1))} (G : Exec (AIds k m h) (Fin n)) (D : Fin n → Prop) [DecidablePred D] (num : Fin n → Nat)
    (rf : Nat → Nat → Nat → Bool) (co sc : Nat → Nat → Bool) : Exec (AIds k m h) {e // D e} where
  ev x := (G.ev x.1).mapE fun e => if h : D e then ⟨e, h⟩ else x
  ro := G.ro
  rf w l r := rf (num w.1) l.val (num r.1) = true
  co a b := co (num a.1) (num b.1) = true
  sc a b := sc (num a.1) (num b.1) = true
  cta := G.cta
  clu := G.clu
  space := G.space
  home := G.home
  answer := G.answer

section SubExec
variable {k m n : Nat} {h : HostProgram Nat (Fin (m + 1))} (G : Exec (AIds k m h) (Fin n)) [DecidableRel G.ro] (D : Fin n → Prop) [DecidablePred D]
  (num : Fin n → Nat) (rf : Nat → Nat → Nat → Bool) (co sc : Nat → Nat → Bool)
instance : DecidableRel (subExec G D num rf co sc).ro := fun a b => inferInstanceAs (Decidable (G.ro a b))
instance : ∀ w l r, Decidable ((subExec G D num rf co sc).rf w l r) := fun _ _ _ => inferInstanceAs (Decidable (_ = true))
instance : DecidableRel (subExec G D num rf co sc).co := fun _ _ => inferInstanceAs (Decidable (_ = true))
instance : DecidableRel (subExec G D num rf co sc).sc := fun _ _ => inferInstanceAs (Decidable (_ = true))

instance : Decidable (G.RestrictsTo D (subExec G D num rf co sc)) :=
  decidable_of_iff _ (performs_iff G D _ rfl rfl rfl rfl rfl rfl).symm

end SubExec

/-! ## Auditing a program

Each judged program's first `--audit-cands` candidates, in the checker's order (`candsUpTo`), are audited until
`--audit-ms`. The model's verdicts are compared with the checker's:
* `NoThinAir` with `Check.Real.ntaB`, and `Admitted` with the judge's step (`admitStep`) and with membership in the
  search's `admittedRuns`.
* Where `NoThinAir` holds, each axiom with its `Wit.ax*` (`WaitsSatisfied` with `needOk`,
  `WF.rf_wf ∧ WF.rf_total ∧ CohCause` with `axCohCause`).
* Where both admit, each fault (`faulty_iff`) with the checker's, and each of the outcome's conditions
  (`Search.outcome`) with `Prog.holds`: a read's value with the value the read returns (`Exec.rv`), a final condition
  with `finalHolds`.
* On each stall candidate (a set `D` of `Prog.stalls` and an admitted realization of `Prog.sub D`), `HangAt`'s body
  (its conditions on `D`, `RestrictsTo` and the done events' `Admitted` within it) with `stuckIn`. An agreement where
  the model's "no hang" rests on the values tried alone is counted apart.
* On each stall set's program of the events done, its candidates as a program's (no outcome), so that an execution of
  the done events the model admits and the checker does not is seen.

A comparison fails only where the model says yes and the checker no, or the model is undecided (`compare`): the
direction a `forbidden` or `clean` verdict rests on. The other direction, a checker's yes the model denies, is the
check's (`Tools/Cert.lean`): each run the checker claims is re-run and judged by the model's own definitions, on the
tables the audit builds (`withTables`). A disagreement is printed with the definition, the model's verdict, the
checker's and the candidate. -/

section Driver

variable {E : Type} [FinEnum E] [FinEnum I.Th] [FinEnum I.Loc] (G : Exec I E) [DecidableRel G.ro]
  [∀ w l r, Decidable (G.rf w l r)] [DecidableRel G.co] [DecidableRel G.sc]

/-- `HangAt`'s last conjunct, each value among candidates (`WaitsAmong`) but its `RestrictsTo` and `Admitted`, which the
audit decides apart. -/
instance decWaits (D : E → Prop) [DecidablePred D] (H : Exec I {e // D e}) [DecidableRel H.ro]
    [∀ w l r, Decidable (H.rf w l r)] [DecidableRel H.co] [DecidableRel H.sc]
    (vc : E → List Val) (es : List E) (R : I.Clu → Prop) [DecidablePred R] :
    Decidable (∀ b, G.WaitsAt D b → R (G.cluOf b) → blockedAmong G D H vc es b) := by
  simp only [blockedAmong]
  refine @decForallFE E _ _ ?_
  intro b
  cases hg : G.grant? b <;> simp only [hg, Option.elim] <;> infer_instance

/-- A final condition read by the model: the coherence-last writes of bytes `ls` return `v` (`Returns`, as `HangAt`
reads a waiting event's bytes). -/
def finalHolds (ls : List I.Loc) (v : Val) : Bool :=
  decide (G.Returns (fun w l => l ∈ ls ∧ G.Writes w ∧ G.In w l ∧ ∀ w', G.Writes w' → G.In w' l → ¬G.co w w') ls v)

end Driver

/-- One comparison that failed: which definition, what the model says (`none`: not decided), what the checker says. -/
structure Dis where
  what : String
  model : Option Bool
  checker : Bool

def Dis.show (d : Dis) : String :=
  s!"{d.what}: model {match d.model with | some b => toString b | none => "undecided"}, checker {d.checker}"

/-- The comparisons of `named` model verdicts with the checker's that fail where the model says yes and the checker no,
or the model is undecided: the direction the check of each run found does not see (`Tools/Cert.lean`: a run the checker
claims is re-run and judged by the model, so a checker's yes the model denies is refused there). -/
def compare (named : List (String × Option Bool × Bool)) : List Dis :=
  named.filterMap fun (n, m, c) => if m == some c || m == some false then none else some { what := n, model := m, checker := c }

def andO (xs : List (Option Bool)) : Option Bool :=
  if xs.any (· == some false) then some false else if xs.all (· == some true) then some true else none

/-- A candidate in short: each read's sources, each location's coherence order, the Fence-SC order. -/
def showReal (R : Check.Real) : String :=
  s!"rf {R.rf.toList.zipIdx.filterMap fun (l, i) => if l.isEmpty then none else some (i, l)} co {R.co.toList} sc {R.sc}"

/-- Candidate `R` of program `P` audited: `none` where a value read is leftover contents, in whole or at the slices an
operand's read fills (`assembleOf`; the checker's value stands for every number there, `onLeftover`, `Wit.leftover`),
else the comparisons that fail. The checker's side: each axiom's Boolean, its judge's step (`admitStep`) and the
search's admitted realizations `runs` (`admittedRuns`, its cut); where both admit, each fault and each of the outcome's
conditions `outs` (`Prog.holds`; the model's: the value the read returns, `Exec.rv`, and `finalHolds`). -/
def auditCand (P : Check.Prog) (hn : 0 < P.n) (S : Check.Prog.Tabs) (runs : List Check.Real)
    (outs : List Out) (cap : Nat) (R : Check.Real) : Option (List Dis) :=
  let vs := Check.Real.vals P R
  let W : Wit := { R, vs, G := Check.Real.withVals P vs }
  if vs.any (· == .leftover) || P.rng.any (Wit.leftover P W) then none else
  let F := Wit.facts P W S (Real.times P R S)
  let T := relsOf P R
  let G := execOf P hn (fun i => vs.getD i (.num 0)) T.rf T.coR T.scR
  let js := judge G cap
  let m := fun (n : String) => (js.all.lookup n).join
  let nta := m "NoThinAir"
  let adm := admittedOf js
  let chkAdm := !(P.admitStep S [] R).isEmpty
  let inRuns := runs.any fun R' => R'.rf == R.rf && R'.co == R.co && R'.sc == R.sc
  let fl := s!" (the model's false: {failing js})"
  let base := [("NoThinAir", nta, Check.Real.ntaB P R S), ("Admitted" ++ fl, adm, chkAdm),
    ("Admitted (search)" ++ fl, adm, inRuns)]
  let axioms := if nta != some true then [] else
    [("WaitsSatisfied ∧ GridsEnded", andO [m "WaitsSatisfied", m "GridsEnded"], Wit.needOk P W),
     ("WF.rf_wf ∧ WF.rf_total ∧ CohCause", andO [m "WF.rf_wf", m "WF.rf_total", m "CohCause"],
       Wit.axCohCause P W F),
     ("BaseAcyclic", m "BaseAcyclic", Wit.axOrder F),
     ("RmwAfterSource ∧ ScPerLoc", andO [m "RmwAfterSource", m "ScPerLoc"],
       Wit.axAtomicity P W && Wit.axSingleCopy P W && Wit.axScPerLoc P W S)]
  let faults := if !(adm == some true && chkAdm) then [] else
    [("Race", m "Race", Wit.race P W F), ("OutsideLifetime", m "OutsideLifetime", Wit.lifetime P F),
     ("ReadsLeftover", m "ReadsLeftover", P.rng.any (Wit.leftover P W)), ("UnwaitedPhase", m "UnwaitedPhase", Wit.window P W F),
     ("Invalid", m "Invalid", Wit.invalid P W), ("NcWritten", m "NcWritten", Wit.ncWritten P),
     ("Leak", m "Leak", Wit.leak P W), ("RetryCancel", m "RetryCancel", Wit.retryCancel P W F)] ++
    outs.map fun o => match o with
      | .rd i v => (s!"read {i} = {v}", (if h : i < P.n then some (decide (G.rv ⟨i, h⟩ = .num v)) else none),
          P.holds W F o)
      | .fin ls v => (s!"final {ls} = {v}", some (finalHolds G (ls.map (locOf (lastLoc P))) (.num v)), P.holds W F o)
  some (compare (base ++ axioms ++ faults))

/-- The first `k` elements of `List.sections ls`, in its order (`sectionsUpTo_eq`), without building the rest: each
level keeps at most `k` tuples. The audit compares at most `k` candidates a program, so a product of many reads'
sources need not be built whole (`candsUpTo`). -/
def sectionsUpTo {α : Type} (k : Nat) : List (List α) → List (List α)
  | [] => [[]].take k
  | l :: ls => ((sectionsUpTo k ls).flatMap fun s => l.map (· :: s)).take k

theorem take_flatMap_take {α β : Type} (g : α → List β) (hg : ∀ a, 1 ≤ (g a).length) :
    ∀ (k : Nat) (S : List α), ((S.take k).flatMap g).take k = (S.flatMap g).take k
  | 0, _ => by simp
  | _, [] => by simp
  | k + 1, s :: S => by
    have hm : k + 1 - (g s).length ≤ k := by have := hg s; omega
    rw [List.take_succ_cons, List.flatMap_cons, List.flatMap_cons, List.take_append, List.take_append]
    congr 1
    rw [← take_flatMap_take g hg _ S, ← take_flatMap_take g hg _ (S.take k), List.take_take, Nat.min_eq_left hm]

theorem sectionsUpTo_eq {α : Type} (k : Nat) : ∀ ls : List (List α), sectionsUpTo k ls = (List.sections ls).take k
  | [] => by simp [sectionsUpTo]
  | l :: ls => by
    rw [sectionsUpTo, sectionsUpTo_eq k ls, List.sections]
    cases l with
    | nil => simp [List.flatMap]
    | cons a l => exact take_flatMap_take _ (fun _ => by simp) k _

/-- The checker's candidates `cands`, in its order, the first `k`: each coherence order built as reached
(`Prog.coFold`), each read's sources by `sectionsUpTo`. With whether more remain. -/
def candsUpTo (P : Check.Prog) (k : Nat) : List Check.Real × Bool :=
  let sc := P.scOpts
  let r := P.coFold (fun _ _ => false) (fun (acc : List Check.Real) => acc.length > k) (fun acc co =>
    acc ++ ((sectionsUpTo (k + 1 - acc.length) (P.rfOpts co)).flatMap fun rf =>
      sc.map fun sc => { rf := rf.toArray, co := co.toArray, sc := sc })) []
  (r.take k, r.length > k)

/-- A stall candidate audited: set `D` of `P`'s events done, `Q` the program of those events (`Prog.sub`), `W` an
admitted realization of `Q` (`none` where a value read is leftover contents, as `auditCand`). It gives the comparisons
that fail, and whether the model's "no hang" rests on the values tried alone (`waits_of` decides one direction). The
model's side is `HangAt`'s body at `D` and the execution of `D`'s events that `W` is (`hangParts`, `subExec`), with
`D`'s conditions on sets and that execution performing and admitted. An ordinary wait tries the value the
checker assembles from the bytes it reads and every value a done write holds (`waits_of`: any value of a write the
source predicate admits, wherever it is, so a predicate that strays past the bytes read is seen). A grant proposes the
first value for each member, using zero for leftover contents, and checks them together. The checker's side is `stuckIn`. -/
def auditStall (P : Check.Prog) (hn : 0 < P.n) (cap : Nat) (D : List Bool) (waits : List (Nat × Nat))
    (Q : Check.Prog) (W : Wit) : Option (List Dis × Bool) :=
  if W.vs.any (· == .leftover) then none else
  let keep := P.rng.filter fun i => D.getD i true
  let val := fun i => if keep.contains i then W.vs.getD (keep.idxOf i) (.num 0) else .num 0
  let G := execOf P hn val (fun _ _ _ => false) (fun _ _ => false) (fun _ _ => false)
  let D' : Fin P.n → Prop := fun e => D.getD e.val true = true
  let T := relsOf Q W.R
  let H := subExec G D' (fun e => keep.idxOf e.val) T.rf T.coR T.scR
  let out := (waits.filter (·.2 == P.n)).map (P.cluTh ·.1)
  let R : Nat → Prop := (· ∉ out)
  let _ : DecidablePred R := fun c => inferInstanceAs (Decidable (c ∉ out))
  let hd := decide (hangParts G D' R).1
  let perf := decide (G.RestrictsTo D' H)
  let jsH := judge H cap
  let admH := admittedOf jsH
  let vals := (List.range Q.n).map (Wit.wval W)
  let vc : Fin P.n → List Val := fun b =>
    let src := (P.fp b.val).filterMap fun l => ((W.R.co.getD l []).getLast?).map (l, ·)
    let v := Check.Real.assembleOf Q src (Wit.wval W)
    (if v == .leftover then .num 0 else v) :: vals
  let wt := decide (∀ b, G.WaitsAt D' b → R (G.cluOf b) → blockedAmong G D' H vc (FinEnum.toList _) b)
  some (compare [(s!"HangAt's body (stuckIn; the events done's Admitted false: {failing jsH})",
      andO [some hd, some perf, admH, some wt], P.stuckIn Q W waits)],
    hd && perf && admH == some true && !wt)

/-- What the audit of a file found. -/
structure Tally where
  programs : Nat := 0
  /-- Candidates audited, those agreeing on every comparison, those with an undecided comparison, those skipped as
  reading leftover contents, and those enumerated but not reached by the deadline. -/
  cands : Nat := 0
  agreed : Nat := 0
  undecided : Nat := 0
  leftover : Nat := 0
  unfinished : Nat := 0
  /-- Programs with more than `k` candidates. -/
  capped : Nat := 0
  /-- Programs whose runs give no outcome conditions (`Search.outcome` is `none`): none compared. -/
  noOuts : Nat := 0
  /-- Stall candidates audited, agreeing (those where the model's "no hang" rests on the values tried counted apart),
  with an undecided comparison, skipped as reading leftover contents; programs whose stall search the checker leaves
  open (`stalls` is `none`), whose stall candidates exceed `k`, or whose stall audit the deadline cut. -/
  stalls : Nat := 0
  stallAgreed : Nat := 0
  stallAgreedOnValues : Nat := 0
  stallUndecided : Nat := 0
  stallLeftover : Nat := 0
  stallOpen : Nat := 0
  stallCapped : Nat := 0
  stallUnfinished : Nat := 0
  /-- Each stall set's program of the events done (`Prog.sub`), its candidates audited as a program's (`auditCand`,
  no outcome), so an execution of the done events the model admits and the checker does not is seen: audited,
  agreeing, undecided, leftover, cut by the deadline; sets whose candidates exceed `k`. -/
  subCands : Nat := 0
  subAgreed : Nat := 0
  subUndecided : Nat := 0
  subLeftover : Nat := 0
  subUnfinished : Nat := 0
  subCapped : Nat := 0
  lines : List String := []

/-- The candidates `cs` of program `P` audited until `deadline`: the counts (audited, agreeing, undecided, leftover,
unfinished) and the disagreements, each line prefixed by `pre` and the candidate's index. -/
def auditCands (P : Check.Prog) (hn : 0 < P.n) (S : Check.Prog.Tabs) (runs : List Check.Real) (outs : List Out)
    (cap deadline : Nat) (cs : List Check.Real) (pre : String) : IO ((Nat × Nat × Nat × Nat × Nat) × List String) := do
  let mut c := (0, 0, 0, 0, 0)
  let mut lines : List String := []
  for (R, ci) in cs.zipIdx do
    if (← IO.monoMsNow) ≥ deadline then
      c := (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2 + (cs.length - ci))
      break
    match auditCand P hn S runs outs cap R with
    | none => c := (c.1, c.2.1, c.2.2.1, c.2.2.2.1 + 1, c.2.2.2.2)
    | some ds =>
      let und := ds.filter (·.model.isNone)
      let bad := ds.filter (·.model.isSome)
      c := (c.1 + 1, c.2.1 + (if ds.isEmpty then 1 else 0), c.2.2.1 + (if und.isEmpty then 0 else 1), c.2.2.2)
      lines := lines ++ bad.map fun d => s!"{pre} candidate {ci} [{showReal R}] {d.show}"
  return (c, lines)

/-- Every judged program audited (`auditCand` on its first `k` candidates with its outcome's conditions, `auditStall`
on its first `k` stall candidates, then each stall set's program of the events done on its first `k` candidates)
until `deadline` (`IO.monoMsNow`); undecided comparisons (`none` on the model's side) counted apart from
disagreements, and what the deadline cut counted. -/
def auditProgs (progs : List (Check.Prog × Option (List Out))) (k cap deadline : Nat) : IO Tally := do
  let mut t : Tally := {}
  for ((P, outs), pi) in progs.zipIdx do
    t := { t with programs := t.programs + 1, noOuts := t.noOuts + (if outs.isNone then 1 else 0) }
    if hn : 0 < P.n then
      let S := P.tabs
      let runs := P.admittedRuns.map (·.1.R)
      let (cs, more) := candsUpTo P k
      if more then t := { t with capped := t.capped + 1 }
      let ((a, g, u, l, f), ls) ← auditCands P hn S runs (outs.getD []) cap deadline cs s!"program {pi}"
      t := { t with cands := t.cands + a, agreed := t.agreed + g, undecided := t.undecided + u,
                    leftover := t.leftover + l, unfinished := t.unfinished + f, lines := t.lines ++ ls }
      if (← IO.monoMsNow) ≥ deadline then
        t := { t with stallUnfinished := t.stallUnfinished + 1 }
        continue
      match P.stalls with
      | none => t := { t with stallOpen := t.stallOpen + 1 }
      | some ss =>
        let mut n := 0
        let mut cut := false
        for ((D, waits), si) in ss.zipIdx do
          let Q := P.sub D
          for ((W, _), wi) in Q.admittedRuns.zipIdx do
            if n ≥ k then break
            if (← IO.monoMsNow) ≥ deadline then cut := true; break
            n := n + 1
            let some (ds, onValues) := auditStall P hn cap D waits Q W
              | t := { t with stallLeftover := t.stallLeftover + 1 }
            let und := ds.filter (·.model.isNone)
            let bad := ds.filter (·.model.isSome)
            t := { t with stalls := t.stalls + 1, stallAgreed := t.stallAgreed + (if ds.isEmpty then 1 else 0),
                          stallAgreedOnValues := t.stallAgreedOnValues + (if ds.isEmpty && onValues then 1 else 0),
                          stallUndecided := t.stallUndecided + (if und.isEmpty then 0 else 1),
                          lines := t.lines ++ bad.map fun d =>
                            s!"program {pi} stall {si} (done {D.zipIdx.filterMap fun (b, i) => if b then none else some i} waits {waits}) realization {wi} [{showReal W.R}] {d.show}" }
          if cut then break
        if cut then t := { t with stallUnfinished := t.stallUnfinished + 1 }
        else if n ≥ k then t := { t with stallCapped := t.stallCapped + 1 }
        for ((D, _), si) in ss.zipIdx do
          if (← IO.monoMsNow) ≥ deadline then break
          let Q := P.sub D
          if hq : 0 < Q.n then
            let (qs, qmore) := candsUpTo Q k
            if qmore then t := { t with subCapped := t.subCapped + 1 }
            let ((a, g, u, l, f), ls) ← auditCands Q hq Q.tabs (Q.admittedRuns.map (·.1.R)) [] cap deadline qs
              s!"program {pi} stall {si}'s events done:"
            t := { t with subCands := t.subCands + a, subAgreed := t.subAgreed + g, subUndecided := t.subUndecided + u,
                          subLeftover := t.subLeftover + l, subUnfinished := t.subUnfinished + f,
                          lines := t.lines ++ ls }
  return t

/-! ## The checker's forms proved equal

Where the checker's Boolean reads the model's accessors on its own execution `P.G`, it is proved equal to the model's
relation on `P.G`, for a program whose execution's events are its layout's and whose record order is the order of
numbers (`Layout.prog`'s, `prog_ev`, `prog_ro`). The rest, closest first: reads-from (`Check.Real.rfB`, the bridge
from a realization to an execution, `execOf`), then observation's hops, the release and acquire sides, the
synchronization pairs (`swPairs`, `tcPairs`) and the closures over them (`causeTabs`), then each axiom and fault (`Wit.ax*`), and last `stuckIn` against `HangAt`'s body, which needs the
leftover family stated on the model's side first. -/

section Iff
variable (P : Check.Prog)

theorem prog_ev (D : Layout) : D.prog.G.ev = D.prog.ev := rfl
theorem prog_ro (D : Layout) (r r' : Nat) : D.prog.G.ro r r' ↔ r < r' := Iff.rfl

theorem issB_iff (i a : Nat) : P.issB i a = true ↔ P.G.issueOf a = some i ∧ P.G.obj a = false := by
  simp [Prog.issB, and_comm]

theorem sameFp_iff (a b : Nat) : P.sameFp a b = true ↔ P.G.SameFp a b := by
  simp only [Prog.sameFp, Prog.inFp, Prog.fp, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    Exec.SameFp, Exec.In]
  constructor
  · rintro ⟨h1, h2⟩ l; exact ⟨fun h => h1 l h, fun h => h2 l h⟩
  · intro h; exact ⟨fun l hl => (h l).1 hl, fun l hl => (h l).2 hl⟩

theorem sameTh_iff (hG : P.G.ev = P.ev) (a b : Nat) : P.sameTh a b = true ↔ P.G.SameThread a b := by
  simp only [Prog.sameTh, Prog.th?, Exec.SameThread, hG]
  cases P.ev a <;> cases P.ev b <;> simp <;> exact eq_comm

theorem po_iff (hG : P.G.ev = P.ev) (hro : ∀ r r', P.G.ro r r' ↔ r < r') (i j : Nat) :
    P.po i j = true ↔ P.G.po i j := by
  have key : ∀ ei ej, P.ev i = ei → P.ev j = ej → (P.po i j = true ↔ P.G.po i j) := by
    intro ei ej hi hj
    simp only [Prog.po, Prog.sameTh, Prog.th?, Prog.recOf, Prog.stage, Exec.po, hG, hro, hi, hj]
    rcases ei with ⟨l, v⟩ | ⟨t, r, k, x⟩ | ⟨u, b⟩ <;> rcases ej with ⟨l', v'⟩ | ⟨t', r', k', y⟩ | ⟨u', b'⟩ <;> simp
    exact fun _ => eq_comm
  exact key _ _ rfl rfl

theorem poTc_iff (hG : P.G.ev = P.ev) (hro : ∀ r r', P.G.ro r r' ↔ r < r') (u v : Nat) :
    P.poTc u v = true ↔ P.G.CausalPo u v := by
  simp [Prog.poTc, Exec.CausalPo, po_iff P hG hro, and_assoc, or_assoc]

theorem reads_iff (i : Nat) : P.reads i = true ↔ P.G.Reads i := Iff.rfl

theorem writes_iff (i : Nat) : P.writes i = true ↔ P.G.Writes i := decide_eq_true_iff

/-- The checker's scopes are the model's, in a program of one launch (whose `P.G` is). -/
theorem inScope_iff (hh : P.host = {}) (a b : Nat) : P.inScope a b = true ↔ P.G.ScopeIncludes a b := by
  unfold Prog.inScope
  split
  · next h => simp [hh, Exec.ScopeIncludes, beq_iff_eq.1 h, Exec.deviceOf, Exec.launchAt]
  · simp

theorem ms_iff (hG : P.G.ev = P.ev) (hh : P.host = {}) (hv : P.vias = #[]) (a b : Nat) :
    P.ms a b = true ↔ P.G.MorallyStrong a b := by
  have hA : ∀ e, P.G.address e = none := fun e => by unfold Exec.address; split <;> rfl
  simp only [Prog.ms, Prog.via, hv, inScope_iff P hh, hA,  Exec.MorallyStrong, Bool.and_eq_true, Bool.or_eq_true, ← sameTh_iff P hG, decide_eq_true_eq,
    ← sameFp_iff, Prog.mem, ← reads_iff, ← writes_iff, Exec.IsMemOp, Prog.proxy, beq_iff_eq, Bool.not_eq_true']
  cases P.reads a <;> cases P.writes a <;> cases P.reads b <;> cases P.writes b <;> simp [and_assoc]

theorem atomicWith_iff (hG : P.G.ev = P.ev) (hh : P.host = {}) (hv : P.vias = #[]) (a b : Nat) : P.atomicWith a b = true ↔ P.G.AtomicWith a b := by
  simp [Prog.atomicWith, Exec.AtomicWith, ms_iff P hG hh hv, sameFp_iff, and_assoc]

end Iff

end Lachesis.Audit
