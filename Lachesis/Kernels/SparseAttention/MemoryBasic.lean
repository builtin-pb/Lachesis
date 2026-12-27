import Kernels.SparseAttention.BankBasic

/-! # The record cursor between successive mbarrier operations

For issue order within a block we need only two ordinals. A transfer
adds one issue, even on its unsuccessful meeting path. A vector store
adds one store, independent of its width. Meeting and arithmetic
records, including failures, add neither. -/

namespace Lachesis.SparseAttention.Memory
open Front

structure Cursor where
  mark : Option MbOp
  issues : Nat
  stores : Nat
  seen : Bool

namespace Cursor

def reset (x : MbOp) : Cursor := ⟨some x,0,0,false⟩
def issue (s : Cursor) : Cursor := {s with issues := s.issues+1}
def store (s : Cursor) : Cursor := {s with stores := s.stores+1}

def isIssue (r : Rec) : Bool := r.own matches (.issue _ :: _) :: _
def isStore (r : Rec) : Bool := r.own matches (.acc ⟨_,.write .weak _⟩ :: _) :: _

def isAfter (r : Rec) : Bool := r.own matches [[.fence .tcAfter]]

def step (s : Cursor) (a : Option MbOp) (r : Rec) : Cursor :=
  match a with
  | some x => reset x
  | none => ⟨s.mark,s.issues+(isIssue r).toNat,s.stores+(isStore r).toNat,
      isAfter r || s.seen⟩

end Cursor

/-- Ordinary Tensor Memory events are separately covered by Lifetime. -/
def Safe (l : Loc) : Prop :=
  ∀ c o, l = sm c o → (204800 ≤ o ∧ o < 221184 ∨ 229376 ≤ o)

def Clean (fp : List Loc) : Prop := ∀ l ∈ fp, Safe l

def Stages (xs : List (List (Ev Loc))) : Prop :=
  ∀ st ∈ xs, ∀ a : Access Loc Empty .thread, .acc a ∈ st → Clean a.fp

structure Quiet (r : Rec) : Prop where
  own : Stages r.own
  unit : ∀ st ∈ r.unit, ∀ a ∈ st, Clean a.fp ∧ ∀ c i j, Loc.cell c i j ∉ a.fp
  noCommit : ∀ st, r.own[0]? = some st → .issue .commit ∉ st

/-- A data instruction is identified by the effect of the original
action, allowing any child and no assumption on the check. -/
def Effect (tick : Option MbOp) (r : Rec) : Tree → Prop
  | .done => False
  | .ask a _ => a.tick = tick ∧ ∃ m u v, a.effect m u v r

abbrev Sites := Cursor → Option MbOp → Rec → Prop

/-- In the nine producer completion words a contribution always
comes from an actual commit, never an ordinary release. -/
def Credit (a : Action) : Prop :=
  ∀ o n, a.tick = some (.arrive o n 0) → 229416 ≤ o → o < 229488 →
    ∀ m u v r, a.effect m u v r → r.own = [[.issue .commit]]

theorem Credit.none {a : Action} (idle : a.tick = none) : Credit a := by
  intro o n tick
  rw [idle] at tick
  cases tick

theorem Credit.away {a : Action} {o n i : Nat} (tick : a.tick = some (.arrive o n i))
    (outside : o < 229416 ∨ 229488 ≤ o) : Credit a := by
  intro x y eq
  cases tick.symm.trans eq
  omega

inductive Checks (P : Sites) : Cursor → Tree → Prop
  | done {s} : Checks P s .done
  | step {s : Cursor} {a : Action} {next : Told → Pick → Tree}
      (pay : Credit a)
      (site : ∀ m u v r, a.effect m u v r → Quiet r ∨ P s a.tick r)
      (rest : ∀ m u v r, a.effect m u v r → Checks P (s.step a.tick r) (next u v)) :
      Checks P s (.ask a next)

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {c i o n tx w m : Nat} {s : Cursor}
    {P : Sites} {q : Tree}

theorem Clean.shared (h : ∀ j < n, Safe (sm c (o+j))) : Clean (smBytesAt c o n) := by
  intro l hl
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  exact h _ (List.mem_range.mp hj)

theorem Safe.shared (h : 204800 ≤ o ∧ o < 221184 ∨ 229376 ≤ o) : Safe (sm c o) := by
  intro b p eq
  cases eq
  exact h

theorem Clean.bank (ho : 229376 ≤ o) : Clean (mb c o) :=
  shared fun _ _ => Safe.shared (by omega)

theorem Stages.append {s tail : List (List (Ev Loc))} (h : Stages s) (g : Stages tail) :
    Stages (s ++ tail) := by
  intro st hs
  exact (List.mem_append.mp hs).elim (h st) (g st)

theorem Stages.one {fp : List Loc} {op : Op Empty .thread} (h : Clean fp) :
    Stages [[.acc ⟨fp,op⟩]] := by
  intro st hs a ha
  obtain rfl := List.mem_singleton.mp hs
  cases List.mem_singleton.mp ha
  exact h

namespace Checks

theorem batch {f : Nat → Tree → Tree} {pos : Nat → Cursor}
    (step : ∀ j < n, ∀ q, Checks P (pos (j+1)) q → Checks P (pos j) (f j q))
    (more : Checks P (pos n) q) : Checks P (pos 0) ((List.range n).foldr f q) := by
  induction n generalizing q with
  | zero => exact more
  | succ n ih =>
    rw [List.range_succ,List.foldr_append]
    exact ih (fun j hj => step j (by omega)) (step n (by omega) q more)

theorem same {a : Action} {next : Told → Pick → Tree}
    (none : a.tick = none) (idle : ∀ m u v r, a.effect m u v r → Quiet r ∧ s.step a.tick r = s)
    (more : ∀ u v, Checks P s (next u v)) :
    Checks P s (.ask a next) := by
  refine .step (.none none) (fun m u v r e => .inl (idle m u v r e).1) ?_
  intro m u v r e
  rw [(idle m u v r e).2]
  exact more u v

theorem mark {a : Action} {next : Told → Pick → Tree} {x : MbOp}
    (tick : a.tick = some x) (pay : Credit a) (idle : ∀ m u v r, a.effect m u v r → Quiet r)
    (more : ∀ u v, Checks P (.reset x) (next u v)) :
    Checks P s (.ask a next) := by
  refine .step pay (fun m u v r e => .inl (idle m u v r e)) ?_
  intro m u v r _
  rw [tick]
  exact more u v

theorem wait (ho : 229376 ≤ o) (more : Checks P (.reset (.wait o n)) q) :
    Checks P s (Tree.wait c o n q) := by
  refine mark rfl (fun _ _ h => by cases h) ?_ (fun _ _ => more)
  rintro _ _ _ _ rfl
  refine ⟨?_,by simp,by simp⟩
  refine Stages.append (s := [_]) ?_ ?_ <;> exact Stages.one (Clean.bank ho)

theorem arrive (ho : 229376 ≤ o ∧ (o < 229416 ∨ 229488 ≤ o)) (more : Checks P (.reset (.arrive o n i)) q) :
    Checks P s (Tree.arrive c o n i tx q) := by
  refine mark rfl (.away rfl ho.2) ?_ (fun _ _ => more)
  rintro _ _ _ _ rfl
  exact ⟨Stages.one (Clean.bank ho.1),by simp,by simp⟩

theorem fence {f : Fence} (more : Checks P (s.step none ⟨[[.fence f]],[]⟩) q) :
    Checks P s (Tree.fence f q) := by
  refine .step (.none rfl) ?_ ?_
  · rintro _ _ _ _ rfl
    exact .inl ⟨by simp [Stages],by simp,by simp⟩
  · rintro _ _ _ _ rfl
    exact more

theorem exit : Checks P s Tree.exit := by
  refine same rfl ?_ (fun _ _ => .done)
  rintro _ _ _ _ rfl
  exact ⟨⟨by simp [Stages],by simp,by simp⟩,rfl⟩

theorem read {ls : List (List Loc)} {check : Told → Pick → Prop} {next : Told → Pick → Tree}
    (safe : ∀ fp ∈ ls, Clean fp) (more : ∀ u v, Checks P s (next u v)) :
    Checks P s (.ask (Tree.read ls check) next) := by
  refine same rfl ?_ more
  rintro _ _ _ _ rfl
  refine ⟨⟨?_,by simp,by simp⟩,?_⟩
  · intro st hst a ha
    obtain rfl := List.mem_singleton.mp hst
    obtain ⟨⟨fp,j⟩,hj,eq⟩ := List.mem_map.mp ha
    cases eq
    exact safe _ (List.fst_mem_of_mem_zipIdx hj)
  · cases ls <;> rfl

theorem param (more : Checks P s q) : Checks P s (Tree.param k o w q) := by
  refine read ?_ (fun _ _ => more)
  intro fp h l hl
  obtain rfl := List.mem_singleton.mp h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
  simp [Safe,sm]

theorem response {raw : Nat} (more : Checks P (.reset (.arrive 229632 n i)) q) :
    Checks P s (Tree.response c n i raw q) := by
  refine wait (by decide) (read ?_ (fun _ _ => arrive (by decide) more))
  intro fp h
  obtain rfl := List.mem_singleton.mp h
  exact Clean.shared fun _ _ => Safe.shared (by omega)

end Checks
end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Checks.response
