import Model.Model

/-!
# The checker on events

The checker judges a program as numbered events. A program is its events (`Event NatIds Nat`) and its layout (each
thread's CTA, the cluster size, each location's home CTA and space), read as an execution of the model (`Prog.G`). So
each fact of one event is the model's own: `Exec.acc?` and an access's facts (`Op.reads`, `obj`, `blocks`, `acq`,
`rel`, `strong`, `scope?`, `proxy`, `ctaOf`, `issueOf`, `fp`, …).

A realization fixes reads-from, coherence and the Fence-SC order. The values it reads are filled into the events
(`Real.vals`, `Real.G`), so what a read answers, whether it is defined and what a write writes are the model's too
(`Op.answers`, `Op.defined`, `Exec.wv`), except on leftover contents, which the checker holds as `.leftover` and
approximates (`onLeftover`). The stall search's program of the events `D` alone (`Prog.sub`, the model's
`Exec.RestrictsTo`) drops the others.

The relations over pairs and paths are restated over numbers, each beside the model's definition it decides, through
one closure (`closureB`), proved to compute `TransGen` (`closureB_spec`). The closures from every event
(`Prog.closuresOf`) read the relation's successors (`closureT_succTab`, `closureT_mem`).

The rest is unproved and is compared with the model instead. `evtchk --audit` (`Tools/Audit.lean`) decides the model's
own definitions on the execution each candidate is and compares them with this judge's verdicts: `NoThinAir`,
`Admitted` and each axiom, each fault, each outcome condition, `HangAt`'s body on each stall candidate, and the
admission of each stall set's executions of the events done. The audit does not compare that the candidates are every
execution, a candidate reading leftover contents, or the thread steps the search follows.
-/

namespace Lachesis

/-- The event with the value it read set to `v` (an event reading nothing is unchanged). -/
def Event.withVal {I : Ids} {E : Type} (v : Val) : Event I E → Event I E
  | .own t r k (.acc a) => .own t r k (.acc ⟨a.fp, a.op.withVal v⟩)
  | .unit i a => .unit i ⟨a.fp, a.op.withVal v⟩
  | e => e

end Lachesis

namespace Lachesis.Check

set_option linter.unusedSectionVars false

/-- The identities numbered: a thread, a record (its index in its thread's run), a CTA, a cluster, a location. -/
abbrev NatIds : Ids := { Th := Nat, Rec := Nat, Cta := Nat, Clu := Nat, Loc := Nat }


instance : Inhabited (Event NatIds Nat) := ⟨.init 0 (.num 0)⟩

/-! ## Saturation: the one closure every checker runs, proved to compute `TransGen` -/

section Sat

variable {α : Type} [DecidableEq α]

/-- The successors of a set not yet in it. -/
def newOf (succ : α → List α) (S : List α) : List α := (S.flatMap succ).filter fun y => !S.contains y

/-- Saturate `S` under `succ`; `none` when `fuel` rounds end before a closed set (an undecided run, never a verdict). -/
def sat (succ : α → List α) : Nat → List α → Option (List α)
  | 0, _ => none
  | f + 1, S => if (newOf succ S).isEmpty then some S else sat succ f (S ++ (newOf succ S).dedup)

/-- Started from a set of states reachable from `x` that holds `x`'s successors, a saturation that ends computes
exactly what `x` reaches in one or more steps. -/
theorem sat_spec (succ : α → List α) (x : α) : ∀ (f : Nat) (S T : List α),
    (∀ y ∈ S, Relation.TransGen (fun a b => b ∈ succ a) x y) → (∀ y ∈ succ x, y ∈ S) →
    sat succ f S = some T → ∀ y, y ∈ T ↔ Relation.TransGen (fun a b => b ∈ succ a) x y := by
  intro f
  induction f with
  | zero => intro S T _ _ h; simp [sat] at h
  | succ f ih =>
    intro S T hS hx h
    by_cases hn : (newOf succ S).isEmpty = true
    · simp only [sat, hn, ite_true, Option.some.injEq] at h
      subst h
      have hclosed : ∀ s ∈ S, ∀ y ∈ succ s, y ∈ S := by
        intro s hs y hy
        by_contra hyS
        have hmem : y ∈ newOf succ S := by
          simp only [newOf, List.mem_filter, List.mem_flatMap]
          exact ⟨⟨s, hs, hy⟩, by simpa using hyS⟩
        rw [List.isEmpty_iff] at hn
        rw [hn] at hmem
        simp at hmem
      intro y
      constructor
      · exact hS y
      · intro hr
        induction hr with
        | single hb => exact hx _ hb
        | tail _ hbc ihr => exact hclosed _ ihr _ hbc
    · simp only [sat, hn, Bool.false_eq_true, ite_false] at h
      refine ih _ _ ?_ ?_ h
      · intro y hy
        rcases List.mem_append.1 hy with hy | hy
        · exact hS y hy
        · have hy' : y ∈ newOf succ S := List.mem_dedup.1 hy
          simp only [newOf, List.mem_filter, List.mem_flatMap] at hy'
          obtain ⟨⟨s, hs, hys⟩, _⟩ := hy'
          exact Relation.TransGen.tail (hS s hs) hys
      · intro y hy; exact List.mem_append_left _ (hx y hy)

end Sat

/-- The successors of `a` among events `0 … n-1` under a Boolean relation. -/
def succOf (n : Nat) (r : Nat → Nat → Bool) (a : Nat) : List Nat := (List.range n).filter (r a)

/-- The transitive closure of a relation on events, as a `Prop`. -/
def Closure (n : Nat) (r : Nat → Nat → Bool) (x y : Nat) : Prop :=
  Relation.TransGen (fun a b => b < n ∧ r a b = true) x y

/-- The checker's form: what `x` reaches, or `none` (undecided). -/
def closureB (n : Nat) (r : Nat → Nat → Bool) (x : Nat) : Option (List Nat) :=
  sat (succOf n r) (n + 1) (succOf n r x)

theorem closureB_spec (n : Nat) (r : Nat → Nat → Bool) (x : Nat) (T : List Nat) (h : closureB n r x = some T)
    (y : Nat) : y ∈ T ↔ Closure n r x y := by
  have hrel : (fun a b => b ∈ succOf n r a) = (fun a b => b < n ∧ r a b = true) := by
    funext a b; simp [succOf, List.mem_filter, List.mem_range]
  have := sat_spec (succOf n r) x (n + 1) (succOf n r x) T (fun y hy => Relation.TransGen.single hy)
    (fun y hy => hy) h y
  rw [hrel] at this
  exact this

/-- Every event's successors under `r` (`succOf`), tabled once, so the closures from all events (`closureT`) evaluate
`r` once a pair. -/
def succTab (n : Nat) (r : Nat → Nat → Bool) : Array (List Nat) := ((List.range n).map (succOf n r)).toArray

/-- `mem` with each of `ys` set. -/
def markAll (mem : Array Bool) (ys : List Nat) : Array Bool := ys.foldl (fun m y => m.set! y true) mem

/-- `sat` from `S`, its last block `F` and `mem` marking `S`'s members. Only the block's successors can be new (the
others' are in `S`), and membership is read off `mem`, so a round costs the block's successors, not `S`'s with a search
of `S` for each (`satF_eq`). -/
def satF (succ : Nat → List Nat) : Nat → List Nat → List Nat → Array Bool → Option (List Nat)
  | 0, _, _, _ => none
  | f + 1, S, F, mem =>
    let new := (F.flatMap succ).filter fun y => !mem.getD y false
    if new.isEmpty then some S else satF succ f (S ++ new.dedup) new.dedup (markAll mem new)

/-- `closureB` over a table of successors (`succTab`), saturated block by block (`satF`; the same list as `sat`'s,
`closureT_sat`). -/
def closureT (n : Nat) (t : Array (List Nat)) (x : Nat) : Option (List Nat) :=
  satF (t.getD · []) (n + 1) (t.getD x []) (t.getD x []) (markAll (Array.replicate n false) (t.getD x []))

theorem markAll_size (mem : Array Bool) : ∀ ys : List Nat, (markAll mem ys).size = mem.size := by
  intro ys
  induction ys generalizing mem with
  | nil => rfl
  | cons y ys ih => simp only [markAll, List.foldl_cons] at ih ⊢; rw [ih]; simp

theorem markAll_getD (mem : Array Bool) : ∀ (ys : List Nat) (y : Nat), y < mem.size →
    (markAll mem ys).getD y false = (mem.getD y false || ys.contains y) := by
  intro ys
  induction ys generalizing mem with
  | nil => intro y _; simp [markAll]
  | cons z ys ih =>
    intro y hy
    simp only [markAll, List.foldl_cons] at ih ⊢
    rw [ih _ y (by simpa using hy)]
    have hs : (mem.set! z true).size = mem.size := by simp
    by_cases h : z = y
    · subst h; simp [Array.getD, hy]
    · have hz : (mem.set! z true).getD y false = mem.getD y false := by
        unfold Array.getD
        rw [dif_pos (by rw [hs]; exact hy), dif_pos hy]
        simp only [Array.set!]
        exact Array.getElem_setIfInBounds_ne hy h
      rw [hz]
      simp [List.contains_cons, Ne.symm h]

/-- `satF` computes `sat`: started from `S' ++ F` with every successor of `S'` in it and `mem` marking it, a round's
new members are the block's successors outside it, in the same order. -/
theorem satF_eq (succ : Nat → List Nat) (n : Nat) (hs : ∀ a, ∀ y ∈ succ a, y < n) :
    ∀ (f : Nat) (S' F : List Nat) (mem : Array Bool), mem.size = n →
    (∀ y, y < n → mem.getD y false = (S' ++ F).contains y) → (∀ y ∈ S' ++ F, y < n) →
    (∀ s ∈ S', ∀ y ∈ succ s, y ∈ S' ++ F) → satF succ f (S' ++ F) F mem = sat succ f (S' ++ F) := by
  intro f
  induction f with
  | zero => intro _ _ _ _ _ _ _; rfl
  | succ f ih =>
    intro S' F mem hsz hmem hlt hcl
    have hnew : newOf succ (S' ++ F) = (F.flatMap succ).filter fun y => !mem.getD y false := by
      unfold newOf
      rw [List.flatMap_append, List.filter_append]
      have h1 : (S'.flatMap succ).filter (fun y => !(S' ++ F).contains y) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        obtain ⟨s, hs', hys⟩ := List.mem_flatMap.1 hy
        have := hcl s hs' y hys
        simp only [Bool.not_eq_true', Bool.not_eq_false, List.contains_iff_mem]
        exact this
      rw [h1, List.nil_append]
      apply List.filter_congr
      intro y hy
      obtain ⟨s, _, hys⟩ := List.mem_flatMap.1 hy
      rw [hmem y (hs s y hys)]
    simp only [satF, sat]
    rw [hnew]
    split
    · rfl
    · rename_i hne
      apply ih
      · rw [markAll_size, hsz]
      · intro y hy
        rw [markAll_getD _ _ _ (by rw [hsz]; exact hy), hmem y hy]
        simp [List.contains_iff_mem, List.mem_dedup, Bool.or_assoc]
      · intro y hy
        rcases List.mem_append.1 hy with h | h
        · exact hlt y h
        · obtain ⟨⟨s, _, hys⟩, _⟩ := List.mem_filter.1 (List.mem_dedup.1 h) |>.imp_left List.mem_flatMap.1
          exact hs s y hys
      · intro s hs' y hys
        rcases List.mem_append.1 hs' with h | h
        · exact List.mem_append_left _ (hcl s h y hys)
        · by_cases hin : y ∈ S' ++ F
          · exact List.mem_append_left _ hin
          · apply List.mem_append_right
            rw [List.mem_dedup]
            refine List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨s, h, hys⟩, ?_⟩
            rw [hmem y (hs s y hys)]
            simpa [List.contains_iff_mem] using hin

/-- The block-by-block saturation is `sat`, its table's successors below `n`. -/
theorem closureT_sat (n : Nat) (t : Array (List Nat)) (x : Nat) (ht : ∀ a, ∀ y ∈ t.getD a [], y < n) :
    closureT n t x = sat (t.getD · []) (n + 1) (t.getD x []) := by
  have h := satF_eq (t.getD · []) n ht (n + 1) [] (t.getD x []) (markAll (Array.replicate n false) (t.getD x []))
    (by rw [markAll_size]; simp)
    (fun y hy => by rw [markAll_getD _ _ _ (by simpa using hy)]; simp [Array.getD, hy])
    (fun y hy => ht x y (by simpa using hy)) (fun s hs => by simp at hs)
  simpa [closureT] using h

theorem flatMap_congr' {l : List Nat} {f g : Nat → List Nat} (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    rw [h x (by simp), ih (fun a ha => h a (by simp [ha]))]

/-- Saturations whose successor functions agree below `n`, and stay below `n`, agree from a start below `n`. -/
theorem sat_congr (succ succ' : Nat → List Nat) (n : Nat) (hs : ∀ a, a < n → succ a = succ' a)
    (hb : ∀ a, ∀ y ∈ succ a, y < n) :
    ∀ (f : Nat) (S : List Nat), (∀ y ∈ S, y < n) → sat succ f S = sat succ' f S := by
  intro f
  induction f with
  | zero => intro S _; rfl
  | succ f ih =>
    intro S hS
    have hnew : newOf succ S = newOf succ' S := by
      unfold newOf
      rw [flatMap_congr' (fun a ha => hs a (hS a ha))]
    simp only [sat, ← hnew]
    split
    · rfl
    · rw [hnew]
      apply ih
      intro y hy
      rcases List.mem_append.1 hy with h | h
      · exact hS y h
      · have h' := List.mem_dedup.1 h
        rw [← hnew] at h'
        simp only [newOf, List.mem_filter, List.mem_flatMap] at h'
        obtain ⟨⟨a, _, hya⟩, _⟩ := h'
        exact hb a y hya

/-- `closureB` reads its relation only below `n`. -/
theorem closureB_congr (n : Nat) (r r' : Nat → Nat → Bool) (h : ∀ a b, a < n → b < n → r a b = r' a b)
    (x : Nat) (hx : x < n) : closureB n r x = closureB n r' x := by
  have hs : ∀ a, a < n → succOf n r a = succOf n r' a := by
    intro a ha
    unfold succOf
    apply List.filter_congr
    intro b hb
    exact h a b ha (List.mem_range.1 hb)
  have hb : ∀ a, ∀ y ∈ succOf n r a, y < n := by
    intro a y hy
    simp only [succOf, List.mem_filter, List.mem_range] at hy
    exact hy.1
  unfold closureB
  rw [hs x hx]
  apply sat_congr _ _ n hs hb
  intro y hy
  simp only [succOf, List.mem_filter, List.mem_range] at hy
  exact hy.1

theorem succTab_getD (n : Nat) (r : Nat → Nat → Bool) (a : Nat) (ha : a < n) :
    (succTab n r).getD a [] = succOf n r a := by
  simp [succTab, Array.getD, ha]

/-- The tabled closure is the closure, from every event. -/
theorem closureT_succTab (n : Nat) (r : Nat → Nat → Bool) (x : Nat) (hx : x < n) :
    closureT n (succTab n r) x = closureB n r x := by
  have hlt : ∀ a, ∀ y ∈ succOf n r a, y < n := fun a y hy => by
    simp only [succOf, List.mem_filter, List.mem_range] at hy; exact hy.1
  rw [closureT_sat n _ x (fun a y hy => by
    by_cases ha : a < n
    · rw [succTab_getD n r a ha] at hy; exact hlt a y hy
    · simp [succTab, Array.getD, ha] at hy)]
  unfold closureB
  rw [succTab_getD n r x hx]
  exact (sat_congr _ _ n (fun a ha => (succTab_getD n r a ha).symm) hlt (n + 1) _ (hlt x)).symm

/-- Membership in a closure, `false` when undecided, which none is (`closureB_isSome`, `Tools/Exact.lean`). -/
def inClosure (o : Option (List Nat)) (y : Nat) : Bool := (o.getD []).contains y

/-- Each of events `0 … n-1`'s successors under the pairs `ps`, a table for `closureT` built from the pairs alone, not
from a test of every pair (a pair outside the events adds none). -/
def succPairs (n : Nat) (ps : List (Nat × Nat)) : Array (List Nat) :=
  ps.foldl (fun t (a, b) => if b < n then t.modify a (b :: ·) else t) (Array.replicate n [])

/-- The union of two tables of successors. -/
def succUnion (s t : Array (List Nat)) : Array (List Nat) := s.zipWith (· ++ ·) t



/-! ## Programs -/

/-- A program's events and layout on numbered events and locations: its first `locs` events are the locations'
initial values; each thread's CTA (`ctas`) and `%tid.x` (`tids`, its index in its CTA), each CTA's cluster (`clu`,
named by its first CTA, `Front.Clusters.clu`), each location's home CTA (`home`), and the shared, Tensor Memory and
barrier (`.res`) locations. -/
structure Layout where
  evs : Array (Event NatIds Nat)
  locs : Nat
  ctas : Array Nat := #[]
  tids : Array Nat := #[]
  clu : Nat → Nat := id
  home : Array Nat := #[]
  shared : List Nat := []
  param : List Nat := []
  locals : List Nat := []
  tmem : List Nat := []
  res : List Nat := []
  answer : Nat → Option (Option Nat)
  /-- The program's launches (`Prog`'s `host`). The events are on the bytes themselves (`Exec.fp`). -/
  host : HostProgram Nat Nat := {}
  /-- The address each event names its bytes at (`Exec.address`). -/
  vias : Array (Option Nat) := #[]

namespace Layout

variable (D : Layout)

def n : Nat := D.evs.size
def ev (i : Nat) : Event NatIds Nat := D.evs.getD i default
def rng : List Nat := List.range D.n

/-- The CTA whose shared memory holds a location. -/
def owner (l : Nat) : Nat := D.home.getD l 0

def space (l : Nat) : Space :=
  if D.shared.contains l then .shared
  else if D.param.contains l then .param
  else if D.locals.contains l then .local
  else if D.tmem.contains l then .tmem
  else if D.res.contains l then .res
  else .global

/-- The program as an execution of the model, its events as they stand (`Wit.G` fills in a realization's values). -/
def exec : Exec NatIds Nat :=
  { ev := D.ev, ro := fun a b => a < b, rf := fun _ _ _ => False, co := fun _ _ => False, sc := fun _ _ => False,
    cta := fun t => D.ctas.getD t 0, clu := D.clu,
    space := D.space, home := D.owner, answer := D.answer }

end Layout

/-- A program: its layout, with the execution it is (`Layout.exec`), built once, and, tabled once by location, each
location's space, writes and accesses (`Prog.space`, `Prog.writesTo`, `Wit.accesses`). -/
structure Prog extends Layout where
  G : Exec NatIds Nat
  spaces : Array Space := #[]
  writers : Array (List Nat) := #[]
  accs : Array (List Nat) := #[]

/-- `Exec.Writes`, decided. -/
instance (G : Exec NatIds Nat) : DecidablePred G.Writes := fun e => by unfold Exec.Writes; split <;> infer_instance

def Layout.prog (D : Layout) : Prog :=
  let G := D.exec
  let sp0 := Array.replicate D.locs Space.global
  let sp1 := D.res.foldl (fun a l => if l < D.locs then a.set! l .res else a) sp0
  let sp2 := D.tmem.foldl (fun a l => if l < D.locs then a.set! l .tmem else a) sp1
  let sp3 := D.locals.foldl (fun a l => if l < D.locs then a.set! l .local else a) sp2
  let sp4 := D.param.foldl (fun a l => if l < D.locs then a.set! l .param else a) sp3
  let spaces := D.shared.foldl (fun a l => if l < D.locs then a.set! l .shared else a) sp4
  let writers := (D.rng.foldl (fun t i =>
    if decide (G.Writes i) then (G.fp i).eraseDups.foldl (fun t l => if l < D.locs then t.modify l (i :: ·) else t) t
    else t) (Array.replicate D.locs [])).map List.reverse
  let accs := (D.rng.foldl (fun t i =>
    if ((G.acc? i).any (·.2.reads) || decide (G.Writes i)) && !(match D.ev i with | .init .. => true | _ => false) then
      (G.fp i).eraseDups.foldl (fun t l => if l < D.locs then t.modify l (i :: ·) else t) t
    else t) (Array.replicate D.locs [])).map List.reverse
  { D with G := G, spaces := spaces, writers := writers, accs := accs }

/-- A realization: the write each read reads each byte of its footprint from (in footprint order), each location's
coherence order (the initial write first), and the Fence-SC order (`Exec.sc`) as a sequence of the `fence.sc`s. -/
structure Real where
  rf : Array (List Nat)
  co : Array (List Nat)
  sc : List Nat := []

namespace Prog

variable (P : Prog)

def isInit (i : Nat) : Bool := match P.ev i with
  | .init .. => true
  | _ => false
def reads (i : Nat) : Bool := (P.G.acc? i).any (·.2.reads)
def writes (i : Nat) : Bool := decide (P.G.Writes i)
def mem (i : Nat) : Bool := P.reads i || P.writes i
def fp (i : Nat) : List Nat := P.G.fp i
def cta (i : Nat) : Nat := P.G.ctaOf i

/-- A thread's own event's thread, record and stage. -/
def th? (i : Nat) : Option Nat := match P.ev i with
  | .own t .. => some t
  | _ => none
def recOf (i : Nat) : Nat := match P.ev i with
  | .own _ r _ _ => r
  | _ => 0
def stage (i : Nat) : Nat := match P.ev i with
  | .own _ _ k _ => k
  | _ => 0

def isThread (i : Nat) : Bool := (P.th? i).isSome

def sameTh (i j : Nat) : Bool := match P.th? i, P.th? j with
  | some a, some b => a == b
  | _, _ => false

def sameUnit (i j : Nat) : Bool := match P.G.issueOf i, P.G.issueOf j with
  | some a, some b => a == b
  | _, _ => false

/-- Program order (`Exec.po`): a thread's events by record, and within one record by stage. -/
def po (i j : Nat) : Bool :=
  P.sameTh i j && (P.recOf i < P.recOf j || (P.recOf i == P.recOf j && P.stage i < P.stage j))

/-- `w` is performed by a unit whose issue follows `x` in order. -/
def issuedAfter (x w : Nat) : Bool := match P.G.issueOf w with
  | some i => P.po x i
  | none => false

def issuer (i : Nat) : Nat := (P.G.issueOf i).getD i
def iss (i : Nat) : Option AsyncOp := (P.G.issueOf i).bind P.G.asyncOp
/-- A unit's access, whose value the unit provides (`Exec.Carries`' fourth line). -/
def isAccess (i : Nat) : Bool := (P.G.issueOf i).isSome && !P.G.obj i
def proxy (i : Nat) : Proxy := P.G.proxy i

def inFp (i l : Nat) : Bool := (P.fp i).contains l
def overlap (a b : Nat) : Bool := (P.fp a).any (P.inFp b)
def sameFp (a b : Nat) : Bool := (P.fp a).all (P.inFp b) && (P.fp b).all (P.inFp a)

instance {I : Ids} [DecidableEq I.Cta] [DecidableEq I.Clu] {E : Type} (G : Exec I E) (a b : E) :
    Decidable (G.ScopeIncludes a b) := by
  unfold Exec.ScopeIncludes
  split <;> infer_instance

/-- `Exec.address`. -/
def via (e : Nat) : Option Nat := (P.vias.getD e none)

/-- Thread `t`'s launch (`Exec.launchOf`). -/
def cluTh (t : Nat) : Nat := P.clu (P.ctas.getD t 0)
def launch (t : Nat) : Nat := P.host.launch (P.cluTh t)

/-- `Exec.deviceOf`, on the program's launches. -/
def dev (e : Nat) : Nat := P.host.device (P.host.launch (P.G.cluOf e))

/-- `Exec.ScopeIncludes`, `.gpu` on the devices of the program's launches. -/
def inScope (a b : Nat) : Bool :=
  if P.G.scope? a == some .gpu then P.dev a == P.dev b else decide (P.G.ScopeIncludes a b)

/-- Morally strong (`Exec.MorallyStrong`). -/
def ms (a b : Nat) : Bool :=
  (P.sameTh a b || P.inScope a b && P.inScope b a) &&
    P.proxy a == P.proxy b && (!(P.mem a && P.mem b) || P.sameFp a b &&
      (P.via a == P.via b || P.G.thOf a != P.G.thOf b && P.G.scope? a == some .sys && P.G.scope? b == some .sys))

/-- `Exec.AtomicWith`. -/
def atomicWith (a b : Nat) : Bool := P.ms a b || (P.G.obj a && P.G.obj b && P.sameFp a b)

/-- The writes to location `l` (tabled, `Layout.prog`: in a well-formed program, `wf`, every write's footprint is
among the `locs` locations). -/
def writesTo (l : Nat) : List Nat := P.writers.getD l []

/-- The space of location `l` (`Layout.space`, tabled by `Layout.prog`). -/
def space (l : Nat) : Space := match P.spaces[l]? with
  | some s => s
  | none => P.toLayout.space l

def isCommit (bulk : Bool) (c : Nat) : Bool := match P.ev c with
  | .own _ _ _ (.commitGroup b) => b == bulk
  | _ => false

def commitsBetween (bulk : Bool) (j b : Nat) : Nat → Bool
  | 0 => P.po j b
  | k + 1 => P.rng.any fun c => P.po j c && P.isCommit bulk c && commitsBetween bulk c b k

/-- What completion `b` reports of access `a`, issued by `j` as `c` (`Exec.TrackedByArm`). -/
def reportArm (a j : Nat) (c : AsyncOp) (b : Nat) : Bool := match P.ev b with
  | .own _ _ _ (.asyncWait (.group bulk k)) =>
    (if bulk then c == .bulkGroup || P.proxy a == .tensormap else c == .cpAsync) && P.commitsBetween bulk j b (k + 1)
  | .own _ _ _ (.asyncWait (.groupRead k)) =>
    (c == .bulkGroup || P.proxy a == .tensormap) && P.commitsBetween true j b (k + 1) && (P.G.operand? a).isSome
  | .own _ _ _ (.asyncWait (.tc store)) => P.po j b && c == (if store then .tcSt else .tcLd)
  | .unit i _ => P.po j i && match P.G.asyncOp i with
    | some .commit => c.committed
    | some .cpArrive => c == .cpAsync
    | _ => false
  | _ => false

/-- `Exec.CompletedBy`. -/
def rep (a s : Nat) : Bool :=
  !P.G.obj a && ((P.sameUnit a s && P.G.obj s) || (P.iss a).any fun c => P.reportArm a (P.issuer a) c s)

/-! ### Launches (`HostProgram`) -/

/-- A `griddepcontrol.wait`. -/
def isGridWait (w : Nat) : Bool := P.ev w matches .own _ _ _ (.asyncWait .grid)

/-- `Exec.IsStart`. -/
def isStart (w : Nat) : Bool := P.ev w matches .own _ _ _ (.asyncWait .start)

/-- `Exec.Prereq`. -/
def prereq (t t' : Nat) : Bool := (P.host.prereqs (P.launch t')).contains (P.launch t)

/-- `Exec.InFlight`. -/
def inFlight (t t' : Nat) : Bool := (P.host.inFlight (P.launch t')).contains (P.launch t)

/-- `Exec.WaitsFor`. -/
def waitsForTh (w t : Nat) : Bool :=
  let (s, g) := (P.isStart w, P.isGridWait w)
  (s || g) && (P.th? w).any fun t' => s && P.prereq t t' || g && P.inFlight t t'

/-- `Exec.AfterGrid`. -/
def afterGrid (u w : Nat) : Bool := (P.G.thOf u).any (P.waitsForTh w)

/-- `Exec.Ended` in the whole program. -/
def ended (t : Nat) : Bool := P.rng.any fun e => match P.ev e with
  | .own t' _ _ .exit => t' == t
  | .own _ _ _ (.issue (.tryCancel r)) => P.answer r == some (some (P.clu (P.ctas.getD t 0)))
  | _ => false

/-- `Exec.Triggers`. -/
def triggers (first : Bool) (g : Nat) : Bool := match P.ev g with
  | .own _ _ _ (.launchDependents b) => b == first
  | _ => false

/-- `Exec.LetsGo` in the whole program. -/
def letsGo (t : Nat) : Bool :=
  let calls := fun first => P.rng.any fun g => P.triggers first g && P.cta g == P.ctas.getD t 0
  calls true || P.ended t && !calls false

/-- `Exec.LetsStart`. -/
def letsStart (u v : Nat) : Bool := P.isStart v && P.G.rel u && !P.writes u && P.inScope u v &&
  P.rng.any (fun g => P.triggers true g && P.po u g) && (P.th? u).any fun t => (P.th? v).any fun t' => P.inFlight t t'

/-- `Exec.Starts`. -/
def starts (u w : Nat) : Bool := P.afterGrid u w && P.isStart w || P.letsStart u w

/-- A thread not ended is one `p` holds of (`Exec.GridsEnded`, `Exec.KeptBack`). -/
def unended (p : Nat → Bool) : Bool := (List.range P.ctas.size).any fun t => p t && !P.ended t

/-! ### What waits for what (`Exec.Enables`) -/

def waited (a : Nat) : Bool := P.G.blocks a || P.rng.any fun x => P.rep x a || P.afterGrid x a

/-- The blocking reads (a wait, a spin): the reads, not initial, whose access blocks; each has an exit condition
(`Wit.needOk`). -/
def blockers : List Nat := P.rng.filter fun i => P.reads i && !P.isInit i && P.G.blocks i

def isExit (i : Nat) : Bool := match P.ev i with
  | .own _ _ _ .exit => true
  | _ => false

def effect (b : Nat) : Bool := P.writes b || P.G.obj b || (P.rng.any fun u => P.G.issueOf u == some b) || P.isExit b

/-- What waits for what, given `waited a` and `effect b` (`wa`, `eb`): `waitsFor` computes them for its pair, the
program's table (`tabs`) once for each event, not again for each pair. -/
def waitsVia (wa eb : Bool) (a b : Nat) : Bool :=
  (wa && P.po a b &&
    (P.G.acq a || (eb && (!P.reads a || !(P.writes b && !P.reads b) || P.G.strong b || P.overlap a b)))) ||
  P.G.issueOf b == some a || (P.rep a b && !(P.reads a && P.writes a)) || P.afterGrid a b

def waitsFor (a b : Nat) : Bool := P.waitsVia (P.waited a) (P.effect b) a b

/-- PTX's pipelined pairs (`Exec.Pipe`). -/
def pipe (x y : Nat) : Bool :=
  P.po (P.issuer x) (P.issuer y) &&
  match P.iss x, P.iss y with
  | some a, some b => Exec.pipes (a, P.G.operand? x) (b, P.G.operand? y) && (a != .tcCp true || P.overlap x y)
  | _, _ => false

end Prog

/-! ## Leftover contents in the checker

A read with a byte no write gave holds `.leftover` here (`Real.assembleOf`). It stands for the number `Exec.Returns`
lets such a read return, which the checker does not choose, since it tries only the program's values. On it, a data
wait answers true where some number meets its exit condition (`answersOf`), and fails in the stall test where some
number fails it (`Prog.stuckIn`); both are decided (`someAnswers`). Elsewhere the checker over-approximates what some
number gives, in a program already bad (`Exec.ReadsLeftover`) or one whose search says that a decision rests on a value
it did not try (`GS.openMasks`). An access defined on a number is defined (a data code,
as on every number, and the free). An atomic data update that gives the same number on every numeric old value
(`exch`, `and 0`, `or` all ones, `min` or `max` at the type's bound, `inc 0`, `dec 0`) writes that number, the free
writes a cell unheld, and any other data update writes `.leftover` again (`updVal`, `wvOf`). -/

/-- The access read leftover contents and is defined on a number (`Exec.Returns` reads one there; 0 stands for each). -/
def onLeftover {p : Perf} (a : Op Nat p) : Bool := a.rv? == some .leftover && (a.withVal (.num 0)).defined

/-- The numbers tried for one on which a condition answers a given way: for a loop's exit, its body's literals, each
taken back through another by a difference, an exclusive or and a shift, and the ends of the unsigned, the signed and the
floating-point order (the infinities) at each width. Every answer a single comparison gives is among theirs (`someAnswers`); a longer body's may not be. -/
def _root_.Lachesis.Cond.probes : Cond → List Nat
  | .exits b .. =>
    let ns := b.flatMap fun (_, _, xs) => xs.filterMap fun | .imm n => some n | _ => none
    ns ++ ([8, 16, 32, 64].flatMap fun w => [0, 2 ^ w - 1, 2 ^ (w - 1), 2 ^ (w - 1) - 1]) ++
      ([(16, 5), (16, 8), (32, 8), (64, 11)].flatMap fun (w, e) =>
        let inf := (2 ^ e - 1) * 2 ^ (w - 1 - e); [inf, 2 ^ (w - 1) + inf]) ++
      ns.flatMap fun n => ns.flatMap fun m =>
        [(n + 2 ^ 64 - m) % 2 ^ 64, (n + 2 ^ 32 - m % 2 ^ 32) % 2 ^ 32, n ^^^ m, n * 2 ^ (m % 64)]
  | _ => [0]

/-- The open bits of a register computation's result, from its operands' values and open bits: in place through `mov`,
`pack`, `and`, `or`, `selp` and an unsigned `bfe`; a comparison's result is open in its one bit, any other that reads
some in every bit. -/
def _root_.Lachesis.AluOp.openBits (o : AluOp) (xs : List (Nat × Nat)) : Nat := match o, xs with
  | .and w, [(a, h), (b, k)] => bits (h &&& (b ||| k) ||| k &&& (a ||| h)) 0 w
  | .or w, [(a, h), (b, k)] =>
    let one := fun a h => (2 ^ 128 - 1) ^^^ (a &&& ((2 ^ 128 - 1) ^^^ h))
    bits (h &&& one b k ||| k &&& one a h) 0 w
  | .selp, [(_, h), (_, k), (c, l)] => if l != 0 then 2 ^ 128 - 1 else if c == 0 then k else h
  | .setp .., xs => if xs.any (·.2 != 0) then 1 else 0
  | .mov, [(_, h)] => h
  | .pack w, [(_, h), (_, k)] => bits h 0 w + bits k 0 w * 2 ^ w
  | .bfe _ false, [(_, h), (p, 0), (n, 0)] => bits h (p % 2 ^ 8) (n % 2 ^ 8)
  | _, _ => if xs.any (·.2 != 0) then 2 ^ 128 - 1 else 0

/-- Whether a loop exits on every number its body is defined on: it does on 0, and no bit of the number reaches the exit
(`AluOp.openBits`). -/
def _root_.Lachesis.Cond.always : Cond → Bool
  | c@(.exits b p _) =>
    let regs := b.foldl (fun m (o, d, srcs) =>
      let xs := srcs.map fun | .reg r => m r | a => ((closedVal {} a).getD 0, 0)
      let v := (o.apply (xs.map (·.1)), o.openBits xs)
      fun r => if r == d then v else m r) fun r => (0, if r == 0 then 2 ^ 128 - 1 else 0)
    c.eval (.num 0) == some true && (regs p).2 == 0
  | _ => false

/-- The numbers `someAnswers` tries for access `a`. -/
def probes {p : Perf} : Op Nat p → List Nat
  | .read _ (.test c) _ | .read _ (.wait c) _ | .rmw _ _ (some (.wait c)) _ => c.probes
  | _ => [0]

/-- Whether some number read by access `a` gives `ans` as its answer (`Op.answers`), what leftover contents give: a read
of them returns some number (`Exec.Returns`). A comparison of a `w`-bit value with `n` holds of an interval of its order
(unsigned, signed or floating-point), or of every value but `n`, and so does its negation: each, if it holds of any value, holds of `n`
or of an end of the order. For a longer body the search may miss a number: the program is then already bad
(`Exec.ReadsLeftover`), or its verdict left open (`GS.openMasks`). -/
def someAnswers {p : Perf} (a : Op Nat p) (ans : Bool) : Bool :=
  (probes a).any fun v => (a.withVal (.num v)).answers == ans

/-- `Op.answers` of the event's access; for a data code on leftover contents, whether some number meets it
(`someAnswers`). -/
def answersOf (G : Exec NatIds Nat) (e : Nat) : Bool :=
  (G.acc? e).all (·.2.answers) || ((G.acc? e).map fun a => onLeftover a.2 && someAnswers a.2 true).getD false

/-- `Upd.eval`, and on `.leftover` the value `u` writes when every numeric old value gives the same one (`exch`,
`and 0`, `or` all ones, `min` or `max` at the type's bound, `inc 0`, `dec 0`, and the free, a cell unheld): each is
bit-wise, monotone on the unsigned or signed `8k`-bit order, steps at `0, 1, 2` or is constant, so agreeing at the
order's ends and `0, 1, 2` suffices. -/
def updVal (u : Upd) : Val → Val
  | .leftover => match u with
    | .atom .exch _ k | .atom .inc _ k | .atom .dec _ k =>
      let w := 8 * k
      let v0 := u.eval (.num 0)
      if [1, 2, 2 ^ w - 1].all fun x => u.eval (.num x) == v0 then v0.getD .leftover else .leftover
    | .atom (.alu (.and w')) _ k | .atom (.alu (.or w')) _ k
    | .atom (.alu (.min w' _)) _ k | .atom (.alu (.max w' _)) _ k =>
      let w := 8 * k
      let v0 := u.eval (.num 0)
      if w' == w && [2 ^ w - 1, 2 ^ (w - 1), 2 ^ (w - 1) - 1].all fun x => u.eval (.num x) == v0 then
        v0.getD .leftover
      else .leftover
    | .dealloc .. => (u.eval (.num 0)).getD .leftover
    | _ => .leftover
  | v => (u.eval v).getD v

/-- `Exec.wv`, with an update on leftover contents writing the value it writes on every numeric old value (`updVal`,
S:27537–27543, S:21520–21527). -/
def wvOf (G : Exec NatIds Nat) (w : Nat) : Val := match G.ev w with
  | .own _ _ _ (.acc ⟨_, .rmw _ u _ v⟩) | .unit _ ⟨_, .rmw _ u _ v⟩ => updVal u v
  | _ => G.wv w

/-! ## A realization's relations and values -/

namespace Real

variable (P : Prog) (R : Real)

/-- Read `i`'s bytes with the write each is read from (`Exec.rf`, per byte). -/
def srcs (i : Nat) : List (Nat × Nat) := (P.fp i).zip (R.rf.getD i [])

/-- The writes read `i` reads from, each once (its readers ask only membership, so a word's bytes from one write give
one, not one per byte: `rfPairs`, `Wit.com`). -/
def rfOf (i : Nat) : List Nat := ((srcs P R i).map (·.2)).eraseDups

def coIdx (l a : Nat) : Nat := (R.co.getD l []).idxOf a

/-- `a` before `b` in coherence order, at a byte both write. -/
def coBefore (a b : Nat) : Bool := match (P.fp a).find? (P.inFp b) with
  | some l => coIdx R l a < coIdx R l b
  | none => false

def rfB (a b : Nat) : Bool := P.reads b && P.writes a && (rfOf P R b).contains a

/-- The pairs `rfB` holds of, built from each read's sources (`rfOf`), not from a test of every pair. -/
def rfPairs : List (Nat × Nat) :=
  P.rng.flatMap fun b => if P.reads b then (rfOf P R b).filterMap fun a =>
    if P.writes a then some (a, b) else none else []

/-- The read a unit's copy copies (`Exec.Dep`). -/
def srcOf (b : Nat) : Option Nat := match P.ev b with
  | .unit _ ⟨_, .copy s⟩ => some s
  | _ => none

/-- The program's part of `Exec.Dep` as pairs: each write of a unit after each of its accesses that writes nothing. -/
def depPairs : List (Nat × Nat) :=
  let reads := succPairs P.n (P.rng.filterMap fun a =>
    if P.writes a then none else (P.G.issueOf a).map (·, a))
  P.rng.flatMap fun b => match P.G.issueOf b with
    | some i => if P.writes b then (reads.getD i []).map (·, b) else []
    | none => []

/-- Each big footprint's (over 32 locations: an operand, a span) position of each location, for `assembleOf`. -/
def fpBig (P : Prog) (src : List (Nat × Nat)) : Std.HashMap Nat (Std.HashMap Nat Nat) :=
  src.foldl (fun m (_, u) =>
    if m.contains u || ((P.fp u).drop 32).isEmpty then m
    else m.insert u ((P.fp u).zipIdx.foldl (fun h (x, j) => h.insertIfNew x j) ({} : Std.HashMap Nat Nat)))
    ({} : Std.HashMap Nat (Std.HashMap Nat Nat))

/-- Location `l`'s position in write `u`'s footprint, from `fpBig`'s table where it has one; the footprint's length
(past its end) computed only where `l` is missing, not at each location as a default argument would be. -/
def lookupPos (P : Prog) (big : Std.HashMap Nat (Std.HashMap Nat Nat)) (u l : Nat) : Nat :=
  match big.get? u with | some h => (match h.get? l with | some j => j | none => (P.fp u).length) | none => (P.fp u).idxOf l

/-- The value that the locations `src` of a footprint, in its order, each with the write it comes from, make
(`Exec.Returns`). Where one of those writes holds an object's state, the value is that state. Otherwise it is the
number they make, each slice at its significance, so below the footprint's total width (`Exec.Returns`' bound), or
`.leftover` where a location holds no number: the number `Exec.Returns` leaves open, approximated (`onLeftover`). An
operand's read (`fill`, a unit's) with some slices given reads all ones at the others, one number `Exec.Returns`
admits. All ones is a NaN in every floating type MMA-Sim reads but the 4- and 6-bit ones, so `Mma.outs` leaves open
exactly the D cells whose row of A, column of B or cell of C reads an open location (D37); a copy keeps its given
slices. -/
def assembleOf (src : List (Nat × Nat)) (wv : Nat → Val) (fill : Bool := false) : Val :=
  match src.find? fun (_, w) => (wv w).obj with
  | some (_, w) => wv w
  | none =>
  let big := fpBig P src
  let parts := src.map fun (l, w) => ((P.space l).bits, (wv w).part (P.space l).bits (lookupPos P big w l))
  if parts.all (·.2.isSome) || fill && parts.any (·.2.isSome) then
    .num (parts.foldr (fun (b, x) acc => x.getD (2 ^ b - 1) + 2 ^ b * acc) 0)
  else .leftover

/-- The program as an execution with the values `vs` read. -/
def withVals (vs : Array Val) : Exec NatIds Nat :=
  { P.G with ev := fun i => (P.ev i).withVal (vs.getD i (.num 0)) }

/-- One round of reading: each read's value from the writes it reads, each write's value the model's (`Exec.wv`) on the
values of the previous round, computed once a round (`wv`: a read of a grant's or an MMA's thousand cells from one
write would otherwise rebuild that write's value at each). -/
def valsStep (vs : Array Val) : Array Val :=
  let G := withVals P vs
  let wv := (P.rng.map (wvOf G)).toArray
  (P.rng.map fun i => if P.reads i && !P.isInit i then
    assembleOf P (srcs P R i) (fun w => wv.getD w (wvOf G w)) (P.isAccess i) else .num 0).toArray

/-- The values the reads read: rounds until none changes. In a realization without a cycle of `dep` (No Thin Air,
decided before any value is read) every chain is shorter than `n`, so `n + 1` rounds reach them. -/
def vals : Array Val := go (P.n + 1) (Array.replicate P.n (.num 0))
where
  go : Nat → Array Val → Array Val
    | 0, vs => vs
    | k + 1, vs => let vs' := valsStep P R vs; if vs' == vs then vs else go k vs'

end Real

/-- A realization with the values its reads read, and the execution it is with them (`Real.withVals`), built once; with
the reads it leaves open (`pend`: none in a candidate; in a partial choice of `cutRuns`, those whose sources or value
the choice does not fix), which head no synchronization and are held to no exit condition or source yet. -/
structure Wit where
  R : Real
  vs : Array Val
  G : Exec NatIds Nat
  pend : Array Bool := #[]

namespace Wit

variable (P : Prog) (W : Wit)

def rval (i : Nat) : Val := W.vs.getD i (.num 0)

/-- Read `i` is left open (`pend`). -/
def leftOpen (i : Nat) : Bool := W.pend.getD i false

def srcs (i : Nat) : List (Nat × Nat) := Real.srcs P W.R i
def rfOf (i : Nat) : List Nat := Real.rfOf P W.R i
def coBefore (a b : Nat) : Bool := Real.coBefore P W.R a b
def rfB (a b : Nat) : Bool := Real.rfB P W.R a b

/-- The value a write writes (`Exec.wv`, `wvOf`). -/
def wval (w : Nat) : Val := wvOf W.G w

/-- `Exec.RelPattern`. -/
def relSide (x w : Nat) : Bool :=
  P.G.rel x && (x == w || P.G.strong w &&
    (P.po x w && (!P.writes x || P.sameFp x w && P.via x == P.via w) ||
      !P.writes x && P.issuedAfter x w && (P.G.issueOf w).bind P.G.asyncOp != some .cpArrive))

instance {I : Ids} {E : Type} (G : Exec I E) (r : E) : Decidable (G.HeadsAcquire r) := by
  unfold Exec.HeadsAcquire; infer_instance

/-- Open reads do not head a pattern in the search. -/
def heads (r : Nat) : Bool :=
  !leftOpen W r && decide (W.G.HeadsAcquire r)

def look (t : Array (Array Bool)) (x y : Nat) : Bool := (t.getD x #[]).getD y false

end Wit

/-! ## Causality on numbered events

`Exec.Carries`, `Along`, `BaseCause`, `ProxyFence`, `Surfaces`, `ProxyPreserved`, `MadeVisible`, `MbarInitSignal` and
`Cause`, over numbered events. -/

/-- The relations of one realization, computed once: observation order (`O`), execution precedence (`T`), base causality
`Rc` (`Exec.BaseCause`) and the causality table `C`. -/
structure Facts where
  O : List (Option (List Nat))
  T : List (Option (List Nat))
  Rc : Array (Array Bool)
  C : Array (Array Bool)
  /-- Whether steps that carry every operation lead some event back to itself (`Exec.BaseAcyclic`). -/
  cyc : Bool := false


namespace Prog

variable (P : Prog)

/-- An issue before its unit's access (`Exec.Carries`' fourth line). -/
def issB (i a : Nat) : Bool := !P.G.obj a && P.G.issueOf a == some i

/-- `Exec.CausalPo`. -/
def poTc (u v : Nat) : Bool :=
  P.po u v && !P.G.allocator u && (P.G.tcgen05 u == P.G.tcgen05 v || P.G.tcBeforeFence u || P.G.tcAfterFence v ||
    P.G.allocator v)

def isBulk (x : Nat) : Bool := ((P.iss x).map AsyncOp.bulk).getD false

/-- A `.read` wait, a completion of the copy's map read alone (`Exec.Surfaces`). -/
def isReadWait (f : Nat) : Bool := P.ev f matches .own _ _ _ (.asyncWait (.groupRead _))

def isAliasFence (f : Nat) : Bool := P.isStart f || P.ev f matches .own _ _ _ (.fence .aliased)

def isFresh (x : Nat) : Bool := match P.ev x with
  | .own _ _ _ (.acc ⟨_, .fresh _⟩) => true
  | _ => false

/-- A fence whose synchronization orders only some operations (`Exec.Restricts`). -/
def restricted (f : Nat) : Bool := match P.ev f with
  | .own _ _ _ (.fence (.restricted _)) => true
  | _ => false

/-- `Exec.Restricts`. -/
def restricts (f x : Nat) : Bool := match P.ev f with
  | .own _ _ _ (.fence (.restricted .mbarInit)) => P.isFresh x && P.po x f
  | .own _ _ _ (.fence (.restricted (.sharedCta _))) =>
    P.mem x && (P.fp x).all fun l => P.space l == .shared && P.owner l == P.cta f
  | .own _ _ _ (.fence (.restricted (.sharedCluster _))) =>
    P.mem x && (P.fp x).all fun l => P.space l == .shared && P.G.clu (P.owner l) == P.G.cluOf f
  | _ => true

/-- `Exec.ProxyFence`. -/
def proxyFence (q f a : Nat) : Bool :=
  (P.cta f == P.cta a || P.cta f == P.G.originCta a) && match P.ev q, P.ev f with
  | .own _ _ _ (.fence (.proxy _)), .own _ _ _ (.fence (.proxy w)) =>
    q == f && P.proxy a == .async && (P.fp a).all fun l => match w with
      | .generic => true
      | .sp s => P.space l == s && (s != .shared || P.owner l == P.cta f)
      | .cluster => P.space l == .shared
  | .own _ _ _ (.fence (.restricted (.sharedCta true))), .own _ _ _ (.fence (.restricted (.sharedCluster true))) =>
    P.proxy a == .async && P.restricts q a
  | .own _ _ _ (.fence (.tmapRelease b)), .own _ _ _ (.fence (.tmapAcquire m)) =>
    P.dev q == P.dev f && b.all (· == m) && match P.G.operand? a with
      | some (.map m') => m' == m
      | _ => false
  | .own _ _ _ (.asyncWait .start), .own _ _ _ (.asyncWait .start) => q == f && P.proxy a != .tensormap
  | _, _ => false

/-- A fence that orders across proxies, alone or as a half of a pair, or a launch's start (`Exec.ProxyFence`). -/
def isPfence (f : Nat) : Bool := P.isStart f || match P.ev f with
  | .own _ _ _ (.fence (.proxy _)) | .own _ _ _ (.fence (.tmapRelease _)) | .own _ _ _ (.fence (.tmapAcquire _))
  | .own _ _ _ (.fence (.restricted (.sharedCta true))) | .own _ _ _ (.fence (.restricted (.sharedCluster true))) => true
  | _ => false

/-- Every event's closure under the successors `t` (`closureT`). -/
def closuresOf (t : Array (List Nat)) : List (Option (List Nat)) := P.rng.map (closureT P.n t)

/-- The relations of the program that read no realization, tabled once. -/
structure Tabs where
  reps : Array (List Nat)
  fences : List Nat
  /-- The successors under what waits for what (`waitsFor`), and under the steps of `Exec.Carries` that read no realization and carry every
  event: program order, a pipelined pair, an issue before its unit's access. -/
  waitsS : Array (List Nat) := #[]
  statS : Array (List Nat) := #[]
  /-- Each write's release side (`Wit.relSide`), and each read's possible acquire side (`Exec.AcqPattern` but whether
  the read heads), each with whether it must head too (`Wit.swPairs`). -/
  rels : Array (List Nat) := #[]
  acqs : Array (List (Nat × Bool)) := #[]
  /-- Where each event that is not generic may surface in the generic proxy: its proxy fences, the starts of
  launches (an `ld.global.nc`: what waits for its launch) and its bulk completions (`Exec.Surfaces`). -/
  surf : Array (List Nat) := #[]
  /-- Each event's proxy fences (`Exec.ProxyFence`). -/
  pfences : Array (List (Nat × Nat)) := #[]
  /-- Each event's restricted fences whose class holds it (`Exec.Restricts`). -/
  rfences : Array (List Nat) := #[]
  /-- The maximal sets of a location's accesses pairwise atomic with each other, each once (`Wit.axScPerLoc`). -/
  scSets : List (List Nat) := []

/-- The accesses of location `l`. -/
def accesses (l : Nat) : List Nat := P.accs[l]?.getD (P.rng.filter fun i => P.mem i && P.inFp i l && !P.isInit i)

/-- Bron–Kerbosch: the sets of pairwise `adj`-related events (`adj` symmetric) that hold `R`, add members of `vs`
only, and that no member of `vs` or `X` extends, each once, with its added members in `vs`' order. It is called with
every member of `vs` and `X` related to every member of `R`, which each call keeps. A branch where some member of `X` is
related to every member of `vs` gives none, since that member extends every set the branch would give; so a set of
pairwise related events gives one branch, not `2 ^ n`. -/
def maxCliques (adj : Nat → Nat → Bool) : List Nat → List Nat → List Nat → List (List Nat)
  | R, [], X => if X.isEmpty then [R] else []
  | R, v :: vs, X =>
    if X.any fun x => (v :: vs).all (adj x) then [] else
    maxCliques adj (R ++ [v]) (vs.filter (adj v)) (X.filter (adj v)) ++ maxCliques adj R vs (v :: X)
termination_by _ vs _ => vs.length
decreasing_by
  all_goals simp_wf
  · have := List.length_filter_le (adj v) vs; omega

def row (f : Nat → Bool) : Array Bool := (P.rng.map f).toArray

def tabs : Tabs :=
  let stat := P.rng.map fun u => P.rng.filter fun v => P.poTc u v || P.pipe u v || P.issB u v || P.starts u v
  let reps := (P.rng.map fun a => P.rng.filter (P.rep a)).toArray
  let fences := P.rng.filter P.isPfence
  let waits := let wd := P.row P.waited; let ef := P.row P.effect
    (P.rng.map fun a => P.row fun b => P.waitsVia (wd.getD a false) (ef.getD b false) a b).toArray
  let succ := fun (t : Array (Array Bool)) => t.map fun r => P.rng.filter (r.getD · false)
  { reps, fences, statS := stat.toArray, waitsS := succ waits,
    rels := (P.rng.map fun w => if P.writes w then P.rng.filter (Wit.relSide P · w) else []).toArray,
    acqs := (P.rng.map fun r => if !P.reads r then [] else
      (P.rng.filter fun y => P.G.acq y && (r == y || P.G.strong r && P.po r y && (!P.reads y || P.sameFp y r && P.via y == P.via r))).map
        fun y => (y, r != y && P.reads y)).toArray,
    surf := (P.rng.map fun x => if P.proxy x == .generic then [] else
      fences.filter (fun f => P.proxyFence f f x) ++ P.rng.filter (if P.proxy x == .texture then P.afterGrid x else P.isStart) ++
      if P.isBulk x then (reps.getD x []).filter (P.proxy x == .tensormap || !P.isReadWait ·) else []).toArray,
    pfences := (P.rng.map fun y => if P.proxy y == .generic then [] else fences.flatMap fun q =>
      (fences.filter (P.proxyFence q · y)).map (q, ·)).toArray,
    rfences := let rf := P.rng.filter P.restricted
      (P.rng.map fun x => rf.filter (P.restricts · x)).toArray,
    scSets := ((List.range P.locs).flatMap fun l =>
      maxCliques (fun a b => P.atomicWith a b && P.atomicWith b a) [] (P.accesses l) []).eraseDups }

end Prog

namespace Real

variable (P : Prog) (R : Real)

/-- `Exec.Before` from each event: the closure of what waits for what (`Tabs.waitsS`) and of `Exec.Dep`, the program's
pairs (`depPairs`) and the reads-from pairs (`rfPairs`). -/
def times (S : Prog.Tabs) : List (Option (List Nat)) :=
  P.closuresOf (succUnion S.waitsS (succPairs P.n (depPairs P ++ rfPairs P R)))

/-- `Exec.NoThinAir`: no event precedes itself. -/
def ntaB (S : Prog.Tabs) : Bool :=
  let cs := (times P R S).toArray
  P.rng.all fun x => !inClosure (cs.getD x none) x

end Real

namespace Wit

variable (P : Prog) (W : Wit)

/-- `Exec.TcSync`'s pairs, read off observation `O`: from a before-fence `u`, itself a write or before one, through a wait
`wt` (a blocking read, not left open: `heads`) that observes the write, to an after-fence after it. -/
def tcPairs (wt : Nat → Bool) (O : Array (Option (List Nat))) : List (Nat × Nat) :=
  let fs := P.rng.filter P.G.tcAfterFence
  if fs.isEmpty then [] else (P.rng.filter P.G.tcBeforeFence).flatMap fun u =>
    let rs := ((u :: P.rng.filter (P.po u)).flatMap fun w => (O.getD w none).getD []).filter wt
    (fs.filter fun f => rs.any (P.po · f)).map (u, ·)

/-- What the events `xs` reach in zero or more steps of the successors `t`. -/
def reachFrom (t : Array (List Nat)) (xs : List Nat) : Array Bool :=
  let mem := markAll (Array.replicate P.n false) xs
  match satF (t.getD · []) (P.n + 1) xs xs mem with
  | some ys => markAll mem ys
  | none => mem

/-- `Exec.Joins`: the events that perform grant `x`'s paired allocation with its thread, each observing (`ms`, `rfOf`) a
later write of `x`'s own step. -/
def joins (x : Nat) : List Nat :=
  if (P.G.upd? x).any (· matches .alloc ..) then
    let cs := P.rng.filter fun c => (rfOf P W c).any fun w =>
      P.ms w c && P.sameTh x w && P.recOf x == P.recOf w && P.stage x < P.stage w
    P.rng.filter fun s => cs.any (P.po · s)
  else []

/-- The causality tables (`Exec.BaseCause`, `ProxyPreserved`, `MbarInitSignal`, `Cause`) and whether base causality has a cycle
(`Exec.BaseAcyclic`), from the synchronization pairs `ps`, `tcgen05`'s `ts` (`tcPairs`), observation `O` and each grant's
joins `jn` (`joins`). A step of `Exec.Carries` carries every event (`plain`), or some: a synchronization with a restricted
end (`special`) its class, `tcgen05`'s a Tensor Memory access. Events that take none of these share one closure of `plain`
(`Br`); the others' steps are tabled once for each kind (`kind`). With each kind's steps goes where a path that carries it
enters each `y`'s proxy (`into`): the first halves of `y`'s fences (`Tabs.pfences`) that so reach the second, and that
one `y`. -/
def causeTabs (S : Prog.Tabs) (ps ts : List (Nat × Nat)) (O : List (Option (List Nat)))
    (jn : Nat → List Nat) : Array (Array Bool) × Array (Array Bool) × Bool :=
  let n := P.n
  let none' : Array Bool := Array.replicate n false
  let row : (Nat → Bool) → Array Bool := fun f => (Array.range n).map f
  let orA : Array Bool → Array Bool → Array Bool := fun a b => row fun i => a.getD i false || b.getD i false
  let O := O.toArray
  let special := ps.filter fun (u, v) => P.restricted u || P.restricted v
  let plain := if ps.isEmpty then S.statS else
    succUnion S.statS (succPairs n (ps.filter fun (u, v) => !P.restricted u && !P.restricted v))
  let kind : Nat → List Nat × Bool := fun x =>
    (if special.isEmpty then [] else S.rfences.getD x [], !ts.isEmpty && (P.fp x).any fun l => P.space l == .tmem)
  let into : (Nat → Array Bool) → Array (List Nat) := fun reach =>
    let R : Array (Array Bool) := if S.pfences.all (·.isEmpty) then #[] else
      (P.rng.map fun f => if S.fences.contains f then reach f else #[]).toArray
    (P.rng.map fun y => ((S.pfences.getD y []).filter fun (q, g) => look R q g && look R g y).map (·.1)).toArray
  let steps : List ((List Nat × Bool) × Array (List Nat) × Array (List Nat)) :=
    (P.rng.map kind).eraseDups.filterMap fun (fs, tm) =>
    let on : Nat → Bool := fun f => !P.restricted f || fs.contains f
    let more := special.filter (fun (u, v) => on u && on v) ++ if tm then ts else []
    if more.isEmpty then none else
      let t := succUnion plain (succPairs n more)
      some ((fs, tm), t, into fun f => reachFrom P t [f])
  let own : Array (Option (Array (List Nat) × Array (List Nat))) := (P.rng.map fun x => (steps.find? (·.1 == kind x)).map (·.2)).toArray
  let Br : Array (Array Bool) := (P.rng.map fun s => reachFrom P plain [s]).toArray
  let plainIn := into fun f => Br.getD f #[]
  -- What `ss` reach by steps that carry `x`, themselves included (`Exec.Along`).
  let path : Nat → List Nat → Array Bool := fun x ss => match own.getD x none with
    | some (t, _) => reachFrom P t ss
    | none => match ss with
      | [s] => Br.getD s none'
      | _ => ss.foldl (fun a s => orA a (Br.getD s none')) none'
  let gw := P.rng.filter fun w => P.isStart w || P.isGridWait w
  let Rc : Array (Array Bool) := (P.rng.map fun x => path x
    (x :: S.reps.getD x [] ++ jn x ++ gw.filter (P.afterGrid x) ++ if P.G.allocator x then P.rng.filter (P.po x) else [])).toArray
  let px : Array (Proxy × Nat) := (P.rng.map fun x => (P.proxy x, P.cta x)).toArray
  let pr : Nat → Proxy := fun x => match px[x]? with
    | some p => p.1
    | none => P.proxy x
  let ct : Nat → Nat := fun x => match px[x]? with
    | some p => p.2
    | none => P.cta x
  -- Where `x` is ordered as a generic access is (`Exec.Surfaces`): all it reaches, or what it reaches from its `surf`;
  -- at another address, what it then reaches from an alias fence (`Exec.Across`).
  let af := P.rng.filter P.isAliasFence
  let Pp : Array (Array Bool) := (P.rng.map fun x =>
    let a := Rc.getD x none'
    let up := if pr x == .generic then a else
      match (S.surf.getD x []).filter (a.getD · false) with
      | [] => none'
      | fs => path x fs
    let al := match af.filter (up.getD · false) with
      | [] => none'
      | fs => path x fs
    let ins := match own.getD x none with
      | some (_, i) => i
      | none => plainIn
    row fun y =>
      let goes := fun z => P.via x == P.via y && up.getD z false || al.getD z false
      x != y && (a.getD y false && pr x == pr y && ct x == ct y && P.via x == P.via y ||
      if pr y == .generic then goes y else (ins.getD y []).any goes)).toArray
  let la : Nat → Nat := fun e => P.host.launch (P.G.cluOf e)
  let C : Array (Array Bool) := (P.rng.map fun x =>
    let a := ((O.getD x none).getD []).foldl (fun a z => orA a (Pp.getD z #[])) (Pp.getD x #[])
    let a := (gw.filter (P.afterGrid x)).foldl (fun a w => let r := path x [w]
      orA a (row fun y => r.getD y false && !([.tensormap, .texture].contains (pr y)) && la w == la y)) a   -- `Exec.MadeVisible`
    if !P.isFresh x then a else row fun y => a.getD y false ||
    (P.G.obj y && match P.G.issueOf y with
      | some i => look Rc x i
      | none => false)).toArray
  -- `plain`'s steps are those that carry every operation: a restricted fence is none of its own class, and an after-fence
  -- accesses no Tensor Memory.
  (Rc, C, P.rng.any fun x => (plain.getD x []).any (look Br · x))

/-- `Exec.Obs` from each event, from its closures under `hop` (`H`) and `hist` (`A`, which contains `H`'s): each step
of its history reached by hops or morally strong with it. -/
def obsSets (H A : List (Option (List Nat))) : List (Option (List Nat)) :=
  let H := H.toArray
  A.zipIdx.map fun (a, w) => a.map (·.filter fun r => inClosure (H.getD w none) r || P.ms w r)

/-- The synchronization pairs (`Exec.Sync`) from the observation sets `O`: the Fence-SC order's (a `fence.sc`
before another in it), then the patterns', each write's release side and each read's acquire side read off
the program's tables (`Tabs.rels`, `Tabs.acqs`: `relSide`, and `Exec.AcqPattern` but whether its reads head). -/
def swPairs (S : Prog.Tabs) (O : List (Option (List Nat))) : List (Nat × Nat) :=
  (W.R.sc.zipIdx.flatMap fun (x, i) => ((W.R.sc.drop (i + 1)).filter fun y => P.ms x y && x != y).map (x, ·)) ++
  P.rng.flatMap fun w =>
    if !P.writes w then [] else
    let rs := ((O.getD w none).getD []).filter fun r => P.reads r && heads W r
    (S.rels.getD w []).flatMap fun x => rs.flatMap fun r =>
      ((S.acqs.getD r []).filter fun (y, h) => (!h || heads W y) && P.ms x y && x != y).map (x, ·.1)

/-- The facts, with execution precedence `T` (`Real.times`) given. -/
def facts (S : Prog.Tabs) (T : List (Option (List Nat))) : Facts :=
  let rp := (Real.rfPairs P W.R).filter fun (_, r) => (Real.rfOf P W.R r).length == 1   -- `Exec.ReadsFrom`
  let O := obsSets P (P.closuresOf (succPairs P.n (rp.filter fun (a, b) => P.ms a b)))
    (P.closuresOf (succPairs P.n (rp.filter fun (a, b) => P.atomicWith a b)))
  let ts := tcPairs P (fun r => P.G.blocks r && !leftOpen W r) O.toArray
  let (Rc, C, cyc) := causeTabs P S (swPairs P W S O) ts O (joins P W)
  { O, T, Rc, C, cyc }

variable (F : Facts)

def reachB (x y : Nat) : Bool := look F.Rc x y
def before (x y : Nat) : Bool := inClosure (F.T.getD x none) y
def cause (x y : Nat) : Bool := look F.C x y

/-- `Exec.BaseAcyclic`: no event comes back to itself by steps that carry every operation. -/
def axOrder : Bool := !F.cyc

/-- Each location's coherence positions (`Real.coIdx`), tabled once for a realization's judgment. -/
def coPos : Array (Std.HashMap Nat Nat) :=
  ((List.range P.locs).map fun l => (W.R.co.getD l []).zipIdx.foldl (fun m (a, i) => m.insertIfNew a i) {}).toArray

/-- `coBefore` read off the table `pos` (`coPos`; `Real.coIdx` where it has no row). -/
def coBeforeT (pos : Array (Std.HashMap Nat Nat)) (a b : Nat) : Bool := match (P.fp a).find? (P.inFp b) with
  | some l =>
    let ix := fun x => match pos[l]? with
      | some m => (m.get? x).getD (W.R.co.getD l []).length
      | none => Real.coIdx W.R l x
    ix a < ix b
  | none => false

/-- `Exec.RmwAfterSource`, and no write atomic with a read-modify-write between its source and it, which `Exec.ScPerLoc`
gives (S:7431–7436, `Exec.Admitted.atomic`). -/
def axAtomicity : Bool :=
  let pos := coPos P W
  P.rng.all fun r => !(P.reads r && P.writes r) || (srcs P W r).all fun (l, w) =>
    coBeforeT P W pos w r && (P.writesTo l).all fun w' =>
      !(coBeforeT P W pos w w' && coBeforeT P W pos w' r) || !P.atomicWith w' r

/-- Single-copy atomicity, which `Exec.ScPerLoc` gives (S:7421–7427, `Exec.Admitted.atomic`). -/
def axSingleCopy : Bool :=
  P.rng.all fun r => !P.reads r || (srcs P W r).all fun (_, w) =>
    !P.atomicWith r w || (srcs P W r).all fun (_, w') => !coBefore P W w' w

def com (a b : Nat) : Bool :=
  rfB P W a b || (P.writes a && P.writes b && coBefore P W a b) ||
  (P.reads a && P.writes b && a != b && (srcs P W a).any fun (l, w) => P.inFp b l && coBefore P W w b)

/-- `Exec.CohCause`, with the sources' well-formedness (`WF.rf_wf`, `WF.rf_total`); an open read's well-formedness is not asked (`leftOpen`). -/
def axCohCause : Bool :=
  (P.rng.all fun r => !P.reads r || leftOpen W r ||
    (srcs P W r).length == (P.fp r).length && (srcs P W r).all fun (l, w) => P.writes w && P.inFp w l) &&
  P.rng.all fun a => P.rng.all fun b => !cause F b a || !com P W a b

/-- `Exec.ScPerLoc`: no set of a location's accesses pairwise atomic with each other (`atomicWith`) has a cycle of
program order and communication within it. It suffices to search one location at a time (`Exec.ScPerLoc`). Initial
writes have no incoming edge. A weak unit access that is no object's step is atomic with nothing, and no singleton can
cycle (strict program order, strict coherence and no self-read by No Thin Air). Only the sets no access extends are
judged: the maximal such sets (`maxCliques` from `R = X = []` over `accesses`, which filters `List.range` and so has
no duplicates), found once per program, each once over all locations (`Tabs.scSets`; `com` reads no location, so a set
two locations give is judged alike). That this suffices is argued, not proved. A set's judgment reads only its
members. The relation within a set is contained in the one within any larger set, and `TransGen` (`closureB_spec`)
only grows with its relation, so a cycle within a set is one within every larger set. Adding accesses while one
extends the set ends at such a set no access extends, which `maxCliques` gives: each branch adds the next candidate
`v` or moves it to `X`, and a set is given at a leaf with no candidate left and none in `X` related to all of it, so
exactly when no access extends it. A set's successors are tabled from its members alone: the set ascends (`maxCliques`
keeps `accesses`' order), so its table is `succTab` of the relation within it, and its closures are `closureB`'s
(`closureT_succTab`). -/
def axScPerLoc (S : Prog.Tabs) : Bool :=
  S.scSets.all fun C =>
    match C with
    | [] => true
    | [x] => !(P.po x x || com P W x x)
    | _ =>
      let t := C.foldl (fun t a => t.set! a (C.filter fun b => P.po a b || com P W a b)) (Array.replicate P.n [])
      C.all fun x => !inClosure (closureT P.n t x) x

/-- `Exec.originCta`. -/
def origin (y : Nat) : Nat := match P.G.issueOf y with
  | some i => P.cta i
  | none => P.cta y

/-- `Exec.WaitsSatisfied`, on the values read: every blocking read's value meets its exit condition (`answersOf`), and
every launch it waits for has ended where a thread starts or runs a `griddepcontrol.wait`, or has let the thread start
(`Exec.GridsEnded`). -/
def needOk : Bool := (P.blockers.all fun b => leftOpen W b || answersOf W.G b) &&
  P.rng.all fun w => !P.unended (P.waitsForTh w) &&
    (!P.isStart w || (P.th? w).all fun t' => (List.range P.ctas.size).all fun t => !P.inFlight t t' || P.letsGo t)

def admitted (S : Prog.Tabs) : Bool :=
  axCohCause P W F && axOrder F && axAtomicity P W && axScPerLoc P W S && axSingleCopy P W

/-! ### Faults -/

/-- `Exec.InLifetime`. -/
def withinCta (c y : Nat) : Bool :=
  (P.rng.any fun o => P.isThread o && P.cta o == c && (reachB F o y || before F o y)) &&
  (P.rng.any fun e => P.isExit e && P.cta e == c && (reachB F y e || before F y e))

/-- `Exec.Remote`. -/
def remote (y l : Nat) : Bool :=
  P.mem y && P.inFp y l && (P.shared.contains l || P.tmem.contains l) && origin P y != P.owner l

/-- `Exec.CancelIn`. -/
def cancelIn (y l : Nat) : Bool := P.inFp y l && match P.iss y with | some (.tryCancel _) => true | _ => false

/-- `Exec.OutsideLifetime`. -/
def lifetime : Bool :=
  P.rng.any fun y => (P.fp y).any fun l => (remote P y l || cancelIn P y l) && !withinCta P F (P.owner l) y

/-- `Exec.ReadsLeftover`; also a read of what a data update wrote on leftover contents, which the checker holds as
`.leftover` (`onLeftover`): an over-report, in a program whose update read leftover contents of the same space. -/
def leftover (i : Nat) : Bool :=
  P.reads i && !P.G.obj i && (srcs P W i).any fun (l, w) => (P.space l matches .local | .tmem) && wval W w == .leftover

/-- `Exec.SameWrite`. A unit's read holds leftover slices as all ones (`Real.assembleOf`), so two copies of them agree
here, where some execution reads two numbers and the copies race: the search leaves such a verdict open
(`Prog.sameOpen`). -/
def sameWrite (a b : Nat) : Bool :=
  P.writes a && !P.reads a && P.writes b && !P.reads b && P.fp a == P.fp b && wval W a == wval W b &&
    (wval W a matches .num _)

/-- `Exec.Race`, with `ok` in place of `Exec.SameWrite`: two writes it excuses do not race. -/
def raceUnless (ok : Nat → Nat → Bool) : Bool :=
  P.rng.any fun a => P.writes a && !P.isInit a && P.rng.any fun b =>
    P.mem b && !P.isInit b && P.overlap a b && (!P.sameUnit a b || (P.G.operand? b).any (· != .acc)) && !P.atomicWith a b &&
    !cause F a b && !cause F b a && !ok a b

/-- `Exec.Race`. -/
def race : Bool := raceUnless P F (sameWrite P W)

/-- `Exec.mbUpdate`. -/
def mbUpdate (a : Nat) : Bool := match P.G.upd? a with
  | some (.mb ..) | some .mbInc => true
  | _ => false

/-- `Exec.UnwaitedPhase`, on the values read. -/
def window : Bool :=
  P.rng.any fun a => mbUpdate P a &&
    let v := rval W a
    v.phase ≥ 1 && !(P.rng.any fun w => (W.G.acc? w).any (fun x => x.2.query && x.2.answers) && P.sameFp w a &&
      (rval W w).phase == v.phase && (reachB F w a || before F w a) &&
      !(P.rng.any fun s => rfB P W s w && P.rng.any fun f => P.writes f && !P.reads f && coBefore P W s f &&
        coBefore P W f a))

/-- `Exec.Invalid`, on the values read (a data code on leftover contents defined, `onLeftover`). -/
def invalid : Bool :=
  (P.rng.any fun e => match W.G.acc? e with
    | some ⟨_, a⟩ => !a.defined && !onLeftover a
    | none => false) ||
  (P.rng.any fun w => P.rng.any fun w' => P.writes w && P.writes w' && coBefore P W w w' &&
    !(P.rng.any fun x => P.writes x && coBefore P W w x && coBefore P W x w') && (wval W w).obj && !P.reads w') ||
  (P.rng.any fun e => P.G.strong e && (P.fp e).any (P.space · == .local))

/-- Whether the value write `w` stores is still open: leftover contents, or an update whose result on them is not
fixed to one number (`updVal`, `wvOf`); a copy's slices are `freeAt`'s. -/
def freeW (w : Nat) : Bool := wval W w == .leftover

/-- Whether write `w`'s slice at location `l` is free, held as any value. A copy's slice (`srcOf`) is free where a
location its read reads under that slice's bits holds a free slice, since a copy keeps the slices it was given
(`assembleOf`, `Exec.Returns`: only its cells read from leftover contents are open). Any other write's slice is free
where its value is open (`freeW`), or, for an update, where its read takes a free slice and its result on leftover
contents is no one number (`updVal`). This over-reports where the read's given slices fix some of the update's result,
or its operation reaches only some values (`and`, `min`, `inc`, as on leftover contents themselves). The read's
locations are of one width. -/
def freeAt : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, w, l => match Real.srcOf P w with
    | some r =>
      let b := (P.space l).bits
      let j := (P.fp w).idxOf l
      let ss := (srcs P W r).toArray
      let b' := ((P.fp r).head?.map fun l' => (P.space l').bits).getD 8
      (List.range ((b * (j + 1) - 1) / b' + 1 - b * j / b')).any fun d =>
        match ss[b * j / b' + d]? with
        | some (l', w') => freeAt fuel w' l'
        | none => false
    | none => freeW W w || ((P.G.upd? w).any fun u => updVal u .leftover == .leftover) &&
        -- a copy's slices one by one, any other write once (its slices are free together)
        let ss := srcs P W w
        (ss.filter fun (l', w') => (Real.srcOf P w').isSome || ss.find? (·.2 == w') == some (l', w')).any
          fun (l', w') => freeAt fuel w' l'

/-- Whether the value `val` locations `src` make, each with the write it comes from, is open: a location has none
(`.leftover`, `Real.assembleOf`) or holds a free slice (`freeAt`). -/
def freeOf (src : List (Nat × Nat)) (val : Val) : Bool := val == .leftover || src.any fun (l, w) => freeAt P W P.n w l

/-- Whether number `v` fits `src`'s width and agrees with every location `src` reads from a number, each at its
significance, but for the bits `ws` calls open in its write's value: a location from leftover contents or from a free
slice of a write (`freeAt`) is any value of its width (`Exec.Returns`, `Step.Loaded`). -/
def meets (src : List (Nat × Nat)) (v : Nat) (ws : Array Nat := #[]) : Bool :=
  let big := Real.fpBig P src
  v < 2 ^ (src.map fun (l, _) => (P.space l).bits).sum &&
    src.zipIdx.all fun ((l, w), k) =>
      let b := (P.space l).bits
      let part := fun (x : Val) => x.part b (Real.lookupPos P big w l)
      freeAt P W P.n w l || (part (wval W w)).all fun x =>
        let off := x ^^^ bits v (b * k) b
        off &&& (part (.num (ws.getD w 0))).getD 0 == off

/-- Some read could mix bytes of two sources into a value neither gives. Ordinary enumeration (`rfOpts`) gives bytes
with the same writers one source, and the retry (`tearCandidates`) tries only bounded contiguous splits. For each group
of a read's bytes with the same writers, this test looks for two of their sources (a writer, or the initial write,
`none`), one not single-copy atomic with the read (`Exec.ScPerLoc`), that differ or are unknown at two of those
bytes; sources differing at one byte mix only into one of them. Argued: a write ordered with the read leaves it all its
bytes or none; otherwise the two race. -/
def tears : Bool :=
  let wr : Nat → List Nat := fun l => (P.writesTo l).filter (!P.isInit ·)
  P.rng.any fun i => P.reads i && !P.isInit i && ((P.fp i).map wr).eraseDups.any fun g =>
    let ls := (P.fp i).filter (wr · == g)
    let big := Real.fpBig P ((ls.head?.map fun l => g.map (l, ·)).getD [])
    let partOf : Option Nat → Nat → Option Nat := fun s l =>
      let b := (P.space l).bits
      match s with
      | some w => (wval W w).part b (Real.lookupPos P big w l)
      | none => (wval W l).part b 0
    let ss := none :: g.map some
    ls.length > 1 && ss.any fun s => ss.any fun s' => (s'.any fun w => w != i && !P.atomicWith i w) &&
      (ls.filter fun l => (partOf s l).isNone || partOf s l != partOf s' l).length > 1

/-- `Exec.Leak`, on the values read: an object's coherence-last state is held (`Val.owed`). -/
def leak : Bool :=
  P.rng.any fun w => (wval W w).owed && !(P.rng.any fun w' => coBefore P W w w')

/-- `Exec.RetryCancel`. -/
def retryCancel : Bool :=
  P.rng.any fun w => !P.reads w && match P.G.issueOf w with
    | some i₁ => match P.ev i₁ with
      | .own t₁ q₁ _ (.issue (.tryCancel r₁)) => P.answer r₁ == some none &&
        P.rng.any fun rd => P.isThread rd && rfB P W w rd &&
          P.rng.any fun i₂ => match P.ev i₂ with
            | .own t₂ q₂ _ (.issue (.tryCancel _)) =>
              (t₁ != t₂ || q₁ != q₂) && P.cta rd == P.cta i₂ && !(reachB F i₂ rd || before F i₂ rd)
            | _ => false
      | _ => false
    | none => false

def faults : List String :=
  (if race P W F then ["race"] else []) ++ (if lifetime P F then ["lifetime"] else []) ++
  (if window P W F then ["window"] else []) ++ (if invalid P W then ["invalid"] else []) ++
  (if P.rng.any (leftover P W) then ["leftover"] else []) ++
  (if leak P W then ["leak"] else []) ++ (if retryCancel P W F then ["try_cancel"] else [])

end Wit

/-! ## Candidates, outcomes and progress -/

/-- An outcome condition: read `i` reads value `v` (a free value reads any); the coherence-last writes of bytes `ls`
(in significance order) give value `v`. -/
inductive Out
  | rd (i v : Nat)
  | fin (ls : List Nat) (v : Nat)

/-- The value an outcome condition asks for. -/
def Out.val : Out → Nat
  | .rd _ v | .fin _ v => v

namespace Prog

variable (P : Prog)

def writersOf (l : Nat) : List Nat := (P.writesTo l).filter fun w => !P.isInit w

def keys : List (List Nat) := ((List.range P.locs).map P.writersOf).eraseDups.filter (!·.isEmpty)

/-- The keys' orders `ps` (each its writers' order at the locations of that key) make one coherence order (`WF`): their
pairs, closed under `co_trans` (a chain `a, b, c` whose ends share a key gives `a` before `c`), order no writer before
itself and no two both ways (`co_irrefl`). So two keys sharing two writers order them alike, and writers whose keys
overlap only pairwise, as three MMAs' masked rows can, form no cycle; writers whose chain's ends share no key stay free,
as `co_trans` leaves them. Each round adds the chains of the last, so the rounds stop within the pairs' number. Pairs
without a cycle (`acyclic`: some writer has no earlier one, removed until none is left) close to no contradiction, so
the rounds stop there too. -/
def coConsistent (ps : List (List Nat)) : Bool :=
  let share (a c : Nat) := ps.any fun p => p.contains a && p.contains c
  let rec acyclic : Nat → List (Nat × Nat) → Bool
    | 0, r => r.isEmpty
    | n + 1, r => r.isEmpty || let r' := r.filter fun (a, _) => r.any (·.2 == a); r'.length < r.length && acyclic n r'
  let rec close : Nat → List (Nat × Nat) → Bool
    | 0, _ => true
    | n + 1, r => r.all (fun (a, b) => a != b && !r.contains (b, a)) && (acyclic r.length r ||
      let new := (r.flatMap fun (a, b) => r.filterMap fun (b', c) =>
        if b == b' && !r.contains (a, c) && share a c then some (a, c) else none).eraseDups
      new.isEmpty || close n (r ++ new))
  close ((ps.map List.length).sum ^ 2) (ps.flatMap fun p => p.zipIdx.flatMap fun (a, i) => (p.drop (i + 1)).map (a, ·)).eraseDups

/-- Each location with the index of its writers among `keys`. -/
def coSlots : List (Nat × Option Nat) :=
  let keys := P.keys.zipIdx.foldl (fun m (ws, j) => m.insert ws j) ({} : Std.HashMap (List Nat) Nat)
  (List.range P.locs).map fun l => (l, keys.get? (P.writersOf l))

/-- The coherence orders `ps` (one order of each key's writers) give each location, by its slot. -/
def coOf (slots : List (Nat × Option Nat)) (ps : List (List Nat)) : List (List Nat) :=
  slots.map fun (l, k) => l :: (k.bind (ps[·]?)).getD []

/-- An order of writers keeps `K`: no writer comes after one it is `K`-related to. -/
def keeps (K : Nat → Nat → Bool) (p : List Nat) : Bool :=
  p.zipIdx.all fun (b, j) => (p.drop (j + 1)).all fun a => !K a b

/-- A `fence.sc` (`Exec.ScFence`). -/
def isScFence (i : Nat) : Bool := match P.ev i with
  | .own _ _ _ (.fence (.thread .sc _)) => true
  | _ => false

/-- Locations `ls` with those of every read-modify-write writing one of them, closed: each round adds a location or
ends. -/
def relays : Nat → List Nat → List Nat
  | 0, ls => ls
  | f + 1, ls =>
    let ls' := (ls ++ (P.rng.filter fun z => P.reads z && P.writes z && (P.fp z).any ls.contains).flatMap P.fp).eraseDups
    if ls'.length == ls.length then ls else relays f ls'

/-- The events before one of arrivals `ws` in its thread take nothing from the others: a read that may head an acquire
pattern there (`Exec.AcqPattern`, its acquiring event there too), or relay to one (a read-modify-write writing what such
a read reads), reads only writes there or initial ones, and the `fence.sc`s are all there or none is. -/
def closedBefore (ws : List Nat) : Bool :=
  let bef := fun e => ws.any (P.po e ·)
  let heads := P.rng.filter fun r => bef r && decide (P.G.HeadsAcquire r) && P.rng.any fun y =>
    (r == y || P.po r y && P.G.strong r && (!P.reads y || P.sameFp y r && P.via y == P.via r)) && P.G.acq y && bef y
  let scs := P.rng.filter P.isScFence
  (P.relays P.locs (heads.flatMap P.fp).eraseDups).all (fun l => (P.writersOf l).all bef) &&
    (scs.all bef || scs.all (!bef ·))

/-- A rendezvous instance's word (`Step.syncEvs`, a warp's meeting) whose arrivals' orders give one verdict
(`oneOrder`). Each write of it is an arrival (`.rendezvousArrive`, its read dropped, not an acquire) followed in its
thread by a wait on the word with nothing between, and each other read of it is a wait. An arrival after another of
its thread follows a wait of its thread after that one, for as many arrivals as are first in their threads
(`oneOrder`'s rounds rest on it). And either the events before the arrivals take nothing from the others
(`closedBefore`), or no arrival has a release side (`G.rel`) after it. -/
def rvWord (l : Nat) : Bool :=
  let rs := P.rng.filter fun i => P.reads i && P.inFp i l && !P.isInit i
  let ws := P.writersOf l
  let firsts := (ws.filter fun a => !ws.any (P.po · a)).length
  ws.length > 1 && ws.all rs.contains && (rs.all fun r =>
    if !ws.contains r then P.G.blocks r else
    (match P.G.acc? r with | some ⟨.thread, .rmw _ .rendezvousArrive none _⟩ => true | _ => false) && !P.G.acq r &&
      rs.any fun w => P.G.blocks w && P.po r w && P.rng.all fun e => !(P.po r e && P.po e w)) &&
    (ws.all fun a => !ws.any (P.po · a) || rs.any fun w => P.po w a && ws.any (P.po · w) &&
      match P.ev w with | .own _ _ _ (.acc ⟨_, .read _ (.wait (.reached n)) _⟩) => firsts ≤ n | _ => false) &&
    (P.closedBefore ws || ws.all fun r => P.rng.all fun e => !(P.po r e && P.G.rel e))

/-- Where key `k`'s writers are a rendezvous instance's arrivals (`rvWord`), the one order of them tried: the arrivals
by round (how many of its thread's arrivals precede each), each round in event order, where that order keeps `K`;
otherwise every order keeping `K` is tried. Every order gives the same verdict: argued, not proved.

The orders differ only in the word's coherence order and the counts the arrivals read, which they drop: each arrival
reads the one before it (Atomicity), and each wait reads the last, the count reaching every participant. `CohCause`
compares that order with causality between two arrivals, from a wait to the arrival it reads, and from an arrival to a
wait. For the third, every order puts the arrival before the last arrival the wait reads, or makes it that last one;
so only the first two can tell orders apart, and no such causality arises. Such a path starts at an event of the word,
after its thread's arrival (observation from an arrival ends at a read of the word), and ends at an arrival, which no
synchronization targets. So it enters the events before an arrival in their threads from the others. It cannot by
program order, nor by the pipeline, which joins only units' work, nor through a unit (`Carries`: a completion carries only what it completes, a unit's access goes on only by a release's
synchronization, and a synchronization's target acquires, as only a thread's event does). So
it enters by a synchronization (`Sync`), and `rvWord` asks that it cannot:
- Where those events take nothing from the others (`closedBefore`), a Fence-SC synchronization into them would join a
  `fence.sc` there with one outside, and a release pattern's reaches them only at a read heading an acquire pattern
  there. That read observes the release's write through reads-from and relays, each reading only writes there or
  initial ones, none a release side outside.
- Where no arrival has a release side after it, a path cannot leave the events after the arrivals: a synchronization's
  source is a release side (`RelPattern`; a `fence.sc` is one), and a releasing arrival's own (`bar.warp.sync`'s) ends
  at an acquire at or after a wait, after every arrival.
Without that premise the orders differ: `st [x]; fence.sc; shfl` on one lane, `shfl; fence.sc; ld [x]` on a second and
`shfl` on a third race in a realization whose Fence-SC order puts the reader's fence first, which causes the second
lane's arrival before the first's.

Every other relation the judge builds through the word passes from an arrival only to the next and from the last to
every wait: reads-from, observation through the arrivals' atomic chain, execution precedence, and the synchronization of
a releasing arrival (`bar.warp.sync`) with the waits. Nothing lies between an arrival and its thread's wait, and no
arrival acquires. So in every order each wait, and all after it, has every arrival's past, and a cycle through the word
passes through the last arrival and a wait in every order or in none. A thread arriving at the word again (an
allocation's performing lane, `Step.tcStep`) does so after its wait for every lane's first arrival (`rvWord` asks it),
which reads one at or after the last of them. So in every coherent order the second arrival follows them all, and the
one order takes the arrivals by round. -/
def oneOrder (K : Nat → Nat → Bool) (k : List Nat) : Option (List Nat) :=
  let r := ((k.map fun w => ((k.filter (P.po · w)).length, w)).mergeSort fun a b => a.1 ≤ b.1).map (·.2)
  if keeps K r && (List.range P.locs).any fun l => P.writersOf l == k && P.rvWord l then some r else none

/-- The orders of key `k`'s writers tried: its one order where it has one (`oneOrder`), else every order keeping `K`
(Mathlib's `List.permutations'`, whose fold `coFold` builds lazily; the same orders as `List.permutations`,
`List.permutations_perm_permutations'`). -/
def orders (K : Nat → Nat → Bool) (k : List Nat) : List (List Nat) :=
  ((P.oneOrder K k).map ([·])).getD ((List.permutations' k).filter (keeps K))

/-- The coherence orders keeping `K`: each key's writers in each of its `orders`, consistent where keys share a write.
With `K` empty, every coherence order but those a rendezvous's one order stands for (`cands`); the search keeps the
program's fixed causality (`fixedCause`, `admittedRuns`). -/
def coOpts (K : Nat → Nat → Bool) : List (List (List Nat)) :=
  let slots := P.coSlots
  ((List.sections (P.keys.map (P.orders K))).filter coConsistent).map (coOf slots)

/-- The first write of a location's coherence order `order` (its initial value first), from its `k`th write on, after
which its value meets wait condition `c`, the writes' updates applied in that order: at a CTA barrier's or a
rendezvous's word, from a wait's own arrival on, the arrival completing the phase or the count the wait waits for. -/
def completer (order : List Nat) (k : Nat) (c : Cond) : Option Nat :=
  let v0 := match P.ev (order.headD 0) with | .init _ v => v | _ => .num 0
  let st := (order.tail.foldl (fun (acc : Option Val × List (Nat × Option Val)) w =>
    let v' := acc.1.bind fun v => (P.G.upd? w).bind (·.eval v)
    (v', acc.2 ++ [(w, v')])) (some v0, [])).2
  ((st.drop k).find? fun (_, v) => ((v.bind c.eval).getD false)).map (·.1)

/-- The write a CTA barrier's or a rendezvous's wait `i` reads under its word's coherence order `order` (its initial
value first): `completer`'s from its own arrival on, where `i` is such a wait and one is. -/
def waitSrc (order : List Nat) (i : Nat) : Option Nat := match P.ev i with
  | .own t r _ (.acc ⟨_, .read _ (.wait c) _⟩) =>
    if c matches .past _ | .reached _ then
      P.completer order (order.tail.findIdx fun w => match P.ev w with
        | .own t' r' _ _ => t' == t && r' == r
        | _ => false) c
    else none
  | _ => none

/-- The search groups a read's locations by their possible noninitial writers. -/
def sourceGroups (i : Nat) : List (List Nat) := ((P.fp i).map P.writersOf).eraseDups

def sourceProductLimit : Nat := 256

def readSourceLimit : Nat := 32

def wideProduct (sizes : List Nat) : Bool :=
  (sizes.filter (· > 1)).length > 1 && sizes.prod > sourceProductLimit

/-- The sources read `i` may read its bytes from under coherence order `co`, with the search's restrictions:
- A read-modify-write reads a write before it with no write atomic with it in between: the last write before it atomic
  with it, or a later one.
- A CTA barrier's or a rendezvous's wait reads its `waitSrc`, where it has one: the arrival completing what it waits
  for, from its own arrival on. It may not read a write before its own arrival (Causality). A later state (a later
  phase's arrival, or an allocating lane's second arrival, `Step.tcStep`) returns no other answer and orders the wait
  after more. That a later state may be left out is argued, not proved: no such arrival is causally before the wait,
  as it would then be causally, and so coherence-, before the wait's own arrival. Where the program's `p` is below the
  phase the arrival joined (a run's guess, `Search.choices`), the write read is the arrival's own or a later one, so
  the realization still gives the thread's run its phase.
- A Tensor Memory grant or free (an object's update on cells) reads each cell's coherence predecessor alone. A write
  between an older source and it is no grant or free of its extent (those are atomic with it), so it races the grant or
  free unless causality orders the two, and then `Exec.Causality` or coherence forbids the older source. So only a
  program already racy loses runs, and a span of many cells, each with two writers before it, keeps one source per
  cell, not their product.

The per-byte `Exec.NoThinAir` and `Exec.CohCause` exclusions (`allowed`) distribute over the product. The index tables
keep the writer groups' order and each group's footprint order. For a nonblocking read whose filtered product exceeds
`sourceProductLimit`, `sample` tries up to `readSourceLimit` equal ranks across groups, using each shorter group's last
source at higher ranks; the result records whether the product was sampled. The options read `co` only at `i`'s own
locations (`allowed` too, where it is `keepsSource`), so a partial coherence order that orders those decides them
(`cutsOrder`). -/
private def srcOptions (co : Array (List Nat)) (allowed : Nat → Nat → Nat → Bool) (sample : Bool) (i : Nat) :
    Bool × List (List Nat) :=
  if !P.reads i || P.isInit i then (false, [[]])
  else
    let fp := P.fp i
    let groups := P.sourceGroups i
    let byGroup := fp.foldl (fun m l =>
      let ws := P.writersOf l
      m.insert ws (l :: (m.get? ws).getD [])) ({} : Std.HashMap (List Nat) (List Nat))
    let groupIndex := groups.zipIdx.foldl (fun m (ws, j) => m.insert ws j) ({} : Std.HashMap (List Nat) Nat)
    let span := P.G.obj i && fp.any (P.space · == .tmem)
    let opts : List (List (Option Nat)) := groups.map fun g =>
      let ls := ((byGroup.get? g).getD []).reverse
      let order := co.getD (ls.headD 0) []
      let candidates :=
        if !P.writes i then ((P.waitSrc order i).map fun w => [some w]).getD (none :: g.map some)
        else
          let before := order.take (order.idxOf i)
          let os := (List.range before.length).filterMap fun k =>
            let w := before.getD k 0
            if (before.drop (k + 1)).all fun w' => !P.atomicWith w' i then some (if P.isInit w then none else some w)
            else none
          if span then os.getLast?.toList else os
      candidates.filter fun w => ls.all fun l => allowed i l (w.getD l)
    let sizes := opts.map List.length
    let sampled := sample && !P.writes i && !P.G.blocks i && wideProduct sizes
    let choices := if sampled then
        (List.range (min readSourceLimit (sizes.max?.getD 0))).map fun k => opts.map fun os => os.getD k (os.getLastD none)
      else List.sections opts
    let slots := fp.map fun l => (l, groupIndex.get? (P.writersOf l))
    (sampled, choices.map fun ch => let ch := ch.toArray; slots.map fun (l, k) =>
      match k.bind (ch[·]?) with
      | some (some w) => w
      | _ => l)

/-- Each read's `srcOptions` under coherence order `co`. -/
private def rfOptions (co : List (List Nat)) (allowed : Nat → Nat → Nat → Bool) (sample : Bool) :
    List (Bool × List (List Nat)) :=
  P.rng.map (P.srcOptions co.toArray allowed sample)

/-- The full source options of each read, with the restrictions stated at `srcOptions`. -/
def rfOpts (co : List (List Nat)) : List (List (List Nat)) :=
  (P.rfOptions co (fun _ _ _ => true) false).map (·.2)

/-- The Fence-SC orders: the sequences of the `fence.sc`s (each total, `WF.sc_total`; a cycle with causality is
`BaseAcyclic`'s to reject). -/
def scOpts : List (List Nat) := (P.rng.filter P.isScFence).permutations

def cands : List Real :=
  (P.coOpts fun _ _ => false).flatMap fun co => (List.sections (P.rfOpts co)).flatMap fun rf => P.scOpts.map fun sc =>
    { rf := rf.toArray, co := co.toArray, sc := sc }

/-- The locations an outcome condition reads, each with the write it reads in realization `R`: read `i`'s bytes
(`Real.srcs`); the coherence-last writes of bytes `ls`. -/
def outSrc (R : Real) : Out → List (Nat × Nat)
  | .rd i _ => Real.srcs P R i
  | .fin ls _ => ls.map fun l => (l, ((R.co.getD l []).getLast?).getD l)

/-- The value an outcome condition reads in realization `W`: read `i`'s; the one `outSrc`'s writes make. -/
def outVal (W : Wit) : Out → Val
  | .rd i _ => Wit.rval W i
  | o => Real.assembleOf P (P.outSrc W.R o) (Wit.wval W)

/-- Whether a realization meets an outcome condition; a free value meets any its bytes from numbers allow (`meets`). -/
def holds (W : Wit) (_F : Facts) (o : Out) : Bool :=
  let (src, val) := (P.outSrc W.R o, P.outVal W o)
  (o matches .rd .. || !src.isEmpty) && (val == .num o.val || Wit.freeOf P W src val && Wit.meets P W src o.val)

/-- An execution with its first `n` events tabled: the same events (`Exec.ev`), each computed once, not at each reading
(a realization's events carry the values read, `Real.withVals`). -/
def tabled (G : Exec NatIds Nat) (n : Nat) : Exec NatIds Nat :=
  let a := ((List.range n).map G.ev).toArray
  { G with ev := fun i => match a[i]? with | some e => e | none => G.ev i }

theorem tabled_eq (G : Exec NatIds Nat) (n : Nat) : tabled G n = G := by
  cases G
  simp only [tabled, Exec.mk.injEq, and_true]
  funext i
  split
  · rename_i e h
    simp only [List.getElem?_toArray, List.getElem?_map] at h
    by_cases hi : i < n
    · rw [List.getElem?_eq_getElem (by simpa using hi)] at h
      simp only [Option.map_some, Option.some.injEq, List.getElem_range] at h
      exact h.symm
    · rw [List.getElem?_eq_none (by simp; omega)] at h
      simp at h
  · rfl

/-- One candidate's step of `admittedRuns`: No Thin Air first (so values are exact), then the exit conditions and
Atomicity, then paths: an order of evaluation, not of meaning. A closure always ends (`closureB_isSome`,
`Tools/Exact.lean`), so none is tested for it. The same step judges a partial choice of `cutRuns`, its open reads
`pend` (`Wit.pend`). -/
def admitStep (S : Tabs) (acc : List (Wit × Facts)) (R : Real) (pend : Array Bool := #[]) : List (Wit × Facts) :=
  let T := Real.times P R S
  let ts := T.toArray
  if !P.rng.all fun x => !inClosure (ts.getD x none) x then acc else
  let vs := Real.vals P R
  let W : Wit := { R, vs, G := tabled (Real.withVals P vs) P.n, pend }
  if !(Wit.needOk P W && Wit.axAtomicity P W) then acc else
  let F := Wit.facts P W S T
  if Wit.admitted P W F S then acc ++ [(W, F)] else acc

/-! ### What every realization holds

Some of causality and of execution precedence reads no realization: the program's own base causality (`Tabs.statS`,
program order, the pipelined pairs and each issue's unit accesses), its completions and proxy fences, and what
waits for what. Every realization holds them, so a coherence order or a read's source that contradicts them gives no
admitted candidate: the search drops those before judging (`coOpts`, `cutRuns`), and `admitStep` would reject each one
it dropped. -/

/-- Causality in every realization: `causeTabs` on the program's own steps (`Tabs.statS`) with no synchronization, no
observation and no joins. Each term of the causality table only grows with these, so this table is contained in every
realization's (`Facts.C`). -/
def fixedCause (S : Tabs) : Array (Array Bool) := (Wit.causeTabs P S [] [] [] fun _ => []).2.1

/-- Execution precedence in every realization: the closures of what waits for what alone, contained in each
realization's (`Real.times` closes it with dependencies). -/
def fixedBefore (S : Tabs) : Array (Option (List Nat)) := (P.closuresOf S.waitsS).toArray

/-- Read `e`'s sources `src` (byte by byte, a write or the location for its initial value) under coherence order `co`
keep the fixed causality `K` and execution precedence `H` (`fixedCause`, `fixedBefore`): no source is after `e`, and
none is caused by it or older at its location `l` than a write that
causes it (`Wit.axCohCause`, `Real.ntaB`). The order is read at `l`, where `Real.coBefore` reads it at the first
location both writes write. In a coherence order the search takes these agree (`coConsistent`: two keys sharing two
writers order them alike), so `e`'s sources read `co` only at `e`'s own locations. -/
def keepsSource (K : Array (Array Bool)) (H : Array (Option (List Nat))) (co : Array (List Nat))
    (e l w : Nat) : Bool :=
  let R : Real := { rf := #[], co := co }
  !inClosure (H.getD e none) w && !Wit.look K e w &&
    (P.writesTo l).all fun w' =>
      P.isInit w' || w' == w || w' == e || !Wit.look K w' e || Real.coIdx R l w' < Real.coIdx R l w

def keepsSources (K : Array (Array Bool)) (H : Array (Option (List Nat))) (co : Array (List Nat)) (e : Nat)
    (src : List Nat) : Bool :=
  ((P.fp e).zip src).all fun (l, w) => P.keepsSource K H co e l w

/-! ### The candidates, cut where the judge already rejects a partial choice

`admittedRuns` stands for `admitStep` folded over `cands` (`Tools/Exact.lean`, `AdmittedRunsExact`, open) and visits
only the candidates a cut leaves. It chooses the reads' sources one event at a time (value-carrying reads first, then
blocking reads, then the rest), and drops a partial choice as soon as `admitStep` rejects it. A partial choice is judged
as a realization whose unchosen reads have no source and with no Fence-SC order; its open reads (`Wit.pend`) are those
unchosen or whose value the choice does not fix. A value is fixed when evaluating it (`Real.vals`, through `Exec.wv`)
consults only chosen reads' sources (`fixedW`), so every completion gives it the same value.

Every test of the judge only fails more as reads get sources, the Fence-SC order its pairs, and open reads a value
(argued, not proved). No Thin Air, Order and SC-per-location ask that no cycle or path exists in relations built
from the sources and the synchronization pairs, each of which only grows (a pair through a read needs that read to
head, `Wit.heads`, which an open read does not). CohCause asks causality to agree with the coherence order, fixed before
any source, and with each chosen read's own sources, as Atomicity and Single-Copy ask of them, so a source chosen keeps
them failed. An exit condition is asked only of a blocking read whose value is fixed (`needOk`). So no completion of a
dropped choice is admitted, and dropping it changes no fold.

A blocking read's source that fixes its value and fails its exit condition is dropped before it is chosen (`needOk`
asked of that read alone). This is cheaper than judging the whole choice: a rendezvous's wait has a source for each
arrival, all but one not answering. A partial choice is judged only before an event with more than one choice left;
elsewhere its judgment repeats one made or comes at the leaf. The runs kept are put back in `cands`' order by their
choice indices (`List.sections`: the last event's choice varies slowest). -/

/-- Evaluating write `w`'s value (`Exec.wv`) consults only the sources of reads `chosen` marks (`rf` gives each chosen
read's), within `fuel` hops: a copy's source read, and the read of a write that writes an update of what it read, each
with the writes it reads from fixed in turn; `false` when the hops run out. -/
def fixedW (rf : Nat → List Nat) (chosen : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | f + 1, w => match Real.srcOf P w with
    | some r => chosen r && (rf r).all (fixedW rf chosen f)
    | none => !(P.reads w && P.writes w) || chosen w && (rf w).all (fixedW rf chosen f)

theorem all_eraseDups (l : List Nat) (p : Nat → Bool) : l.eraseDups.all p = l.all p := by
  cases h : l.all p
  · obtain ⟨x, hx, hpx⟩ : ∃ x ∈ l, p x = false := by simpa [List.all_eq_false] using h
    simp only [List.all_eq_false]
    exact ⟨x, List.mem_eraseDups.2 hx, by simp [hpx]⟩
  · simp only [List.all_eq_true] at h ⊢
    intro x hx
    exact h x (List.mem_eraseDups.1 hx)

/-- `fixedW` over each read's sources once is `fixedW` over them byte by byte (the cut search's, `cutRuns`: one
recursion per write, not per byte). -/
theorem fixedW_eraseDups (rf : Nat → List Nat) (ch : Nat → Bool) : ∀ f w,
    P.fixedW (fun i => (rf i).eraseDups) ch f w = P.fixedW rf ch f w := by
  intro f
  induction f with
  | zero => intro w; rfl
  | succ f ih =>
    intro w
    have h : P.fixedW (fun i => (rf i).eraseDups) ch f = P.fixedW rf ch f := funext ih
    simp only [fixedW, h, all_eraseDups]

/-- The values read under `rf` and coherence order `co` (`Real.vals`), its rounds begun at `seed`, where read `e`'s
value is fixed by the reads `chosen` marks (`fixedW`) and answers its exit condition; `seed` where it is not fixed,
`none` where it is fixed and does not answer. -/
def answersAt (co : Array (List Nat)) (seed : Array Val) (rf : Array (List Nat)) (chosen : Array Bool) (e : Nat) :
    Option (Array Val) :=
  let get : Nat → List Nat := fun i => (rf.getD i []).eraseDups
  if !(get e).all (fixedW P get (chosen.getD · false) P.n) then some seed else
  let vs := Real.vals.go P { rf := rf, co := co } (P.n + 1) seed
  if answersOf (Real.withVals P vs) e then some vs else none

/-- The sources `cutFold` may give read `e` under coherence order `co`: those keeping what every realization holds
(`srcOptions`, sampled as there), and, where `e` blocks, answering its exit condition where its value is fixed with no
other read chosen (`answersAt`). `cutFold` asks this at `e`'s node with more reads chosen, where such a value is fixed
alike (`fixedW` only grows with `chosen`), so it gives `e` no other source. -/
def liveSources (K : Array (Array Bool)) (H : Array (Option (List Nat))) (co : Array (List Nat)) (sample : Bool)
    (e : Nat) : List (List Nat) :=
  let os := (P.srcOptions co (P.keepsSource K H co) sample e).2
  if !P.blockers.contains e then os else os.filter fun o => (P.answersAt co (Array.replicate P.n (.num 0))
    ((Array.replicate P.n []).set! e o) ((Array.replicate P.n false).set! e true) e).isSome

/-- `admitStep` rejects the partial choice `rf` of the reads `chosen` marks under coherence order `co`, judged as a
realization whose unchosen reads have no source and with no Fence-SC order, its open reads (`Wit.pend`) those unchosen
or whose value the choice does not fix (`fixedW`). -/
def rejects (S : Tabs) (co : Array (List Nat)) (rf : Array (List Nat)) (chosen : Array Bool) : Bool :=
  let get : Nat → List Nat := fun i => (rf.getD i []).eraseDups
  let ch : Nat → Bool := fun i => chosen.getD i false
  let pend := (P.rng.filter fun i => P.reads i && !P.isInit i).foldl (fun a i =>
    if ch i && (get i).all (fixedW P get ch P.n) then a else a.set! i true) (Array.replicate P.n false)
  (P.admitStep S [] { rf := rf, co := co } pend).isEmpty

/-- The reads by the first key (`keys`' index) whose order decides their sources (`cutsOrder`): the least key of their
locations, `keys.length` for a read of locations no key holds. -/
def readsByKey : Array (List Nat) :=
  let slots := (P.coSlots.map (·.2)).toArray
  let nk := P.keys.length
  (P.rng.filter fun e => P.reads e && !P.isInit e).foldl (fun a e =>
    a.modify (((P.fp e).filterMap (slots.getD · none)).min?.getD nk) (e :: ·)) (Array.replicate (nk + 1) [])

/-- A partial coherence order `co` (`coFold`'s: keys `j …` chosen, the other locations given their initial write alone)
under whose every completion `cutFold` gives no candidate. Either a read it newly decides has no source left
(`liveSources`), or, where `judge` holds, `cutFold`'s judgment of its nodes (`rejects`) rejects the partial choice in
which each read it decides with one source left reads that. A read it newly decides is one whose locations' keys are
all chosen (`byKey`; the caller computes `readsByKey` once). A completion gives each such read the same sources, since
they read the order only at the read's own locations (`srcOptions`), and only adds coherence pairs: at a location not
yet ordered only the initial write is before the others, as in every completion, and an ordered location's order is
final. The judge's tests only fail more as the order gains pairs (argued, not proved, as for sources at `cutFold`):
CohCause, SC-per-location and Single-Copy forbid pairs, and Atomicity asks a chosen read-modify-write's source before
it at the read's own locations, which are ordered. -/
def cutsOrder (S : Tabs) (K : Array (Array Bool)) (H : Array (Option (List Nat)))
    (byKey : {t : Array (List Nat) // t = P.readsByKey}) (judge : Bool) (j : Nat) (co : List (List Nat)) : Bool :=
  let coA := co.toArray
  let live := P.liveSources K H coA true
  (byKey.1.getD j []).any (live · |>.isEmpty) || judge &&
    let one := (byKey.1.toList.drop j).flatten.filterMap fun e => match live e with
      | [o] => some (e, o)
      | _ => none
    P.rejects S coA (one.foldl (fun a (e, o) => a.set! e o) (Array.replicate P.n []))
      (one.foldl (fun a (e, _) => a.set! e true) (Array.replicate P.n false))

/-- The order the cut search chooses sources in: reads whose value a write carries (a write of an update of what it
read, a read a copy copies), then blocking reads, then the rest (an order of evaluation: every order visits the same
runs). -/
def cutOrder : List Nat :=
  let copied := (P.rng.filterMap (Real.srcOf P)).foldl (·.insert ·) ({} : Std.HashSet Nat)
  let carries : Nat → Bool := fun i => P.reads i && P.writes i || copied.contains i
  let bl := P.blockers
  let a := P.rng.filter carries
  let b := bl.filter (!carries ·)
  a ++ b ++ P.rng.filter fun i => !carries i && !bl.contains i

/-- `admitStep` on the candidates of coherence order `co` whose partial choices it admits, by depth-first choice in
`cutOrder`. The partial choice is judged before each event with more than one choice left. Each read's sources are
only those keeping what every realization holds (`keepsSource`, sampled as in `rfOptions`) and, at a blocking read,
answering its exit condition where they fix its value (`answers`). Each candidate that changes the fold (admitted) is
given to `leaf` with its choice indices as the choice reaches it; nothing is given past a state `stop` holds. If a
source product was sampled, `onLimit` comes first, then at most `readSourceLimit` full reads-from assignments for this
coherence order. `fixedW` follows each write source once. -/
def cutFold {σ : Type} (S : Tabs) (K : Array (Array Bool)) (H : Array (Option (List Nat))) (co : List (List Nat))
    (sample : Bool) (stop : σ → Bool) (leaf : σ → List Nat × List (Wit × Facts) → σ) (onLimit : σ → σ) (s : σ) : σ :=
  let coA := co.toArray
  let choices := P.rfOptions co (P.keepsSource K H coA) sample
  if choices.any (·.2.isEmpty) then s else
  let opts := (choices.map (·.2)).toArray
  let rejected := P.rejects S coA
  let bl := P.row (P.blockers.contains ·)
  -- the values read under `rf` (`answersAt`), its rounds begun at those of the choice before (`seed`), not at 0: where
  -- `dep` has no cycle the rounds' fixpoint is the one there is from every start, reached in as many rounds as the new
  -- choice moves values, not as the longest chain has links (a rendezvous's 32 arrivals)
  let answers := P.answersAt coA
  let rec go : List Nat → Array (List Nat) → Array Bool → Array Nat → Array Val → Option Nat × σ → Option Nat × σ
    | _, _, _, _, _, (some 0, s) => (some 0, s)
    | [], rf, _, ix, _, (fuel, s) =>
      if stop s then (fuel, s) else
      let r := P.scOpts.foldl (fun acc sc => P.admitStep S acc { rf := rf, co := coA, sc := sc }) []
      (fuel.map (· - 1), if r.isEmpty then s else leaf s (ix.toList, r))
    | e :: es, rf, chosen, ix, seed, state =>
      if stop state.2 then state else
      let os := (opts.getD e []).zipIdx.filterMap fun (o, j) =>
        if !bl.getD e false then some (o, j, seed) else
        (answers seed (rf.set! e o) (chosen.set! e true) e).map (o, j, ·)
      if os.length > 1 && rejected rf chosen then state else
      os.foldl (fun state (o, j, vs) => go es (rf.set! e o) (chosen.set! e true) (ix.set! e j) vs state) state
  let sampled := choices.any (·.1)
  let fuel := if sampled then some readSourceLimit else none
  (go P.cutOrder (Array.replicate P.n []) (Array.replicate P.n false)
    (Array.replicate P.n 0) (Array.replicate P.n (.num 0)) (fuel, if sampled then onLimit s else s)).2

/-- `cutFold`'s kept candidates in its order, and whether a source product was sampled. -/
def cutRuns (S : Tabs) (K : Array (Array Bool)) (H : Array (Option (List Nat))) (co : List (List Nat))
    (sample := false) : Bool × List (List Nat × List (Wit × Facts)) :=
  let (sampled, rs) := P.cutFold S K H co sample (fun _ => false) (fun (b, rs) r => (b, r :: rs))
    (fun (_, rs) => (true, rs)) (false, [])
  (sampled, rs.reverse)

/-- `cands`' order on one coherence order's candidates: the choice indices compared from the last event's. -/
def rankLt (a b : List Nat) : Bool :=
  let rec lt : List Nat → List Nat → Bool
    | x :: xs, y :: ys => x < y || x == y && lt xs ys
    | _, _ => false
  lt a.reverse b.reverse

/-- Coherence order `co`'s kept candidates (`cutRuns`) in `cands`' order. -/
def batches (S : Tabs) (K : Array (Array Bool)) (H : Array (Option (List Nat))) (co : List (List Nat))
    (sample := false) : Bool × List (List Nat × List (Wit × Facts)) :=
  let (sampled, runs) := P.cutRuns S K H co sample
  (sampled, runs.mergeSort fun a b => !rankLt b.1 a.1)

/-- The admitted realizations, each with its values and facts: `admitStep` on the candidates `cutRuns` keeps, over the
coherence orders keeping the fixed causality (`fixedCause`), in `cands`' order, standing for `admitStep` folded over
all of `cands` when `sample` is false (`admittedRunsFold`; equal by `AdmittedRunsExact`, open). -/
def admittedRuns (sample := false) : List (Wit × Facts) :=
  let S := P.tabs
  let K := P.fixedCause S
  let H := P.fixedBefore S
  (P.coOpts (Wit.look K)).flatMap fun co => (P.batches S K H co sample).2.flatMap (·.2)

/-! ### Built as reached: coherence orders and admitted runs folded lazily

`coFold` and `runsFold` fold over `coOpts` and `admittedRuns` building each coherence order, and judging its
candidates, only when the fold reaches it, and nothing once a state `stop` holds (`coFold_eq`, `runsFold_eq`, proved);
a `for` loop over `Admitted` is the loop over `admittedRuns` (`forIn_admitted`, proved), so a search that returns
early builds no further order. -/

end Prog

section Lazy

variable {σ α : Type}

/-- `f` on a state unless `stop` holds of it: folded over a list, the loop that stops. -/
def stepUnless (stop : σ → Bool) (f : σ → α → σ) (s : σ) (a : α) : σ := if stop s then s else f s a

theorem foldl_stepUnless_stop (stop : σ → Bool) (f : σ → α → σ) (l : List α) (s : σ) (h : stop s = true) :
    l.foldl (stepUnless stop f) s = s := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [stepUnless, h, ih]

theorem stepUnless_of_false {stop : σ → Bool} {s : σ} (f : σ → α → σ) (a : α) (h : stop s = false) :
    stepUnless stop f s a = f s a := by
  simp [stepUnless, h]

/-- A step that keeps a stopped state needs no guard. -/
theorem foldl_stepUnless_of (stop : σ → Bool) (f : σ → α → σ) (l : List α) (s : σ)
    (hf : ∀ s a, stop s = true → f s a = s) : l.foldl (stepUnless stop f) s = l.foldl f s := by
  have : stepUnless stop f = f := by
    funext s a
    cases h : stop s
    · simp [stepUnless, h]
    · simp [stepUnless, h, hf s a h]
  rw [this]

/-- `f` folded over `List.permutations'Aux t p` (`t` put at each place of `p`), nothing built past a stopped state. -/
def insFold (stop : σ → Bool) (t : α) : List α → (σ → List α → σ) → σ → σ
  | [], f, s => if stop s then s else f s [t]
  | y :: ys, f, s => if stop s then s else insFold stop t ys (fun s q => f s (y :: q)) (f s (t :: y :: ys))

/-- `f` folded over `List.permutations' l`, nothing built past a stopped state (`permsFold_eq`). -/
def permsFold (stop : σ → Bool) : List α → (σ → List α → σ) → σ → σ
  | [], f, s => if stop s then s else f s []
  | t :: ts, f, s => permsFold stop ts (fun s p => insFold stop t p f s) s

/-- `f` folded over `List.sections (ks.map L)`, each key's orders folded by `each` as built (`each k f s`: `f` folded
over `L k`, nothing past a stopped state), nothing built past a stopped state (`secFold_eq`), and nothing built past a
part `cut` holds of in the state reached (the orders of the last keys, chosen first, before the next key's). -/
def secFold (stop : σ → Bool) (each : List α → (σ → List α → σ) → σ → σ) (cut : σ → List (List α) → Bool) :
    List (List α) → (σ → List (List α) → σ) → σ → σ
  | [], f, s => if stop s then s else f s []
  | k :: ks, f, s =>
    secFold stop each cut ks (fun s rest => if cut s rest then s else each k (fun s p => f s (p :: rest)) s) s

theorem insFold_stop (stop : σ → Bool) (t : α) (p : List α) (f : σ → List α → σ) (s : σ) (h : stop s = true) :
    insFold stop t p f s = s := by
  cases p <;> simp [insFold, h]

theorem insFold_eq (stop : σ → Bool) (t : α) (p : List α) : ∀ (f : σ → List α → σ) (s : σ),
    insFold stop t p f s = (List.permutations'Aux t p).foldl (stepUnless stop f) s := by
  induction p with
  | nil => intro f s; simp [insFold, stepUnless]
  | cons y ys ih =>
    intro f s
    cases h : stop s
    · simp only [insFold, h, List.permutations'Aux, List.foldl_cons, List.foldl_map, ih]
      simp only [stepUnless, h, Bool.false_eq_true, ite_false]
      try rfl
    · simp only [insFold, h, ite_true, List.permutations'Aux, List.foldl_cons]
      rw [show stepUnless stop f s (t :: y :: ys) = s by simp [stepUnless, h], foldl_stepUnless_stop _ _ _ _ h]

theorem permsFold_stop (stop : σ → Bool) (l : List α) : ∀ (f : σ → List α → σ) (s : σ), stop s = true →
    permsFold stop l f s = s := by
  induction l with
  | nil => intro f s h; simp [permsFold, h]
  | cons t ts ih => intro f s h; exact ih _ s h

theorem permsFold_eq (stop : σ → Bool) (l : List α) : ∀ (f : σ → List α → σ) (s : σ),
    permsFold stop l f s = (List.permutations' l).foldl (stepUnless stop f) s := by
  induction l with
  | nil => intro f s; simp [permsFold, stepUnless]
  | cons t ts ih =>
    intro f s
    simp only [permsFold, ih, List.permutations', List.foldl_flatMap]
    rw [foldl_stepUnless_of _ _ _ _ (fun s p h => insFold_stop stop t p f s h)]
    congr 1
    funext s p
    exact insFold_eq stop t p f s

theorem secFold_stop (stop : σ → Bool) (each : List α → (σ → List α → σ) → σ → σ) (cut : σ → List (List α) → Bool)
    (ks : List (List α)) :
    ∀ (f : σ → List (List α) → σ) (s : σ), stop s = true → secFold stop each cut ks f s = s := by
  induction ks with
  | nil => intro f s h; simp [secFold, h]
  | cons k ks ih => intro f s h; exact ih _ s h

theorem secFold_eq (stop : σ → Bool) (each : List α → (σ → List α → σ) → σ → σ) (L : List α → List (List α))
    (h : ∀ k f s, each k f s = (L k).foldl (stepUnless stop f) s) (ks : List (List α)) :
    ∀ (f : σ → List (List α) → σ) (s : σ), secFold stop each (fun _ _ => false) ks f s =
      (List.sections (ks.map L)).foldl (stepUnless stop f) s := by
  induction ks with
  | nil => intro f s; simp [secFold, stepUnless]
  | cons k ks ih =>
    intro f s
    simp only [secFold, Bool.false_eq_true, ↓reduceIte, ih, List.map_cons, List.sections, List.foldl_flatMap]
    rw [foldl_stepUnless_of _ _ _ _ (fun s rest hs => by rw [h]; exact foldl_stepUnless_stop _ _ _ _ hs)]
    congr 1
    funext s rest
    rw [h, List.foldl_map]
    rfl

/-- `f` folded over `(List.permutations' l).filter ok`, nothing built past a stopped state. -/
theorem permsFold_filter (stop : σ → Bool) (ok : List α → Bool) (l : List α) (f : σ → List α → σ) (s : σ) :
    permsFold stop l (fun s p => if ok p then f s p else s) s =
      ((List.permutations' l).filter ok).foldl (stepUnless stop f) s := by
  rw [permsFold_eq, List.foldl_filter]
  congr 1
  funext s p
  cases hs : stop s <;> cases hp : ok p <;> simp [stepUnless, hs, hp]

end Lazy

namespace Prog

variable (P : Prog) {σ : Type}

/-- `f` folded over `coOpts K`, each order built only when reached, none past a stopped state (`coFold_eq`), and none
whose part `dead s j co` holds of in the state `s` reached: the orders of keys `j …` chosen (`keys`' last first,
`secFold`), as the coherence order `co` giving the other locations only their initial write. -/
def coFold (K : Nat → Nat → Bool) (stop : σ → Bool) (f : σ → List (List Nat) → σ) (s : σ)
    (dead : σ → Nat → List (List Nat) → Bool := fun _ _ _ => false) : σ :=
  let slots := P.coSlots
  let nk := P.keys.length
  secFold stop (fun k f s => match P.oneOrder K k with
      | some p => stepUnless stop f s p
      | none => permsFold stop k (fun s p => if keeps K p then f s p else s) s)
    (fun s rest => dead s (nk - rest.length) (coOf slots (List.replicate (nk - rest.length) [] ++ rest)))
    P.keys (fun s ps => if coConsistent ps then f s (coOf slots ps) else s) s

theorem coFold_eq (K : Nat → Nat → Bool) (stop : σ → Bool) (f : σ → List (List Nat) → σ) (s : σ) :
    P.coFold K stop f s = (P.coOpts K).foldl (stepUnless stop f) s := by
  have h : ∀ k (f : σ → List Nat → σ) s, (match P.oneOrder K k with
      | some p => stepUnless stop f s p
      | none => permsFold stop k (fun s p => if keeps K p then f s p else s) s) =
      (P.orders K k).foldl (stepUnless stop f) s := by
    intro k f s
    cases hk : P.oneOrder K k with
    | some p => simp [orders, hk]
    | none => simp only [orders, hk, Option.map_none, Option.getD_none]; exact permsFold_filter stop _ k f s
  simp only [coFold, coOpts, secFold_eq stop _ _ h, List.foldl_map, List.foldl_filter]
  congr 1
  funext s ps
  cases hc : coConsistent ps <;> cases hs : stop s <;> simp [stepUnless, hc, hs]

/-- `f` on each admitted realization in `admittedRuns`' order, each coherence order built and its candidates judged
only when reached, nothing past a stopped state (`runsFold_eq`). -/
def runsFold (stop : σ → Bool) (f : σ → Wit × Facts → σ) (s : σ) (sample := false)
    (onLimit : σ → σ := id) : σ :=
  let S := P.tabs
  let K := P.fixedCause S
  let H := P.fixedBefore S
  P.coFold (Wit.look K) stop (fun s co =>
    let b := P.batches S K H co sample
    b.2.foldl (fun s g => g.2.foldl (stepUnless stop f) s) (if b.1 then onLimit s else s)) s

theorem runsFold_eq (stop : σ → Bool) (f : σ → Wit × Facts → σ) (s : σ) (sample := false) :
    P.runsFold stop f s sample = (P.admittedRuns sample).foldl (stepUnless stop f) s := by
  have hb : ∀ s co, (P.batches P.tabs (P.fixedCause P.tabs) (P.fixedBefore P.tabs) co sample).2.foldl
      (fun s b => b.2.foldl (stepUnless stop f) s) s =
      ((P.batches P.tabs (P.fixedCause P.tabs) (P.fixedBefore P.tabs) co sample).2.flatMap (·.2)).foldl
        (stepUnless stop f) s := fun s co => by
    rw [List.foldl_flatMap]
  simp only [runsFold, admittedRuns, id_eq, ite_self]
  rw [coFold_eq, List.foldl_flatMap]
  rw [foldl_stepUnless_of _ _ _ _ (fun s co h => by rw [hb]; exact foldl_stepUnless_stop _ _ _ _ h)]
  congr 1
  funext s co
  exact hb s co

/-- A program's admitted realizations, for a `for` loop that may stop early (`forIn_admitted`). -/
structure Admitted where
  P : Prog

/-- The loop's state stopped. -/
def isDone {β : Type} : ForInStep β → Bool
  | .done _ => true
  | .yield _ => false

instance : ForIn Id Admitted (Wit × Facts) where
  forIn x b f := ForInStep.value (x.P.runsFold isDone (fun s w => match s with
    | .yield b => f w b
    | .done b => .done b) (.yield b))

/-- A `for` loop over `Admitted` is the loop over `admittedRuns`, its coherence orders built as reached. -/
theorem forIn_admitted {β : Type} (b : β) (f : Wit × Facts → β → Id (ForInStep β)) :
    forIn (Admitted.mk P) b f = forIn P.admittedRuns b f := by
  show ForInStep.value (P.runsFold isDone _ (.yield b)) = _
  rw [runsFold_eq]
  generalize P.admittedRuns = L
  induction L generalizing b with
  | nil => rfl
  | cons w L ih =>
    rw [List.foldl_cons, stepUnless_of_false _ _ (rfl : isDone (ForInStep.yield b : ForInStep β) = false),
      List.forIn_cons]
    dsimp only
    cases f w b with
    | done c => rw [foldl_stepUnless_stop _ _ _ _ rfl]; rfl
    | yield c => exact ih c

/-- The search's admitted runs, with `none` first wherever a coherence order's source options were sampled. They are
those `runsFold` gives (sampled), each coherence order's in `cutFold`'s order as its choice reaches them, not in
`cands`' order, which would need all of them first. A coherence order is dropped before it is complete where its part
already chosen gives `cutFold` no candidate (`cutsOrder`). `cutFold` may have noted a sampled product first (`none`),
but no read a cut rests on is sampled (a sampled read does not block and has at least two sources, `wideProduct`), so
the note's gap holds no run. Partial orders are judged (`cutsOrder`'s `judge`) only at a key with a choice (more than
one writer and no one order, `oneOrder`), and only while the last complete order gave no candidate. This saves effort
only, as each judgment costs one of `cutFold`'s; judged or not, a partial order drops no run (argued at `cutsOrder`;
decided on two litmus files by `Tests/Defects.lean`'s `cuts_exact`). -/
structure Sampled where
  P : Prog

instance : ForIn Id Sampled (Option (Wit × Facts)) where
  forIn x b f :=
    let P := x.P
    let S := P.tabs
    let K := P.fixedCause S
    let H := P.fixedBefore S
    let byKey : {t // t = P.readsByKey} := ⟨P.readsByKey, rfl⟩
    let branch := P.keys.toArray.map fun k => k.length > 1 && (P.oneOrder (Wit.look K) k).isNone
    let step := fun s w => match s with
      | .yield b => f w b
      | .done b => .done b
    -- the loop's state, and whether the last complete order gave no candidate
    ForInStep.value (P.coFold (Wit.look K) (isDone ·.1) (fun (s, _) co =>
      let (s, got) := P.cutFold S K H co true (isDone ·.1)
        (fun (s, _) g => (g.2.foldl (stepUnless isDone fun s w => step s (some w)) s, true))
        (fun (s, got) => (step s none, got)) (s, false)
      (s, !got)) (.yield b, false)
      (fun (_, failing) j co => P.cutsOrder S K H byKey (failing && branch.getD j false) j co)).1

/-! ### Progress (`Exec.HangAt`) -/

def threads : List Nat := (P.rng.filterMap P.th?).eraseDups

/-- The program with only the events `D` marks performed: the others dropped (each reference renumbered: `D` holds
the issue of each unit event and the read each copy copies), the layout the program's. -/
def sub (D : List Bool) : Prog :=
  let keep := P.rng.filter fun i => D.getD i true
  ({ P.toLayout with evs := (keep.map fun i => (P.ev i).mapE keep.idxOf).toArray,
                     vias := (keep.map P.via).toArray } : Layout).prog

/-- The events done where each thread of `waits` stops at the event named: every event not at or after its thread's, and
every unit of a done issue. -/
def atWaits (waits : List (Nat × Nat)) : List Bool :=
  let performed := fun e => !waits.any fun (t, b) => P.th? e == some t && !P.po e b
  P.rng.map fun e => performed e && (P.G.issueOf e).all performed

/-- For each wait at a counting word, the word's arrivals, the weight each adds, and two bounds on the weight arrived in
any order: below the first the wait has not returned, and from the second on the word's last value answers it. At a
meeting's or a cluster round's word (`Cond.reached n`) both are `n`. At a CTA barrier's (`Cond.past p`) a phase of `n`
threads ends at weight `n` or more (`BarState.arrive`), so it takes from `n` to `n - 1` and one arrival more. The word
starts at no arrival and its barrier arrivals name one form. -/
def needs : List (Nat × Nat × Nat × List (Nat × Nat)) := P.rng.filterMap fun b => match P.ev b with
  | .own _ _ _ (.acc ⟨[l], .read _ (.wait c) _⟩) => do
    let us ← (P.writersOf l).mapM fun w => (P.G.upd? w).map (w, ·)
    match c, P.ev l with
    | .reached n, .init _ (.arrived 0) =>
      return (b, n, n, ← us.mapM fun | (w, .rendezvousArrive) => some (w, 1) | _ => none)
    | .past p, .init _ (.bar ⟨[], 0, _, _⟩) =>
      let [(_, n)] := (← us.mapM fun | (_, .bar k _ n _) => some (k, n) | _ => none).eraseDups | none
      let ws ← us.mapM fun | (w, .bar _ _ _ k) => some (w, k) | _ => none
      return (b, (p + 1) * n, p * (n - 1 + (ws.map (·.2)).foldl max 0) + n, ws)
    | _, _ => none
  | _ => none

/-- The candidate stalls, each a set `D` with its waiting events. Each thread ends or waits at one of its blocking
events or at a `griddepcontrol.wait`, with nothing past it done. `none` when the threads make more than `2 ^ 16` choices (a warp's 32 lanes with a few
waits each would fill memory); the verdict is then undecided, never a result. Waiting choices come first, so the stall
every thread waits in (a rendezvous a participant never reaches) is tried before those in which a thread ended. This is
the order of a search, not of meaning: `hangs` asks whether any stall holds. A cluster of a launch that another may
keep from starting may not be held (`Exec.KeptBack`): its threads all wait at the number past the events, `n`.

A choice where a wait has returned without the arrivals it needs, or stops its thread though they are done (`needs`),
has no execution of `D` or no stall in it. In a program of many meetings nearly every choice is such, and it is dropped
before any execution is built. -/
def stalls : Option (List (List Bool × List (Nat × Nat))) :=
  let keepable := fun t => P.threads.any fun t' => P.prereq t' t || P.inFlight t' t || P.launch t' != P.launch t &&
    P.host.device (P.launch t') == P.host.device (P.launch t)
  let opts : List (List (Option Nat)) := P.threads.map fun t =>
    (P.rng.filter fun b => P.th? b == some t && (P.G.blocks b || P.isGridWait b)).map some ++ [none] ++
      if keepable t then [some P.n] else []
  let needs := P.needs
  if 2 ^ 16 < (opts.map List.length).prod then none else
  let chs := List.sections opts
  let chs := if !P.threads.any keepable then chs else chs.filter fun ch =>
    let out := (P.threads.zip ch).map fun (t, o) => (P.cluTh t, o == some P.n)
    out.all fun (c, o) => out.all fun (c', o') => c != c' || o == o'
  some (chs.filterMap fun ch =>
    let waits := (P.threads.zip ch).filterMap fun (t, o) => o.map (t, ·)
    let D := P.atWaits waits
    let met := needs.all fun (b, lo, hi, ws) =>
      let w := ((ws.filter fun (w, _) => D.getD w true).map (·.2)).sum
      if D.getD b true then lo ≤ w else !waits.any (·.2 == b) || w < hi
    if !waits.isEmpty && met then some (D, waits) else none)

/-- Event `b` answers true on value `v` (`Op.answers` with `v` read). -/
def answersOn (b : Nat) (v : Val) : Bool := ((P.G.acc? b).map fun a => (a.2.withVal v).answers).getD true

/-- The value waiting event `b` reads at the end of realization `W` of the program `Q` performing only some of `P`'s
events: its bytes' coherence-last writes (`Real.assembleOf`); none where it reads no byte. -/
def lastVal (Q : Prog) (W : Wit) (b : Nat) : Option Val :=
  let src := (P.fp b).filterMap fun l => ((W.R.co.getD l []).getLast?).map (l, ·)
  if src.isEmpty then none else some (Real.assembleOf Q src (Wit.wval W))

/-- The values tried for waiting event `b` at the end (`lastVal`): its own, or, where some of its bytes hold leftover
contents, the numbers `probes` gives with the bytes that hold numbers put in their places. -/
def lastVals (Q : Prog) (W : Wit) (b : Nat) : List Val := match P.lastVal Q W b, P.G.acc? b with
  | some .leftover, some a =>
    let src := (P.fp b).filterMap fun l => ((W.R.co.getD l []).getLast?).map (l, ·)
    let big := Real.fpBig Q src
    (probes a.2).map fun v => .num <| (src.zipIdx.map fun ((l, w), k) =>
      let n := (Q.space l).bits
      ((Wit.wval W w).part n (Real.lookupPos Q big w l)).getD (bits v (n * k) n) * 2 ^ (n * k)).sum
  | some v, _ => [v]
  | none, _ => []

/-- The stall holds in realization `W` of the done events `Q`: each waiting event fails its exit condition
on the coherence-last value of what it reads, or, on leftover contents, on some number (`lastVals`). The clusters no thread of which waits at `n` are held (`Exec.Holds`),
and a thread that waits for launches is kept back (`Exec.KeptBack`). -/
def stuckIn (Q : Prog) (W : Wit) (waits : List (Nat × Nat)) : Bool :=
  let ts := List.range P.ctas.size
  let out := (waits.filter (·.2 == P.n)).map (P.cluTh ·.1)
  let held := ts.filter fun t => !out.contains (P.cluTh t)
  (out.isEmpty && !P.rng.any (fun w => P.isStart w || P.isGridWait w) || held.all fun t' => ts.all fun t =>
    (!P.prereq t t' || Q.ended t) && (!P.inFlight t t' || Q.letsGo t)) &&
  waits.all fun (t, b) =>
    if b == P.n then Q.unended (fun t' => P.prereq t' t || P.inFlight t' t) || held.any fun t' => !Q.ended t' && P.launch t' != P.launch t &&
      P.host.device (P.launch t') == P.host.device (P.launch t)
    else if P.isGridWait b then Q.unended (P.waitsForTh b)
    else
    (P.lastVals Q W b).any (!P.answersOn b ·)

/-- Find the first `Exec.HangAt` witness accepted by the caller's `Exec.RestrictsTo` check (`performs`).
`runsFold_eq` preserves candidate order and the fold records actual sampling. The result is `none` for
an undecided stall set and `some none` when no witness was found. -/
def hangs (performs : List Bool → Wit → Bool := fun _ _ => true) (sample := false) :
    Bool × Option (Option (List Bool × List (Nat × Nat) × Wit)) := Id.run do
  let some ss := P.stalls | return (false, none)
  let mut cut := false
  for (D, waits) in ss do
    let Q := P.sub D
    let (limited, w) := Q.runsFold (·.2.isSome) (fun s (W, _) =>
      if performs D W && P.stuckIn Q W waits then (s.1, some W) else s)
      (cut, none) sample (fun s => (true, s.2))
    if let some W := w then return (limited, some (some (D, waits, W)))
    cut := limited
  return (cut, some none)

/-- A well-formed program: its first `locs` events are the initial values, location `l`'s at `l`; no other event is
an initial one; every write's footprint is the program's locations. -/
def wf : Bool :=
  (List.range P.locs).all (fun l => P.isInit l && P.writes l && P.fp l == [l]) &&
  P.rng.all fun e => (!P.isInit e || decide (e < P.locs)) && (!P.writes e || (P.fp e).all (decide <| · < P.locs))

/-- Front-end premise: a copy's source is a read of the program. -/
def srcOk : Bool := P.rng.all fun e => match Real.srcOf P e with
  | some a => P.reads a
  | none => true

/-- Front-end premise of the stall search: every unit is issued by a thread's event. -/
def unitOk : Bool := P.rng.all fun u => match P.G.issueOf u with
  | some i => P.isThread i
  | none => true

/-- Front-end premise of the stall search: a blocking event is ordered with every other event of its thread. -/
def blkOk : Bool := P.rng.all fun b => !P.G.blocks b ||
  P.rng.all fun e => !P.sameTh b e || b == e || P.po b e || P.po e b

/-- Refused by name (decided on the program): an `mbarrier.init` on a word outside shared
memory or by a thread of another CTA than the word's, a query by such a thread (S:29115, S:29145–29147, S:29874,
S:29932–29934). -/
def refused : Bool := P.rng.any fun i => match P.ev i with
  | .own _ _ _ (.acc ⟨fp, .fresh _⟩) => fp.any fun l => !P.shared.contains l || P.cta i != P.owner l
  | _ => (P.G.acc? i).any (·.2.query) && (P.fp i).any fun l => P.cta i != P.owner l

end Prog
end Lachesis.Check
