import Kernels.SparseAttention.NamedClock
import Kernels.SparseAttention.Soft

/-! # Tensor Memory operations still outstanding in a consumer lane

A transfer group needs a completion wait, then a before-fence. The
counter counts CTA barrier 8 passages still ahead of the lane. Its
last arrival requires both kinds of transfer to have been fenced. -/

namespace Lachesis.SparseAttention.Grant
open Front

inductive Stage where
  | clean
  | waiting (store : Bool)
  | ready

def Issued (r : Rec) (store : Bool) : Prop :=
  ∃ j : Nat, (r.own[0]?).bind (·[j]?) = some (.issue (if store then .tcSt else .tcLd))

def Free (r : Rec) : Prop :=
  ∃ ls v, (r.own[2]?).bind (·[1]?) = some (.acc ⟨ls,.rmw .weak (.dealloc 0 0 16) none v⟩)

structure Plain (c : Nat) (r : Rec) : Prop where
  idle : ∀ b, ¬Issued r b
  noFree : ¬Free r
  noBar : ∀ u v, ¬Named.Mark c .all r u v

structure Rule (c n : Nat) (s : Stage) (r : Rec) (m : Nat) (z : Stage) : Prop where
  issue : ∀ b, Issued r b → 0 < n ∧ z = .waiting b
  close : Free r → n = 0
  last : ∀ u v, Named.Mark c .all r u v → n = m+1 ∧ (n = 1 → s = .clean)
  same : (∀ u v, ¬Named.Mark c .all r u v) → r.fails = false → n = m
  wait : r.fails = false → ∀ b, s = .waiting b → z = s ∨
    (z = .ready ∧ r.own[2]? = some [.asyncWait (.tc b)])
  fence : r.fails = false → s ≠ .clean → z = .clean → r.own[0]? = some [.fence .tcBefore]

inductive Checks (c : Nat) : Nat → Stage → Tree → Prop
  | done : Checks c 0 .clean .done
  | step {n m s z} {a : Action} {next : Told → Pick → Tree}
      (quiet : a.tick ≠ none → s = .clean)
      (rule : ∀ j u v r, a.effect j u v r → Rule c n s r m z)
      (more : ∀ u v, Checks c m z (next u v)) :
      Checks c n s (.ask a next)

variable {k : KLaunch} {t : Thread k} {q : Tree} {c n pc arg j : Nat}
    {s : Stage} {r : Rec} {b : Bool} {u : Told} {v : Pick}

theorem Rule.idle (h : Plain c r) : Rule c n s r n s :=
  ⟨fun b e => (h.idle b e).elim,fun e => (h.noFree e).elim,
   fun u v e => (h.noBar u v e).elim,fun _ _ => rfl,fun _ _ _ => .inl rfl,
   fun _ e g => (e g).elim⟩

theorem Plain.short (hr : r.own[2]? = none) (hi : ∀ b, ¬Issued r b) : Plain c r :=
  ⟨hi,(by rintro ⟨_,_,h⟩; rw [hr] at h; cases h),
    fun _ _ h => by have e := h.1; rw [hr] at e; cases e⟩

theorem Plain.empty : Plain c ⟨[],[]⟩ :=
  short rfl (by rintro _ ⟨_,h⟩; cases h)

theorem Plain.meet {ok ord present : Bool} :
    Plain c (Tree.meetRecord t j pc arg ord ok [] present u) := by
  unfold Tree.meetRecord
  split
  · cases present
    · refine ⟨?_,?_,?_⟩
      · rintro _ ⟨l,h⟩; rcases l with _|_|l <;> cases h
      · rintro ⟨_,_,h⟩; cases h
      · intro _ _ h; cases h.1
    · exact short rfl (by rintro _ ⟨l,h⟩; rcases l with _|_|l <;> cases h)
  · exact short rfl (by rintro _ ⟨l,h⟩; cases l <;> cases h)

namespace Checks

variable {f : Fence} {ord : Bool} {a : Action} {next : Told → Pick → Tree}
    {o i m x : Nat} {ls : List (List Loc)}

theorem idle (tick : a.tick ≠ none → s = .clean)
    (rule : ∀ j u v r, a.effect j u v r → Plain c r)
    (more : ∀ u v, Checks c n s (next u v)) :
    Checks c n s (.ask a next) :=
  .step tick (fun j u v r h => .idle (rule j u v r h)) more

theorem record {g : Told → Rec} {a : Option MbOp}
    (tick : a ≠ none → s = .clean) (rule : ∀ u, Plain c (g u)) (more : Checks c n s q) :
    Checks c n s (Tree.record a g q) :=
  idle tick (by rintro _ _ _ _ rfl; apply rule) (fun _ _ => more)

theorem remember {R : (Nat → Nat) → Prop} {next : (Nat → Nat) → Tree}
    (more : ∀ x, Checks c n s (next x)) :
    Checks c n s (Tree.remember R next) :=
  idle (fun h => (h rfl).elim) (by rintro _ _ _ _ ⟨rfl,_⟩; exact .empty) (fun _ _ => more _)

theorem wait (more : Checks c n .clean q) :
    Checks c n .clean (Tree.wait i o m q) :=
  record (fun _ => rfl) (fun _ => .short rfl (by rintro _ ⟨l,h⟩; cases l <;> cases h)) more

theorem arrive {tx : Nat} (more : Checks c n .clean q) :
    Checks c n .clean (Tree.arrive i o m j tx q) :=
  record (fun _ => rfl) (fun _ => .short rfl (by rintro _ ⟨l,h⟩; cases l <;> cases h)) more

theorem fence (more : Checks c n s q) :
    Checks c n s (Tree.fence f q) :=
  record (fun h => (h rfl).elim)
    (fun _ => .short rfl (by rintro _ ⟨l,h⟩; cases l <;> cases h)) more

theorem read {check : Told → Pick → Prop} (more : ∀ u v, Checks c n s (next u v)) :
    Checks c n s (.ask (Tree.read ls check) next) := by
  refine idle (fun h => (h rfl).elim) ?_ more
  rintro _ u _ _ rfl
  refine .short rfl ?_
  rintro b ⟨l,h⟩
  change ((ls.zipIdx.map fun (a,j) => ((Ev.acc ⟨a,.read .weak .ret (u.own j)⟩ : Ev Loc)))[l]?) = _ at h
  obtain ⟨⟨_,_⟩,_,eq⟩ := List.mem_map.mp (List.mem_of_getElem? h)
  cases eq

theorem param (more : Checks c n s q) : Checks c n s (Tree.param k o m q) :=
  read (fun _ _ => more)

theorem store {w : Nat} {xs : List Nat} (more : Checks c n s q) :
    Checks c n s (Tree.store w ls xs q) := by
  refine record (fun h => (h rfl).elim) ?_ more
  intro u
  refine .short rfl ?_
  rintro b ⟨l,h⟩
  change (((ls.zip xs).map fun (a,x) => (Ev.acc ⟨a,.write .weak (x%2^(8*w))⟩ : Ev Loc))[l]?) = _ at h
  obtain ⟨⟨_,_⟩,_,eq⟩ := List.mem_map.mp (List.mem_of_getElem? h)
  cases eq

theorem meeting {ok : Offers → Bool} {check : Told → Pick → Prop} {present : Told → Pick → Bool}
    (more : ∀ u v, Checks c n s (next u v)) :
    Checks c n s (.ask (Tree.meeting t pc arg ord ok (fun _ _ => []) present check) next) :=
  idle (fun h => (h rfl).elim) (by rintro _ _ _ _ rfl; exact .meet) more

theorem elect (more : Checks c n s q) : Checks c n s (Tree.elect t pc q) :=
  meeting fun _ _ => more

theorem vote {f : Bool → Tree} (more : ∀ x, Checks c n s (f x)) :
    Checks c n s (Tree.vote t pc b f) :=
  meeting fun _ _ => more _

theorem batch {g : Nat → Tree → Tree} {f : Nat → Nat} {st : Nat → Stage}
    (step : ∀ i < m, ∀ q, Checks c (f (i+1)) (st (i+1)) q → Checks c (f i) (st i) (g i q))
    (more : Checks c (f m) (st m) q) : Checks c (f 0) (st 0) ((List.range m).foldr g q) := by
  induction m generalizing q with
  | zero => exact more
  | succ m ih =>
    rw [List.range_succ,List.foldr_append]
    exact ih (fun i hi => step i (by omega)) (step m (by omega) q more)

end Checks
end Lachesis.SparseAttention.Grant
#print axioms Lachesis.SparseAttention.Grant.Checks.store
