import Kernels.SparseAttention.SharedPCheck

/-! # Records in a softmax lane away from the two proxy fences -/

namespace Lachesis.SparseAttention.Memory.Publication.Checks
open Front
variable {k : KLaunch} {t : Thread k} {q : Tree} {a : Action} {next : Told → Pick → Tree}
  {pc i j m w arg : Nat} {ord b : Bool} {ls : List (List Loc)}

theorem ordinary (off : ∀ i n, a.tick ≠ some (.arrive 229552 i n))
    (small : ∀ m u v r, a.effect m u v r → ¬Four r)
    (more : ∀ u v, Checks .start (next u v)) : Checks .start (.ask a next) :=
  .ask ⟨fun _ _ _ _ e h => (small _ _ _ _ e h).elim,
    fun _ _ h => (off _ _ h).elim,fun h => (h rfl).elim⟩ more

theorem idle (off : a.tick = none)
    (small : ∀ m u v r, a.effect m u v r → ¬Four r)
    (more : ∀ u v, Checks .start (next u v)) : Checks .start (.ask a next) :=
  ordinary (by simp [off]) small more

theorem record {f : Told → Rec} (small : ∀ u, ¬Four (f u)) (more : Checks .start q) :
    Checks .start (Tree.record none f q) :=
  idle rfl (by rintro _ _ _ _ rfl; apply small) (fun _ _ => more)

theorem remember {R : (Nat → Nat) → Prop} {g : (Nat → Nat) → Tree}
    (more : ∀ x, Checks .start (g x)) : Checks .start (Tree.remember R g) :=
  idle rfl (by rintro _ _ _ _ ⟨rfl,_⟩; simp [Four]) (fun _ _ => more _)

theorem wait {c o : Nat} (more : Checks .start q) :
    Checks .start (Tree.wait c o j q) :=
  ordinary (fun _ _ h => by cases h) (by rintro _ _ _ _ rfl; simp [Four]) (fun _ _ => more)

theorem arrive {c o tx : Nat} (ne : o ≠ 229552) (more : Checks .start q) :
    Checks .start (Tree.arrive c o i j tx q) :=
  ordinary (fun _ _ h => by cases h; contradiction)
    (by rintro _ _ _ _ rfl; simp [Four]) (fun _ _ => more)

theorem fence {f : Fence} (more : Checks .start q) : Checks .start (Tree.fence f q) :=
  record (by simp [Four]) more

theorem read {check : Told → Pick → Prop} (more : ∀ u v, Checks .start (next u v)) :
    Checks .start (.ask (Tree.read ls check) next) := by
  refine idle rfl ?_ more
  rintro _ u _ _ rfl ⟨st,h,_,fp,n,mem⟩
  change some (ls.zipIdx.map fun (a,j) => ((Ev.acc ⟨a,.read .weak .ret (u.own j)⟩ : Ev Loc))) =
    some st at h
  obtain rfl := Option.some.inj h
  obtain ⟨⟨_,_⟩,_,eq⟩ := List.mem_map.mp mem
  cases eq

theorem param (more : Checks .start q) : Checks .start (Tree.param k i j q) :=
  read (fun _ _ => more)

theorem store {x : Nat} (more : Checks .start q) : Checks .start (Tree.store w ls [x] q) := by
  refine record ?_ more
  intro u
  cases ls <;> simp [Four]

private theorem short {m : Nat} {u : Told} {ok present : Bool} {tail} :
    ¬Four (Tree.meetRecord t m pc arg ord ok tail present u) := by
  unfold Tree.meetRecord
  split_ifs <;> simp [Four,Tree.met,StepOut.fail]

theorem meeting {ok : Offers → Bool} {check : Told → Pick → Prop} {present : Told → Pick → Bool}
    {tail : Told → Pick → List (List (Ev Loc))}
    (more : ∀ u v, Checks .start (next u v)) :
    Checks .start (.ask (Tree.meeting t pc arg ord ok tail present check) next) :=
  idle rfl (by rintro _ _ _ _ rfl; exact short) more

theorem elect (more : Checks .start q) : Checks .start (Tree.elect t pc q) :=
  meeting fun _ _ => more

theorem vote {f : Bool → Tree} (more : ∀ x, Checks .start (f x)) :
    Checks .start (Tree.vote t pc b f) :=
  meeting fun _ _ => more _

theorem bar {x : Bar} (more : Checks .start q) : Checks .start (Tree.bar t pc x q) :=
  meeting fun _ _ => more

theorem load {xs : List Loc} {check : Told → Pick → Prop}
    (more : ∀ u v, Checks .start (next u v)) :
    Checks .start (.ask (Tree.tcRead t pc i xs check) next) :=
  idle rfl (by rintro _ _ _ _ rfl; simp [Four]) more

theorem write {xs : List Loc} {f : List Nat} (more : Checks .start q) :
    Checks .start (Tree.tcStore t pc i xs f q) :=
  idle rfl (by rintro _ _ _ _ rfl; simp [Four]) (fun _ _ => more)

theorem complete (more : Checks .start q) : Checks .start (Tree.tcWait t pc b q) :=
  meeting fun _ _ => more

theorem batch {g : Nat → Tree → Tree}
    (step : ∀ i < m, ∀ q, Checks .start q → Checks .start (g i q))
    (more : Checks .start q) : Checks .start ((List.range m).foldr g q) := by
  induction m generalizing q with
  | zero => exact more
  | succ m ih =>
    rw [List.range_succ,List.foldr_append]
    exact ih (fun i hi => step i (by omega)) (step m (by omega) q more)

private theorem reserve (more : Checks .start q) : Checks .start (Tree.reserve t q) := by
  refine idle rfl ?_ (fun _ _ => meeting fun _ _ => read fun _ _ => meeting fun _ _ => more)
  rintro _ _ _ _ ⟨rfl,_⟩
  exact short

private theorem publish {ws : List (Nat × MbCount)} (more : Checks .start q) :
    Checks .start (Tree.publish t pc ws q) := by
  apply elect
  split
  · induction ws with
    | nil => exact fence more
    | cons w ws ih => exact record (by simp [Four]) ih
  · exact more

theorem prologue (more : Checks .start q) : Checks .start (Tree.prologue t q) := by
  refine meeting fun _ _ => meeting fun _ _ => ?_
  unfold Tree.prepare
  split
  · exact reserve (bar more)
  split
  · exact publish (bar more)
  split
  · exact publish (bar more)
  · exact bar more

end Lachesis.SparseAttention.Memory.Publication.Checks
#print axioms Lachesis.SparseAttention.Memory.Publication.Checks.prologue
