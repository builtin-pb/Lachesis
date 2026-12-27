import Kernels.SparseAttention.MaskWatch
import Kernels.SparseAttention.GuideProgram
import Kernels.SparseAttention.Soft

namespace Lachesis.SparseAttention.MaskRole.Watch
open Front
variable {k : KLaunch} {t : Thread k} {q : Tree} {a : Action} {next : Told → Pick → Tree}
  {pc i j m w arg : Nat} {ord b : Bool} {ls : List (List Loc)}

theorem idle (off : a.tick = none)
    (small : ∀ m u v r, a.effect m u v r → Skip t r)
    (more : ∀ u v, Watch t (next u v)) : Watch t (.ask a next) :=
  fun _ => .ask (fun m u v r h z hz hit => (small m u v r h z hz hit).elim)
    (fun _ _ _ _ _ => more _ _ _)

theorem record {f : Told → Rec} (small : ∀ u, Skip t (f u)) (more : Watch t q) :
    Watch t (Tree.record none f q) :=
  idle rfl (by rintro _ _ _ _ rfl; apply small) (fun _ _ => more)

theorem remember {R : (Nat → Nat) → Prop} {g : (Nat → Nat) → Tree}
    (more : ∀ x, Watch t (g x)) : Watch t (Tree.remember R g) :=
  idle rfl (by rintro _ _ _ _ ⟨rfl,_⟩; simp [Skip,Touch]) (fun _ _ => more _)

theorem wait {c o : Nat} (more : Watch t q) : Watch t (Tree.wait c o j q) := by
  refine fun _ => .ask ?_ (fun _ _ _ _ _ => more _)
  rintro _ _ _ _ rfl z _ hit
  simp [Touch] at hit

theorem arrive {c o tx : Nat} (more : Watch t q) :
    Watch t (Tree.arrive c o i j tx q) := by
  refine fun _ => .ask ?_ (fun _ _ _ _ _ => more _)
  rintro _ _ _ _ rfl z _ hit
  simp [Touch] at hit

theorem fence {f : Fence} (more : Watch t q) : Watch t (Tree.fence f q) :=
  record (by simp [Skip,Touch]) more

theorem read {check : Told → Pick → Prop} (clear : Clear ls)
    (more : ∀ u v, Watch t (next u v)) : Watch t (.ask (Tree.read ls check) next) := by
  refine idle rfl ?_ more
  rintro _ u _ _ rfl z hz ⟨st,h,a,mem,⟨c,hit⟩,_⟩
  change some (ls.zipIdx.map fun (a,j) => ((Ev.acc ⟨a,.read .weak .ret (u.own j)⟩ : Ev Loc))) =
    some st at h
  obtain rfl := Option.some.inj h
  obtain ⟨⟨fp,_⟩,idx,eq⟩ := List.mem_map.mp mem
  cases eq
  exact clear _ (List.fst_mem_of_mem_zipIdx idx) c z hz hit

theorem param (more : Watch t q) : Watch t (Tree.param k i j q) :=
  read (by simp [Clear,parFp,sm]) (fun _ _ => more)

theorem store {xs : List Nat} (hw : wp t < 4) (more : Watch t q) :
    Watch t (Tree.store w ls xs q) := by
  refine record ?_ more
  rintro u z hz ⟨st,h,a,mem,_,op⟩
  obtain rfl := Option.some.inj h
  obtain ⟨⟨_,_⟩,_,eq⟩ := List.mem_map.mp mem
  cases eq
  rcases op with ⟨_,bad⟩|⟨bad,_⟩
  · cases bad
  · omega

private theorem short {m : Nat} {u : Told} {ok present : Bool} {tail} :
    Skip t (Tree.meetRecord t m pc arg ord ok tail present u) := by
  unfold Tree.meetRecord
  split_ifs <;> simp [Skip,Touch,Tree.met,StepOut.fail]

theorem meeting {ok : Offers → Bool} {check : Told → Pick → Prop} {present : Told → Pick → Bool}
    {tail : Told → Pick → List (List (Ev Loc))}
    (more : ∀ u v, Watch t (next u v)) :
    Watch t (.ask (Tree.meeting t pc arg ord ok tail present check) next) :=
  idle rfl (by rintro _ _ _ _ rfl; exact short) more

theorem elect (more : Watch t q) : Watch t (Tree.elect t pc q) :=
  meeting fun _ _ => more

theorem vote {f : Bool → Tree} (more : ∀ x, Watch t (f x)) :
    Watch t (Tree.vote t pc b f) :=
  meeting fun _ _ => more _

theorem bar {x : Bar} (more : Watch t q) : Watch t (Tree.bar t pc x q) :=
  meeting fun _ _ => more

theorem load {xs : List Loc} {check : Told → Pick → Prop}
    (more : ∀ u v, Watch t (next u v)) :
    Watch t (.ask (Tree.tcRead t pc i xs check) next) :=
  idle rfl (by rintro _ _ _ _ rfl; simp [Skip,Touch]) more

theorem write {xs : List Loc} {f : List Nat} (more : Watch t q) :
    Watch t (Tree.tcStore t pc i xs f q) :=
  idle rfl (by rintro _ _ _ _ rfl; simp [Skip,Touch]) (fun _ _ => more)

theorem complete (more : Watch t q) : Watch t (Tree.tcWait t pc b q) :=
  meeting fun _ _ => more

theorem batch {g : Nat → Tree → Tree}
    (step : ∀ i < m, ∀ q, Watch t q → Watch t (g i q))
    (more : Watch t q) : Watch t ((List.range m).foldr g q) := by
  induction m generalizing q with
  | zero => exact more
  | succ m ih =>
    rw [List.range_succ,List.foldr_append]
    exact ih (fun i hi => step i (by omega)) (step m (by omega) q more)

private theorem reserve (more : Watch t q) : Watch t (Tree.reserve t q) := by
  refine idle rfl ?_ (fun _ _ => meeting fun _ _ => read (clear (by decide)) fun _ _ => meeting fun _ _ => more)
  rintro _ _ _ _ ⟨rfl,_⟩
  exact short

private theorem publish {ws : List (Nat × MbCount)} (more : Watch t q) :
    Watch t (Tree.publish t pc ws q) := by
  apply elect
  split
  · induction ws with
    | nil => exact fence more
    | cons w ws ih => exact record (by simp [Skip,Touch]) ih
  · exact more

theorem prologue (more : Watch t q) : Watch t (Tree.prologue t q) := by
  refine meeting fun _ _ => meeting fun _ _ => ?_
  unfold Tree.prepare
  split
  · exact reserve (bar more)
  split
  · exact publish (bar more)
  split
  · exact publish (bar more)
  · exact bar more

end Lachesis.SparseAttention.MaskRole.Watch
