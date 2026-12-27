import Kernels.SparseAttention.HangLine

/-! # Single-thread checkpoints and actions with no wait -/

namespace Lachesis.SparseAttention.Progress.Course
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {m i j n x w c o seat tx : Nat} {ps : List Point} {a : Action}
  {next : Told → Pick → Tree} {q : Tree}

theorem solo (zero : a.meets = 0) (quiet : a.tick = none)
    (dry : ∀ u v r, a.effect m u v r → Dry r)
    (more : ∀ u v, Course H t m ps (next u v)) : Course H t m ps (.ask a next) := by
  refine .step none (.solo quiet zero dry) ?_
  intro _ x _ _ _
  rw [zero]
  exact more _ _

theorem record {f : Told → Rec} (dry : ∀ u, Dry (f u)) (more : Course H t m ps q) :
    Course H t m ps (Tree.record none f q) :=
  solo rfl rfl (by rintro u _ _ rfl; exact dry u) fun _ _ => more

theorem posted (tick : a.tick = some (.arrive o i seat)) (zero : a.meets = 0)
    (dry : ∀ u v r, a.effect m u v r → Dry r)
    (more : Course H t m ps q) :
    Course H t m (give n o i seat :: ps) (.ask a fun _ _ => q) := by
  refine .step (some (give n o i seat)) (.solo tick zero dry) ?_
  intro _ x _ _ _
  rw [zero]
  exact more

theorem signal {f : Told → Rec} (dry : ∀ u, Dry (f u)) (more : Course H t m ps q) :
    Course H t m (give n o i seat :: ps) (Tree.record (some (.arrive o i seat)) f q) :=
  posted rfl rfl (by rintro u _ _ rfl; exact dry u) more

theorem wait (more : Course H t m ps q) :
    Course H t m (Progress.wait n o i :: ps) (Tree.wait t.1 o i q) := by
  refine .step (some (Progress.wait n o i)) (.solo rfl rfl ?_) (fun _ _ _ _ _ => more)
  rintro u _ _ rfl
  exact ⟨u.own 0,u.own 1,rfl⟩

theorem arrive (more : Course H t m ps q) :
    Course H t m (give n o i seat :: ps) (Tree.arrive c o i seat tx q) :=
  signal (by simp [Dry,Op.blocks]) more

theorem fence {f : Fence} (more : Course H t m ps q) :
    Course H t m ps (Tree.fence f q) := record (by simp [Dry]) more

theorem read {ls : List (List Loc)} {check : Told → Pick → Prop}
    (more : ∀ u v, Course H t m ps (next u v)) :
    Course H t m ps (.ask (Tree.read ls check) next) := by
  refine solo rfl rfl ?_ more
  rintro u _ _ rfl
  refine ⟨by simp,?_⟩
  intro st hs a ha
  obtain rfl := List.mem_singleton.mp hs
  obtain ⟨⟨_,_⟩,_,e⟩ := List.mem_map.mp ha
  cases e
  rfl

theorem nc {ls : List (List Loc)} {xs : Nat → Nat} (more : Course H t m ps q) :
    Course H t m ps (Tree.nc w ls xs q) := by
  refine solo rfl rfl ?_ (fun _ _ => more)
  rintro u _ _ rfl
  refine ⟨by simp,?_⟩
  intro st hs a ha
  obtain rfl := List.mem_singleton.mp hs
  obtain ⟨⟨_,_⟩,_,e⟩ := List.mem_map.mp ha
  cases e
  rfl

theorem store {ls : List (List Loc)} {vs : List Nat} (more : Course H t m ps q) :
    Course H t m ps (Tree.store w ls vs q) := by
  refine record ?_ more
  intro u
  refine ⟨by simp,?_⟩
  intro st hs a ha
  obtain rfl := List.mem_singleton.mp hs
  obtain ⟨⟨_,_⟩,_,e⟩ := List.mem_map.mp ha
  cases e
  rfl

theorem remember {P : (Nat → Nat) → Prop} {f : (Nat → Nat) → Tree}
    (more : ∀ x, Course H t m ps (f x)) :
    Course H t m ps (Tree.remember P f) :=
  solo rfl rfl (by rintro _ _ _ ⟨rfl,_⟩; simp [Dry]) (fun _ _ => more _)

theorem issue (tick : a.tick = some (.arrive o i seat)) (zero : a.meets = 0)
    (single : ∀ u v r, a.effect m u v r → ∃ y, r.own = [[.issue y]])
    (more : Course H t m ps q) :
    Course H t m (give n o i seat :: ps) (.ask a fun _ _ => q) :=
  posted tick zero (by
    intro u v r e
    obtain ⟨_,eq⟩ := single _ _ _ e
    simp [Dry,eq]) more

theorem issued (zero : a.meets = 0) (quiet : a.tick = none)
    (single : ∀ u v r, a.effect m u v r → ∃ y, r.own = [[.issue y]])
    (more : Course H t m ps q) :
    Course H t m ps (.ask a fun _ _ => q) :=
  solo zero quiet (by
    intro u v r e
    obtain ⟨_,eq⟩ := single _ _ _ e
    simp [Dry,eq]) (fun _ _ => more)

theorem exit : Course H t m [] Tree.exit := record (by simp [Dry]) .done

theorem batch {α : Type} {ps : List Point} {xs : List α} {f : α → Tree → Tree} {g : α → List Point}
    (one : ∀ x ∈ xs, ∀ ps q, Course H t m ps q → Course H t m (g x ++ ps) (f x q))
    (more : Course H t m ps q) :
    Course H t m (xs.flatMap g ++ ps) (xs.foldr f q) := by
  induction xs with
  | nil => exact more
  | cons x xs ih =>
    rw [List.flatMap_cons,List.append_assoc,List.foldr_cons]
    exact one x (.head _) _ _ (ih fun y h => one _ (.tail _ h))

end Lachesis.SparseAttention.Progress.Course
