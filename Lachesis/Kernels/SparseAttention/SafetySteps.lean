import Kernels.SparseAttention.SafetyBefore

/-! # Steps up to the first writer in warp eight -/

namespace Lachesis.SparseAttention.Safety.Region
open Front

variable {k : KLaunch} {t : Thread k} {x : Region} {q : Tree}
    {a : Action} {next : Told → Pick → Tree} {i j c r p s o pc arg b n : Nat}

theorem quiet (none : ∀ m v p r, a.effect m v p r → r.unit = [])
    (more : ∀ v p, PriorWrite x c (next v p)) :
    PriorWrite x c (.ask a next) :=
  .step (fun _ _ _ _ he need => need.1 (none _ _ _ _ he)) fun _ v p _ _ _ => more v p

theorem meeting {ord : Bool} {ok : Offers → Bool} {tail : Told → Pick → List (List (Ev Loc))}
    {present : Told → Pick → Bool} {check : Told → Pick → Prop}
    (more : ∀ u v, PriorWrite x c (next u v)) :
    PriorWrite x c (.ask (Tree.meeting t pc arg ord ok tail present check) next) := by
  refine quiet ?_ more
  rintro m u v _ rfl
  unfold Tree.meetRecord
  split
  · split <;> rfl
  · rfl

theorem fence {f : Fence} (more : PriorWrite x c q) :
    PriorWrite x c (Tree.fence f q) :=
  quiet (by rintro _ _ _ _ rfl; rfl) fun _ _ => more

theorem arrive {a d : Nat} (more : PriorWrite x c q) :
    PriorWrite x c (Tree.arrive c o p a d q) :=
  quiet (by rintro _ _ _ _ rfl; rfl) fun _ _ => more

theorem wait (more : PriorWrite x c q) :
    PriorWrite x c (Tree.wait c o p q) :=
  quiet (by rintro _ _ _ _ rfl; rfl) fun _ _ => more

theorem param (more : PriorWrite x c q) : PriorWrite x c (Tree.param k o n q) :=
  quiet (by rintro _ _ _ _ rfl; rfl) fun _ _ => more

theorem length (more : PriorWrite x c q) : PriorWrite x c (Tree.length k r q) :=
  quiet (by rintro _ _ _ _ rfl; rfl) fun _ _ => more

theorem load {rot : Bool} (more : PriorWrite x c q) :
    PriorWrite x c (Tree.qLoad k c r s rot i p q) := by
  refine .step ?_ (fun _ _ _ _ _ _ => more)
  rintro _ _ _ _ rfl
  cases x <;> simp [uses,writer,tileRec]

theorem commit (lo : o < 229432 ∨ (x ≠ .score ∧ o < 229464)) (more : PriorWrite x c q) :
    PriorWrite x c (Tree.commit c o p q) := by
  refine .step ?_ (fun _ _ _ _ _ _ => more)
  rintro _ _ _ _ rfl
  cases x <;> simp [uses,writer] at lo ⊢ <;> omega

theorem cp (more : PriorWrite x c q) :
    PriorWrite x c (Tree.cp c s i q) := by
  refine .step ?_ (fun _ _ _ _ _ _ => more)
  rintro _ _ _ _ rfl
  cases x <;> simp [uses,writer]

theorem first : PriorWrite (.query i) c (Tree.cp c s i q) := by
  refine .step ?_ ?_
  · rintro _ _ _ _ rfl
    simp [uses]
  rintro m v p _ rfl no
  apply False.elim;apply no
  refine ⟨_,1,.copy 0,rectangle c (Layout.qCol i) 128 8,rfl,rfl,?_,rfl,rfl⟩
  intro h lo z col
  exact cell_rectangle.mpr ⟨rfl,lo,col⟩

theorem batch {f : Nat → Tree → Tree} {xs : List Nat}
    (step : ∀ j ∈ xs, ∀ q, PriorWrite x c q → PriorWrite x c (f j q))
    (more : PriorWrite x c q) : PriorWrite x c (xs.foldr f q) := by
  induction xs with
  | nil => exact more
  | cons a xs ih =>
    exact step a (.head _) _ (ih (fun j h => step j (.tail _ h)))

private theorem cp_batch {xs : List Nat} (mem : j ∈ xs) :
    PriorWrite (.query (2+j)) c (xs.foldr (fun l => Tree.cp c s (2+l)) q) := by
  induction xs with
  | nil => cases mem
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with rfl|mem
    · exact first
    · exact cp (ih mem)

theorem queryStart (hi : i < 18) :
    PriorWrite (.query i) c (Tree.queryCopy c s p q) := by
  refine arrive (wait (fence (fence ?_)))
  rcases i with _|_|j
  · exact first
  · exact cp first
  rw [show j+1+1 = 2+j by omega]
  exact cp (cp (commit (.inl (by decide)) (arrive (wait (fence (fence
    (cp_batch (j := j) (List.mem_range.mpr (by omega)))))))))

theorem staged (more : PriorWrite x c q) :
    PriorWrite x c (Tree.queryCopy c s p q) := by
  refine arrive (wait (fence (fence (cp (cp (commit (.inl (by decide))
    (arrive (wait (fence (fence ?_))))))))))
  exact batch (fun _ _ _ => cp) (commit (.inl (by decide)) more)

theorem loaded (more : PriorWrite x c (Tree.queryCopy c s p q)) :
    PriorWrite x c (Tree.queryStage k c r s p q) :=
  load (load (batch (fun _ _ _ => load) more))

theorem program {xs : List Nat} (issuer : Progress.Issuer t) (jobs : Jobs k t.1 xs)
    (more : ∀ q, PriorWrite x t.1 (Tree.issueRow k t.1 t.1 0 0 q)) :
    PriorWrite x t.1 (Tree.program t xs) := by
  obtain ⟨hw,el⟩ := issuer
  unfold Tree.program Tree.prologue
  refine meeting (fun _ _ => meeting fun _ _ => ?_)
  rw [Tree.prepare,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  refine meeting fun _ _ => ?_
  rw [Tree.dispatch,ite_eq_right (by omega),ite_eq_right (by omega),
    Tree.producers,ite_eq_right (by omega),ite_eq_left hw,Tree.issuer,ite_eq_left el]
  refine meeting fun _ _ => param (param ?_)
  cases jobs <;> rw [Tree.issueRows] <;> exact more _

end Lachesis.SparseAttention.Safety.Region
#print axioms Lachesis.SparseAttention.Safety.Region.program
