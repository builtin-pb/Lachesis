import Kernels.SparseAttention.MemoryMeet
import Kernels.SparseAttention.MemoryHost
import Kernels.SparseAttention.Mma

/-! # The elected issuer's data actions

Each indexed action below retains its exact record generator. A TMA
load marks itself. Other units have a fixed ordinal after a wait.
The two products are indexed by tile, including the drain turn. -/

namespace Lachesis.SparseAttention.Memory
open Front

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List Rec}
    {t : Thread k} {q : Tree} {s : Cursor} {r p I i j u n o : Nat} {P : Sites}

def block (o phase i : Nat) : Cursor := ⟨some (.wait o phase),i,0,true⟩

inductive Matrix (t : Thread k) (r p I : Nat) : Cursor → Option MbOp → Rec → Prop
  | commit {x tick a ph i o phase} (cell : Bank.Cell a)
      (ev : Effect tick x (Tree.commit t.1 o phase .done)) :
      Matrix t r p I (block a ph i) tick x
  | load {s tick x rot i} (hi : i < (Box.Head.q rot).strips)
      (ev : Effect tick x (Tree.qLoad k t.1 r ((I+1)%3) rot i p .done)) :
      Matrix t r p I s tick x
  | copy {x i} (hi : i < 18) (ev : Effect none x (Tree.cp t.1 ((I+1)%3) i .done)) :
      Matrix t r p I (if i < 2 then block 229408 (p+1) i else block 229400 (p+1) (i-2)) none x
  | rotary {x j i} (hj : j < tiles k r) (hi : i < 2)
      (ev : Effect none x (Tree.qk t.1 0 i .done)) :
      Matrix t r p I (block 229536 (I+j+1) i) none x
  | main {x j u i} (hj : j < tiles k r) (hu : u < 2) (hi : i < 8)
      (ev : Effect none x (Tree.qk t.1 ((I+j)%3) (2+8*u+i) .done)) :
      Matrix t r p I (block (229488+16*((I+j)%3)+8*u) ((I+j)/3+1) i) none x
  | product {x j u i} (hj : j < tiles k r) (hu : u < 2) (hi : i < 4)
      (ev : Effect none x (Tree.pv t.1 ((I+j)%3) u i (j != 0 || i != 0) .done)) :
      Matrix t r p I (block 229552 (I+j+1) (2*i+u)) none x

def Issued (runs : Thread k → List Rec) (t : Thread k) : Sites := fun s tick x =>
  wp t = 8 ∧ elected t ∧ ∃ r p I, Visit k t.1 0 0 (tasks k runs t.1) r p I ∧
    Matrix t r p I s tick x

namespace Checks

theorem allBatch {f : Nat → Tree → Tree}
    (step : ∀ j < n, ∀ q, (∀ s, Checks P s q) → ∀ s, Checks P s (f j q))
    (more : ∀ s, Checks P s q) : ∀ s, Checks P s ((List.range n).foldr f q) := by
  induction n generalizing q with
  | zero => exact more
  | succ n ih =>
    rw [List.range_succ,List.foldr_append]
    exact ih (fun j hj => step j (by omega)) (step n (by omega) q more)

theorem emit {a : Action} {next : Told → Pick → Tree} {z : Cursor}
    (none : a.tick = none) (ev : ∀ x, Effect a.tick x (.ask a fun _ _ => .done) → P s a.tick x)
    (add : ∀ m u v x, a.effect m u v x → s.step a.tick x = z)
    (more : ∀ u v, Checks P z (next u v)) : Checks P s (.ask a next) := by
  refine .step (.none none) (fun m u v x h => .inr (ev x ⟨rfl,m,u,v,h⟩)) ?_
  intro m u v x h
  rw [add m u v x h]
  exact more u v

theorem load {rot : Bool} (hi : i < (Box.Head.q rot).strips)
    (vis : ∀ s tick x, Matrix t r p I s tick x → P s tick x)
    (more : ∀ s, Checks P s q) :
    Checks P s (Tree.qLoad k t.1 r ((I+1)%3) rot i p q) := by
  refine .step (.away rfl (by cases rot <;> decide)) (fun m u v x e => .inr (vis _ _ _ (.load hi ⟨rfl,m,u,v,e⟩))) ?_
  exact fun _ _ _ _ _ => more _

theorem commit {a ph : Nat} (cell : Bank.Cell a)
    (vis : ∀ s tick x, Matrix t r p I s tick x → P s tick x)
    (more : Checks P (.reset (.arrive o n 0)) q) :
    Checks P (block a ph i) (Tree.commit t.1 o n q) := by
  refine .step ?_ ?_ (fun _ _ _ _ _ => more)
  · rintro _ _ _ _ _ _ _ _ _ rfl
    rfl
  intro m u v x h
  exact .inr (vis _ _ _ (.commit (o := o) (phase := n) cell ⟨rfl,m,u,v,h⟩))

private theorem cp (hi : i < 18) (vis : ∀ s tick x, Matrix t r p I s tick x → P s tick x)
    (pos : s = if i < 2 then block 229408 (p+1) i else block 229400 (p+1) (i-2))
    (more : Checks P s.issue q) :
    Checks P s (Tree.cp t.1 ((I+1)%3) i q) := by
  subst s
  refine emit rfl (fun _ ev => vis _ _ _ (.copy hi ev)) ?_ (fun _ _ => more)
  rintro _ _ _ _ rfl
  rfl

theorem query (vis : ∀ s tick x, Matrix t r p I s tick x → P s tick x)
    (more : ∀ s, Checks P s q) : Checks P s (Tree.queryStage k t.1 r ((I+1)%3) p q) := by
  refine load (by decide) vis (fun _ => load (by decide) vis ?_)
  refine allBatch (fun _ hi _ rest _ => load hi vis rest) ?_
  intro s
  refine arrive (by decide) (wait (by decide) (fence (fence (cp (by decide) vis rfl
    (cp (by decide) vis rfl (commit (by unfold Bank.Cell; decide) vis ?_))))))
  refine arrive (by decide) (wait (by decide) (fence (fence ?_)))
  refine batch (pos := block 229400 (p+1)) ?_ (commit (by unfold Bank.Cell; decide) vis (more _))
  intro j hj _ rest
  exact cp (by omega) vis (by rw [ite_eq_right (by omega),Nat.add_sub_cancel_left]) rest

end Checks
end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Checks.query
