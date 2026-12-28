import Kernels.FA4SplitContext.MatrixProgressLocal

/-! # Lane-local work redistributing the transpose and writing the log -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Soft (Pulse Prefix Missing)
open Soft.Link (Lane)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a} {t u : S.Thread}
  {xs : List (Entry Location)} {xs' : S.Thread → List (Entry Location)} {group : S.Thread → Prop}
  {i j k m n x d : Nat} {lo hi : S.Thread → Nat} {y : Entry Location}
open Corr.Fix (Block turns)
open Soft.Link
variable {B : Block c} {h : Nat}
open Corr.Fix
variable {Z : Packed} {q : KLaunch} {w z : Nat} {F : Nat → Final} {e : Env Reg Location}

def Plain (e : Env Reg Location) (y : Entry Location) := Local e y ∧ y.meets=0

theorem Plain.zero (h : ∀ y ∈ xs, Plain e y) : meetings xs=0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have zero := (h a List.mem_cons_self).2
    have rest := ih (by intro y hy;exact h y (List.mem_cons_of_mem _ hy))
    rw [meetings,List.map_cons,List.sum_cons,zero,Nat.zero_add]
    exact rest

theorem Plain.load {pc v n : Nat} {a b : List Location} : Plain e (twins pc a b v n) :=
  ⟨Local.twin,rfl⟩
theorem Plain.put {pc v n : Nat} {a b : List Location} : Plain e (pairOut pc a b v n) :=
  ⟨Local.pair,rfl⟩
theorem Plain.log {pc : Nat} {a : List Location} {allow} : Plain e (Combine.store pc a allow) :=
  ⟨Local.single,rfl⟩
theorem Plain.advance {pc : Nat} {a : List Location} {n} : Plain e (Tile.release pc a n) :=
  ⟨Local.arrive,rfl⟩

private theorem emit : ∀ y ∈ B.emit q w h j Z, Plain e y := by
  simp only [Block.emit,Block.stripe,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,Plain.put,and_true]

private theorem later : ∀ y ∈ B.later q w h j Z, Plain e y := by
  unfold Block.later
  split
  · exact emit
  simp

theorem redistribution : ∀ y ∈ B.distribution q z w h Z, Plain e y := by
  simp only [Block.distribution,List.forall_mem_append]
  iterate 7 refine And.intro ?_ later
  constructor
  · intro y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact Plain.load
  rw [Block.firstRow]
  split
  · refine List.forall_mem_append.mpr ⟨?_,emit⟩
    simp only [Block.deferred,pickUp,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,Plain.load,and_true]
  simp

theorem logging : ∀ y ∈ B.logs q w z F, Plain e y := by
  simp only [Block.logs,Block.putLog]
  split_ifs <;> simp only [List.forall_mem_cons,List.forall_mem_append,List.not_mem_nil,
    false_implies,implies_true,Plain.log,Plain.advance,and_true,true_and]

variable {ys : S.Thread → List (Entry Location)}

theorem Reached.plain (R : Reached σ group xs' lo) (T : Team σ group xs')
    (ready : ∀ ⦃t⦄, group t → (Gate.phases σ.H).Filled t.2.1.val 0)
    (sp : ∀ ⦃t⦄, group t → ys t <+: (xs' t).drop (lo t))
    (len : ∀ ⦃t⦄, group t → hi t=lo t+(ys t).length)
    (steps : ∀ ⦃t⦄, group t → ∀ y ∈ ys t, Plain (S.prog.env t) y) :
    Reached σ group xs' hi := by
  refine R.chunk T ready sp len ?_ (fun _ ht y hy => (steps ht y hy).1)
  intro t u ht hu _ _
  rw [Plain.zero (steps ht),Plain.zero (steps hu)]

end Lachesis.FA4SplitContext.Tile.Matrix.Progress
