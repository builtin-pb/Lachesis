import Proofs.Kit.Cut
import Kernels.FA4SplitContext.FValue

/-! # No object appears from a chain of reads, updates and copies -/
namespace Lachesis.FA4SplitContext.Numeric
open Front Exec
open Dispatch (Location)
variable {S : Launches} {c : Call} {p f a : Launched} {H : History c S p f a}
  {w r : H.E} {l : Location}

inductive Data : Location → Prop where
  | heap (x j : Nat) : Data (none,.heap x j)
  | shared (x j : Nat) : 316 ≤ j → (j < 2368 ∨ 2384 ≤ j) →
      Data (some 1,.byte "__dynamic_shmem__0" (some (x,none)) j)

def Link (H : History c S p f a) (w : H.E) :=
  (H.X.wv w).obj → ∃ r, (r = w ∨ H.X.Before r w) ∧ H.X.Reads r ∧
    (H.X.rv r).obj ∧ ∀ l, H.X.In r l → Data l

def Links (H : History c S p f a) :=
  ∀ ⦃w l⦄, H.X.Writes w → ¬H.X.IsInit w → H.X.In w l → Data l → Link H w

theorem initial (hw : H.X.IsInit w) (hit : H.X.In w l) (data : Data l) :
    (H.X.wv w).obj = false := by
  obtain ⟨x,v,ev⟩ := hw
  rw [In,fp,ev,List.mem_singleton] at hit
  subst x
  rw [wv,ev,H.graph.initial_value ev]
  cases data with
  | heap m b =>
    change (match S.init m b with | some n => Val.num n.val | none => .leftover).obj = false
    split <;> rfl
  | shared =>
    simp only [Launches.prog,Option.bind_some,H.launches]
    rfl

theorem source (A : Links H) (wr : H.X.Writes w) (hit : H.X.In w l) (data : Data l) :
    (H.X.wv w).obj = false := by
  classical
  by_cases init : H.X.IsInit w
  · exact initial init hit data
  let B := {z : H.E // ¬H.X.IsInit z}
  have : Finite B := H.graph.finite_noninitial.to_subtype
  let R : B → B → Prop := fun z y => H.X.Before z.val y.val
  have : IsTrans B R := ⟨fun _ _ _ h g => Relation.TransGen.trans h g⟩
  have : Std.Irrefl R := ⟨fun z => H.ok.noThinAir z.val⟩
  let bad : Set B := {z | H.X.Writes z.val ∧ (H.X.wv z.val).obj ∧ ∃ b, H.X.In z.val b ∧ Data b}
  by_contra! obj
  have yes : (H.X.wv w).obj := Bool.eq_true_of_not_eq_false obj
  obtain ⟨z,⟨writes,ho,b,inb,db⟩,least⟩ :=
    (Finite.wellFounded_of_trans_of_irrefl R).has_min bad ⟨⟨w,init⟩,wr,yes,l,hit,data⟩
  obtain ⟨y,step,reads,oy,all⟩ := A writes z.property inb db ho
  obtain ⟨u,d,rf,eq⟩ := (H.ok.wf.rv_wf y reads).object_source oy
  obtain ⟨wu,_,hu,hy⟩ := H.ok.wf.rf_wf _ _ _ rf
  rw [← eq] at oy
  have ni : ¬H.X.IsInit u := by
    intro ini
    rw [initial ini hu (all _ hy)] at oy
    contradiction
  apply least ⟨u,ni⟩ ⟨wu,oy,d,hu,all _ hy⟩
  have before : H.X.Before u y := .single (.inr (.inr ⟨d,rf⟩))
  rcases step with rfl|step
  · exact before
  exact before.trans step

end Lachesis.FA4SplitContext.Numeric
#print axioms Lachesis.FA4SplitContext.Numeric.source
