import Kernels.SpeculativeTree.ChunkAddress

/-! # The chosen replies to the active thread's sole input vector -/
namespace Lachesis.SpeculativeTree.Chunk
open Front

variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  {x : Batch} {a a' : Tensor} {i i' : Nat} {f g : Nat → Val} {y z : Val}

theorem four_ne_single {ls : List Location} :
    fourRead (S:=S) x t a i f ≠ ⟨[[.acc ⟨ls,.read .weak .ret y⟩]],[]⟩ := by
  intro h
  have := congrArg (fun (r : Record) => (r.own.headD []).length) h
  exact Nat.noConfusion (show 3 = 0 by exact Nat.succ.inj this)

variable (H : History S programs n calls)
include H

private theorem meta_ne_parameter {p : Var} {o m : Nat}
    (hi : i < (calls (t.1.val/3)).length .metadata) :
    metaRead (S:=S) (calls (t.1.val/3)) t i y ≠ argumentRead (S:=S) t.1 p o m z := by
  intro e
  simp only [metaRead,argumentRead,StepOut.mk.injEq,List.cons.injEq,Ev.acc.injEq,
    Access.mk.injEq,Op.read.injEq,and_true,true_and] at e
  have := congrArg (fun xs => xs[0]?) e.1
  cases m <;> simp [arrayBytes,paramBytes] at this
  obtain ⟨l,_,_,_,_,hl⟩ := H.array_heap t.1 .metadata
  exact Loc.noConfusion ((hl _ (Nat.mul_lt_mul_of_pos_left hi (by decide : 0 < 8))).symm.trans this)

private theorem meta_inj (hi : i < (calls (t.1.val/3)).length .metadata)
    (hi' : i' < (calls (t.1.val/3)).length .metadata)
    (e : metaRead (S:=S) (calls (t.1.val/3)) t i y =
       metaRead (S:=S) (calls (t.1.val/3)) t i' z) :
    i = i' ∧ y = z := by
  simp only [metaRead,StepOut.mk.injEq,List.cons.injEq,Ev.acc.injEq,
    Access.mk.injEq,Op.read.injEq,and_true,true_and] at e
  have same := congrArg (fun xs => xs[0]?) e.1
  simp [arrayBytes] at same
  have ha : 8*i < (calls (t.1.val/3)).bytes .metadata :=
    Nat.mul_lt_mul_of_pos_left hi (by decide)
  have hb : 8*i' < (calls (t.1.val/3)).bytes .metadata :=
    Nat.mul_lt_mul_of_pos_left hi' (by decide)
  have eq := ((H.byte_eq_iff (κ:=t.1) (ν:=t.1) ha hb).mp
    (congrArg _ (congrArg (fun l => (some t.1.val,l)) same))).2.1
  exact ⟨by omega,e.2⟩

theorem four_inj (ha : a = .target ∨ a = .draft) (ha' : a' = .target ∨ a' = .draft)
    (hi : i + 4 ≤ (calls (t.1.val/3)).length a) (hi' : i + 4 ≤ (calls (t.1.val/3)).length a')
    (e : fourRead (S:=S) (calls (t.1.val/3)) t a i f =
       fourRead (S:=S) (calls (t.1.val/3)) t a' i g) :
    a = a' ∧ ∀ j < 4, f j = g j := by
  let bytes := fun a j => arrayBytes (S:=S) S.launches[t.1].ℓ (calls (t.1.val/3)) t a (4*(i+j)) 4
  let elems := fun a (f : Nat → Val) =>
    ([.acc ⟨bytes a 0,.read .weak .ret (f 0)⟩,.acc ⟨bytes a 1,.read .weak .ret (f 1)⟩,
      .acc ⟨bytes a 2,.read .weak .ret (f 2)⟩,.acc ⟨bytes a 3,.read .weak .ret (f 3)⟩] :
      List (Ev Location))
  have h : elems a f = elems a' g := congrArg (fun (r : Record) => r.own.headD []) e
  simp only [elems,List.cons.injEq,Ev.acc.injEq,Access.mk.injEq,Op.read.injEq,
    and_true,true_and] at h
  have same := congrArg (fun xs => xs[0]?) h.1.1
  simp [bytes,arrayBytes] at same
  have la : 4*i < (calls (t.1.val/3)).bytes a := by
    rw [Batch.bytes,show a.width = 4 by rcases ha with rfl|rfl <;> rfl]; omega
  have lb : 4*i < (calls (t.1.val/3)).bytes a' := by
    rw [Batch.bytes,show a'.width = 4 by rcases ha' with rfl|rfl <;> rfl]; omega
  refine ⟨((H.byte_eq_iff (κ:=t.1) (ν:=t.1) la lb).mp
    (congrArg _ (congrArg (fun l => (some t.1.val,l)) same))).1,?_⟩
  intro j hj
  interval_cases j
  · exact h.1.2
  · exact h.2.1.2
  · exact h.2.2.1.2
  · exact h.2.2.2.2

variable (ht : t.1.val%3 = 1)
include ht

theorem meta_lt (i : Nat) (hi : i < 2) :
    3*batch (calls (t.1.val/3)) t + i < (calls (t.1.val/3)).length .metadata := by
  have := (bounds H ht).1
  have := (H.inputs t.1).sizes.2.1
  rw [Batch.length]
  omega

theorem arg_ok (p : Var) (v : Nat) :
    Allow (S:=S) (calls (t.1.val/3)) t (argumentRead (S:=S) t.1 p 0 p.size (.num v)) := by
  constructor
  · intro _ _ _ _ _ h; cases h
  · intro _ _ i hi y e
    exact (meta_ne_parameter H (t:=t) (meta_lt H ht i hi) e.symm).elim
  · intro _ _ _ _ a _ f e
    exact (four_ne_single (x:=calls (t.1.val/3)) (t:=t) (a:=a) (f:=f) e.symm).elim

theorem meta_ok (i : Nat) (hi : i < 2)
    (active : base (chunk (calls (t.1.val/3)) t) t.2.2.val < (calls (t.1.val/3)).vocab) :
    let x := calls (t.1.val/3)
    let b := batch x t
    ∀ y, Allow (S:=S) x t (metaRead (S:=S) x t (3*b+i) y) ↔
        y = .num (if i = 0 then row x b*x.vocab else (path x b).accepted.length) := by
  intro x b y
  constructor
  · exact fun h => h.metadata active i hi _ rfl
  · rintro rfl
    constructor
    · intro _ _ _ _ _ h; cases h
    · intro _ _ j hj z e
      obtain ⟨eq,he⟩ := meta_inj H (t:=t) (meta_lt H ht i hi) (meta_lt H ht j hj) e
      obtain rfl := Nat.add_left_cancel eq
      exact he.symm
    · intro _ _ _ _ a _ f e
      exact (four_ne_single (x:=x) (t:=t) (a:=a) (f:=f) e.symm).elim

theorem four_ok (a : Tensor) (ha : a = .target ∨ a = .draft)
    (active : base (chunk (calls (t.1.val/3)) t) t.2.2.val < (calls (t.1.val/3)).vocab) :
    let x := calls (t.1.val/3)
    let b := batch x t
    let c := chunk x t
    let u := t.2.2.val
    Follows (S:=S) t.1 (Allow (S:=S) x t)
      (fourRead (S:=S) x t a (arrayIndex x b c u) (tokens x b c u a)) := by
  intro x b c u
  obtain ⟨hb,hc,hu⟩ := bounds H ht
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro _ _ _ _ _ _ _ e
    exact (four_ne_single (x:=x) (t:=t) (a:=a) (i:=arrayIndex x b c u) (f:=tokens x b c u a) e).elim
  · intro _ _ _ e; cases e
  · intro _ _ _ _ _ e; cases e
  · intro _ _ _ _ _ e
    exact (four_ne_single (x:=x) (t:=t) (a:=a) (i:=arrayIndex x b c u)
      (f:=tokens x b c u a) e).elim
  · intro _ _ _ _ a' ha' f e j hj
    obtain ⟨rfl,eq⟩ := four_inj H (t:=t) ha ha'
      (index_lt (H.inputs t.1) hb hc hu active ha)
      (index_lt (H.inputs t.1) hb hc hu active ha') e
    exact (eq j hj).symm

end Lachesis.SpeculativeTree.Chunk
