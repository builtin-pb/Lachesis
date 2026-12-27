import Kernels.SparseAttention.ScaleCode

/-! # A strip of 16 packed FP32 products -/

namespace Lachesis.SparseAttention.Scale
open Front Lachesis.Flow

/-- The low registers (including the multiplier in 700) are never
overwritten. The source and destination registers are also disjoint. -/
structure Filled (r m : Nat) (x p : Nat → Nat) (live b : Regs) : Prop where
  old : ∀ s v, live.lookup s = some v → b.lookup s = some v
  input : ∀ i < 32, b.lookup (src r i) = some (x i)
  output : ∀ i < 2*m, b.lookup (dst r i) = some (word p i)

variable {r l u a y : Nat} {b base : Regs} {x p : Nat → Nat}

def writePair (r l y c : Nat) (b : Regs) : Regs :=
  (dst r (2*l+1),bits y 32 32)::(dst r (2*l),bits y 0 32)::
    (tmp r l+1,y)::(tmp r l,c)::b

theorem Filled.step (F : Filled r l x p base b) (bound : ∀ i v, base.lookup i = some v → i ≤ r)
    (c y : Nat) :
    Filled r (l+1) x (Function.update p l y) base (writePair r l y c b) := by
  have keep (i : Nat) (hi : i < tmp r l) : (writePair r l y c b).lookup i = b.lookup i := by
    unfold writePair
    have ne : ∀ j, tmp r l ≤ j → (i == j) = false := fun j hj => beq_eq_false_iff_ne.mpr (by omega)
    rw [List.lookup_cons, ne _ (by unfold dst tmp; omega)]
    simp only
    rw [List.lookup_cons, ne _ (by unfold dst tmp; omega)]
    simp only
    rw [List.lookup_cons,ne _ (by omega)]
    simp only
    rw [List.lookup_cons,ne _ le_rfl]
  constructor
  · intro i v hv
    rw [keep i (by have := bound i v hv; unfold tmp; omega)]
    exact F.old i v hv
  · intro i hi
    rw [keep (src r i) (by unfold src tmp; omega)]
    exact F.input i hi
  · intro i hi
    by_cases h : i < 2*l
    · rw [keep (dst r i) (by unfold dst tmp; omega),F.output i h]
      unfold word
      rw [Function.update_of_ne (by omega : i/2 ≠ l)]
    rcases (by omega : i = 2*l ∨ i = 2*l+1) with rfl | rfl
    · have ne : dst r (2*l) ≠ dst r (2*l+1) := by unfold dst tmp; omega
      simp only [writePair,List.lookup_cons,beq_eq_false_iff_ne.mpr ne,beq_self_eq_true,
        word,show 2*l/2 = l by omega,Function.update_self,show 2*l%2 = 0 by omega]
    · simp only [writePair,List.lookup_cons,beq_self_eq_true,word,
        show (2*l+1)/2 = l by omega,Function.update_self,show (2*l+1)%2 = 1 by omega]

def First (x : Nat → Nat) (a : Nat) (p : Nat → Nat) (l : Nat) : Prop :=
  ∀ j < l, Output.times.gives [cat 32 (x (2*j+1)) (x (2*j)),cat 32 a a] (p j)

theorem First.step (H : First x a p l)
    (hy : Output.times.gives [cat 32 (x (2*l+1)) (x (2*l)),cat 32 a a] y) :
    First x a (Function.update p l y) (l+1) := by
  intro j hj
  by_cases h : j = l
  · subst j; rwa [Function.update_self]
  rw [Function.update_of_ne h]
  exact H j (by omega)

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m count : Nat}
  {next : (Nat → Nat) → Tree}

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem products (h : Setup k d) (g : Group u)
    (lim : ∀ i v, base.lookup i = some v → i ≤ 701+97*u)
    (factor : base.lookup 700 = some (cat 32 a a))
    (F : Filled (701+97*u) l x p base b) (H : First x a p l) (lens : l+count = 15)
    (cont : ∀ p' b', Filled (701+97*u) 16 x p' base b' →
      Walk (env k d t) n (732+53*u) m b' (next p')) :
    Walk (env k d t) (n+3+3*count) (684+53*u+3*l) m b
      (Tree.remember (Multiplied x a) next) := by
  have T := h.ofText t
  have u8 := g.small
  induction count generalizing b l p with
  | _ =>
    obtain ⟨a0,a1,a2⟩ := g.pairs l (by omega)
    have A := F.old 700 _ factor
    have fresh : 700 ≠ tmp (701+97*u) l := by unfold tmp; omega
    simp only [Nat.mul_succ,Nat.mul_zero,Nat.add_zero]
    refine Go.alu T (by rw [Nat.blt_eq]; unfold Site.length; omega) a0
      (Walk.valsPair (F.input (2*l) (by omega)) (F.input (2*l+1) (by omega))) rfl rfl
      (w := cat 32 (x (2*l+1)) (x (2*l))) rfl ?_
    have B : ((tmp (701+97*u) l,cat 32 (x (2*l+1)) (x (2*l)))::b).lookup 700 =
        some (cat 32 a a) := by rw [List.lookup_cons,beq_eq_false_iff_ne.mpr fresh]; exact A
    have v1 := Walk.valsPair (x := Src.reg (tmp (701+97*u) l)) (y := Src.reg 700)
      (b := (tmp (701+97*u) l,cat 32 (x (2*l+1)) (x (2*l)))::b)
      (u := cat 32 (x (2*l+1)) (x (2*l))) (by simp [opd]) (v := cat 32 a a) B
    have j1 : Nat.blt (684+53*u+3*l+1) Site.length = true := by rw [Nat.blt_eq]; unfold Site.length; omega
    have j2 : Nat.blt (684+53*u+3*l+2) Site.length = true := by rw [Nat.blt_eq]; unfold Site.length; omega
    first
    | refine Walk.remember h j1 a1 v1 rfl (Output.times_total _) fun y hy => ?_
      have fin : l+1 = 16 := by omega
      have step := H.step hy
      rw [fin] at step
      refine ⟨_,step,?_⟩
      refine Go.unpack T j2 a2 (v := y) (by simp [opd]) ?_
      have go := F.step lim (cat 32 (x (2*l+1)) (x (2*l))) y
      rw [fin] at go
      rw [show 684+53*u+3*l+2+1 = 732+53*u by omega]
      exact cont _ _ go
    | refine Go.any T j1 a1 v1 rfl (Output.times_total _) fun y hy => ?_
      refine Go.unpack T j2 a2 (v := y) (by simp [opd]) ?_
      rw [show 684+53*u+3*l+2+1 = 684+53*u+3*(l+1) by omega]
      rename_i count ih
      exact ih (F.step lim (cat 32 (x (2*l+1)) (x (2*l))) y) (H.step hy) (by omega)

end Lachesis.SparseAttention.Scale
