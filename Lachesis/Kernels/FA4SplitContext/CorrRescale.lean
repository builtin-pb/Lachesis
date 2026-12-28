import Kernels.FA4SplitContext.CorrStage
import Kernels.FA4SplitContext.SoftTensor
import Kernels.FA4Causal.RulesMeet
import Kernels.FA4Causal.Lanes

/-! # The rescale choice for a single accumulator cell

When the ballot is zero, none of the 32 comparisons succeeded. Otherwise
the lane writes all 128 mul results, even for factors that did not vote.
The result for either branch has precisely the causal proof's semantics. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare
open Dispatch (Record Location)
open FA4Causal (Rescaled below1 G ballot_lt)
open FA4Causal.V (pack_parts two G_lt)
variable {u d j pc m addr a f z : Nat} {v : Nat → Nat} {ks zs : List Nat}
  {r : Record} {ls : List Location} {e : Env Reg Location}

theorem Factors.omitted (F : Factors) (hz : F.mask u=0) (i : Fin 32) (w : Nat) :
    Rescaled (F.factor i) w w := by
  simp only [mask,votes,Nat.mod_eq_of_lt (ballot_lt _)] at hz
  right
  refine ⟨rfl,?_⟩
  by_contra no
  let ins : Offers := fun j => some ⟨3567+232*u,F.need j⟩
  have yes : F.need i = 1 := by
    change (if below1 (F.factor i) then 1 else 0) = 1
    simp [Bool.eq_true_of_not_eq_false no]
  have mem : i ∈ (List.finRange 32).filter fun k => (ins k).any (·.arg != 0) :=
    List.mem_filter.2 ⟨List.mem_finRange i,by simp [ins,yes]⟩
  have pos : ∀ l : List (Fin 32), ∀ a : Nat, i ∈ l ∨ 0 < a →
      0 < l.foldl (fun a k => a+2^k.val) a := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      intro a _
      exact ih _ (.inr ((Nat.two_pow_pos _).trans_le (Nat.le_add_left _ _)))
  exact (pos _ 0 (.inl mem)).ne' hz

private theorem choose (prods : List.Forall₂ (product v f) ks zs)
    (get : ks[j]? = some a) (hd : d<2) :
    ∃ z, product v f a z ∧ (zs.flatMap unpack)[2*j+d]?=some (bits z (32*d) 32) := by
  induction prods generalizing j with
  | nil => simp at get
  | cons prod _ ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at get
      subst a
      exact ⟨_,prod,by rcases show d=0 ∨ d=1 by omega with rfl|rfl <;> rfl⟩
    | succ j =>
      rw [List.getElem?_cons_succ] at get
      rw [show 2*(j+1)+d=2*j+d+1+1 by omega]
      exact ih get

private theorem packed (x y : Nat) :
    bits (pair x y) 0 32 = x%2^32 ∧ bits (pair x y) 32 32 = y%2^32 :=
  pack_parts ((gives_apply rfl).2 rfl)

private theorem single (prod : product v f j z)
    (lt : f<2^32) (fit : v (2*j+d)<2^32) (hd : d<2) :
    G .mul [v (2*j+d),f] (bits z (32*d) 32) := by
  have lane := two prod hd
  simp only [List.map_cons,List.map_nil] at lane
  rcases show d=0 ∨ d=1 by omega with rfl|rfl
  · rw [Nat.add_zero] at fit
    rw [Nat.mul_zero,(packed ..).1,(packed ..).1,Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt lt] at lane
    exact lane
  rw [Nat.mul_one,(packed ..).2,(packed ..).2,Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt lt] at lane
  exact lane

theorem performed (shape : (rescaled e pc addr ls v f).shape m r)
    (len : ls.length=16) (hi : d<16)
    (lt : f<2^32) (fit : v d<2^32) :
    G .mul [v d,f] (writeCell r d) := by
  obtain ⟨zs,prods,h⟩ := shape
  obtain ⟨z,prod,hit⟩ := choose prods (a:=d/2) (j:=d/2)
    (by simp [show d/2<8 by omega]) (d:=d%2) (by omega)
  have eq : 2*(d/2)+d%2=d := by omega
  have mul := single prod lt (d:=d%2) (by rwa [eq]) (by omega)
  rw [eq] at mul hit
  obtain ⟨post,u,rfl⟩ := tensor_issued h
  convert mul using 1
  apply writeCell_eq
  obtain ⟨hl,hz⟩ := List.getElem?_eq_some_iff.mp hit
  simp only [List.getElem?_cons_zero,Option.bind_some]
  rw [List.getElem?_eq_getElem (by simp [len,hi]; simpa using hl)]
  simp [hz]
  exact G_lt mul

end Lachesis.FA4SplitContext.Corr.Fix
#print axioms Lachesis.FA4SplitContext.Corr.Fix.performed
