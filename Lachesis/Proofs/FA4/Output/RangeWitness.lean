import Proofs.FA4.Output.Soft
import Proofs.FA4.Output.Statement
import Proofs.Kit.Value.Chain

/-!
# The row-size premise matters for finiteness

One unmasked score of 2 and a positive finite scale of 2^127 overflow the
separate multiplication at K:2164. The centered FMA therefore adds −∞ to
an exact finite product. Both exponential paths and the entire sum give
+0, so K:4681 and K:5443 select −∞ regardless of the other LSE operand.

This checks the arithmetic relations used by the invariant. It does not
construct an execution or identify the final write.
-/

namespace Lachesis.FA4.Out

open Softmax
open Lachesis.Float (f16 f32)

private theorem gives (o : AluOp) (xs : List Nat) (n : Nat)
    (hu : o.unspec xs = none) (ha : o.apply xs = n) (w : Nat) : o.gives xs w ↔ w = n := by
  simp only [AluOp.gives,hu,ha,beq_iff_eq]

private theorem image₂ (o : AluOp) (x y n : Nat)
    (hu : o.unspec [x,y] = none) (ha : o.apply [x,y] = n) :
    o.image [{x},{y}] = {n} := by
  ext w
  simp [AluOp.image,List.forall₂_cons_left_iff,gives o _ n hu ha]

private theorem image₃ (o : AluOp) (x y z n : Nat)
    (hu : o.unspec [x,y,z] = none) (ha : o.apply [x,y,z] = n) :
    o.image [{x},{y},{z}] = {n} := by
  ext w
  simp [AluOp.image,List.forall₂_cons_left_iff,gives o _ n hu ha]

private def masked (k : Nat) : Nat := if k = 0 then 0x40000000 else 0xff800000

private theorem peak (old m : Nat) : Peak true old masked m ↔ m = 0x40000000 := by
  have chain (a j : Nat) :
      arm AluOp.image true {old} (fun k => {masked k}) a j = {masked a} := by
    induction j with
    | zero =>
      rw [arm,ite_eq_right (by simp),show masked (2*a) = masked a by simp [masked],
        show masked (2*a+1) = 0xff800000 from rfl]
      unfold masked
      split <;> exact image₂ _ _ _ _ rfl rfl
    | succ j ih =>
      rw [arm,ih,show masked (8*(j+1)+2*a) = 0xff800000 by simp [masked],
        show masked (8*(j+1)+2*a+1) = 0xff800000 from rfl]
      unfold masked
      split <;> exact image₃ _ _ _ _ _ rfl rfl
  simp only [Peak,peakArgs,chain,image₂ (pick 2) (masked 0) (masked 1) 0x40000000 rfl rfl,
    image₃ (pick 3) 0x40000000 (masked 2) (masked 3) 0x40000000 rfl rfl,Set.mem_singleton_iff]

private theorem first_center (m a n : Nat) :
    Center true 0x7f000000 masked 0xff800000 m a n ↔
      m = 0x40000000 ∧ a = 0x3f800000 ∧ n = 0xff800000 := by
  simp [Center,peak,show sanitize AluOp.apply id 0x40000000 = 0x40000000 from rfl,
    gives (single .mul) [0x7f000000,0x40000000] 0x7f800000 rfl rfl,
    gives (single .sub) [0,0x7f800000] 0xff800000 rfl rfl,and_assoc]

private theorem expand_zero (p q : Nat) : Expand (dup 0xff800000) p q ↔ p = 0 ∧ q = 0 := by
  have cubic : (packed .fma).image (Graph.horner AluOp.image (fun c => {dup c}) {dup 0}) =
      {dup 0x3f800000} := by
    simp only [Graph.horner,
      image₃ (packed .fma) (dup 0x3d9df09d) (dup 0) (dup 0x3e6906a4) (dup 0x3e6906a4) rfl rfl,
      image₃ (packed .fma) (dup 0x3e6906a4) (dup 0) (dup 0x3f31f519) (dup 0x3f31f519) rfl rfl,
      image₃ (packed .fma) (dup 0x3f31f519) (dup 0) (dup 0x3f800000) (dup 0x3f800000) rfl rfl]
  simp only [Expand,
    show element (dup 0xff800000) 0 = 0xff800000 from rfl,
    show element (dup 0xff800000) 1 = 0xff800000 from rfl,
    gives (pick 2) [0xff800000,0xc2fe0000] 0xc2fe0000 rfl rfl,exists_eq_left,exists_and_left,
    gives (packed .add .rm) [cat 32 0xc2fe0000 0xc2fe0000,dup 0x4b400000] (dup 0x4b3fff81) rfl rfl,
    gives (packed .sub) [dup 0x4b3fff81,dup 0x4b400000] (dup 0xc2fe0000) rfl rfl,
    gives (packed .sub) [cat 32 0xc2fe0000 0xc2fe0000,dup 0xc2fe0000] (dup 0) rfl rfl,
    cubic,Set.mem_singleton_iff]
  rfl

private theorem pair_zero (k p q : Nat) :
    Softmax.Pair 0x7f000000 masked 0xff800000 k p q ↔ p = 0 ∧ q = 0 := by
  have fma : ∀ u, (packed .fma).gives
      [cat 32 (masked (2*k+1)) (masked (2*k)),dup 0x7f000000,dup 0xff800000] u ↔ u = dup 0xff800000 := by
    rw [show masked (2*k+1) = 0xff800000 from rfl]
    unfold masked
    split <;> exact gives _ _ _ rfl rfl
  have ex (w : Nat) : Float.Holds .ex2 true [0xff800000] w ↔ w = 0 := by
    change w < 2 ^ 32 ∧ w = 0 ↔ w = 0
    exact ⟨And.right, by rintro rfl; exact ⟨by decide,rfl⟩⟩
  simp only [Softmax.Pair,fma,exists_eq_left]
  split
  · exact expand_zero p q
  · exact and_congr (ex p) (ex q)

private theorem sum_zero {P : Nat → Nat} (hp : ∀ k < 64, P (2*k) = 0 ∧ P (2*k+1) = 0)
    (prev a z : Nat) : RowSum true prev a P z ↔ z = 0 := by
  let pairs := fun k => ({cat 32 (P (2*k+1)) (P (2*k))} : Set Nat)
  have leaf (k : Nat) (hk : k < 64) : pairs k = {0} := by
    dsimp only [pairs]
    rw [(hp k hk).1,(hp k hk).2]
    rfl
  have add := image₂ (packed .add) 0 0 0 rfl rfl
  have chain (seed : Set Nat) (u : Nat) (hu : u < 4) (j : Nat) (hj : j ≤ 15) :
      Sum.chain AluOp.image true seed pairs u j = {0} := by
    induction j with
    | zero => exact leaf u (by omega)
    | succ j ih => rw [Sum.chain,ih (by omega),leaf _ (by omega),add]
  have inputs (seed : Set Nat) : Sum.inputs AluOp.image true seed pairs = [{0},{0}] := by
    simp only [Sum.inputs,chain seed 0 (by decide) 15 le_rfl,chain seed 1 (by decide) 15 le_rfl,
      chain seed 2 (by decide) 15 le_rfl,chain seed 3 (by decide) 15 le_rfl,add]
  change (∃ y, y ∈ (packed .add).image
    (Sum.inputs AluOp.image true (Sum.initial AluOp.image {prev} {a} {0}) pairs) ∧
    (single .add).gives [element y 0,element y 1] z) ↔ _
  simp only [inputs,add,Set.mem_singleton_iff,exists_eq_left]
  exact gives _ _ _ rfl rfl _

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
/-- All Q elements are 1/64 and all K elements of the only unmasked key are 1.
The first operand of the final select is immaterial. -/
theorem range_witness :
    let x : Numerics.Key := ⟨.tc,f16,f16,f32,f32,16,Env.b300,none,false⟩
    let scores := fun j : Nat => if j = 0 then 0x40000000 else 0xff800000
    let test := AluOp.fsetp ⟨true,false,true,false⟩ f32 false 1
    (f16.ex false 0x2400).fin ∧ (f16.ex false 0x3c00).fin ∧ (f32.ex false 0x7f000000).pos ∧
    (val f16 0x2400 = 1 / 64 ∧ val f16 0x3c00 = 1 ∧ val f32 0x7f000000 = 2 ^ 127) ∧
    Numerics.chain (Numerics.dot x Numerics.blackwell [] []) (fun _ => 0x2400) (fun _ => 0x3c00) 0 8 =
      some 0x40000000 ∧
    (∀ m a n, Center true 0x7f000000 scores 0xff800000 m a n ↔
      m = 0x40000000 ∧ a = 0x3f800000 ∧ n = 0xff800000) ∧
    (∀ k p q, Softmax.Pair 0x7f000000 scores 0xff800000 k p q ↔ p = 0 ∧ q = 0) ∧
    (∀ P : Nat → Nat, (∀ k < 64, P (2*k) = 0 ∧ P (2*k+1) = 0) → ∀ z, RowSum true 0 0x3f800000 P z ↔ z = 0) ∧
    Front.cmpOp "ne" false (.f f32 1) 1 = pure test ∧
    (∀ y p w, test.gives [0,0] p → AluOp.selp.gives [y,0xff800000,p] w → w = 0xff800000) ∧
    (f32.ex false 0xff800000).fin = false := by
  refine ⟨rfl,rfl,rfl,?_,rfl,first_center,pair_zero,fun _ hp => sum_zero hp _ _,rfl,?_,rfl⟩
  · have hq : f16.ex false 0x2400 = .num false 1024 1 (-16) := rfl
    have hk : f16.ex false 0x3c00 = .num false 1024 1 (-10) := rfl
    have hs : f32.ex false 0x7f000000 = .num false (2^23) 1 104 := rfl
    norm_num [val,hq,hk,hs,Float.Ex.toRat]
  intro y p w hp hw
  change (p == 0) = true at hp
  rw [beq_iff_eq] at hp
  subst p
  exact (gives .selp [y,0xff800000,0] 0xff800000 rfl rfl w).mp hw

open Lachesis.Front (KLaunch KDecoded Loc)

/-- Applied directly to the invariant's computation, one unmasked score
of 2 and a scale of 2^127 force the zero sum, independently of the
register tape and the scores in the masked tail. -/
theorem Softmax.Computed.overflow {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
    {f : Profile ℓ runs} {t : Thread ℓ} {c : Nat} {b : Matrix.Block ℓ c}
    {x : ThreadTape d runs t} {i old prev m a n z w : Nat} {S P : Nat → Nat}
    (h : Computed b f x i S old prev m a n z w P)
    (hk : seqK ℓ = 1) (hs : arg ℓ 9 0 4 = 0x7f000000) (hS : S 0 = 0x40000000) :
    m = 0x40000000 ∧ n = 0xff800000 ∧ (∀ k < 64, P (2*k) = 0 ∧ P (2*k+1) = 0) ∧ z = 0 := by
  unfold seqK at hk
  have hkeys : keys ℓ = 1 := by rw [keys,keyBlocks,hk]; rfl
  have hz : b.z = 0 := by have := b.hz; omega
  have hm : Softmax.score ℓ true S = masked := by
    funext j
    cases j <;> simp [Softmax.score,masked,hk,hkeys,hS]
  obtain ⟨he,hc,_,hp,ht,_⟩ := h
  rw [Entry,ite_eq_left hz] at he
  simp only [hz,beq_self_eq_true,hs,hm,he.1] at hc hp ht
  obtain ⟨hmax,_,hoff⟩ := (first_center m a n).mp hc
  rw [hoff] at hp
  have hP (k : Nat) (hk' : k < 64) := (pair_zero k _ _).mp (hp k hk').1
  exact ⟨hmax,hoff,hP,(sum_zero hP _ _ _).mp ht⟩

#print axioms range_witness
#print axioms Softmax.Computed.overflow

end Lachesis.FA4.Out
