import Kernels.FA4SplitContext.W15Counted
import Proofs.Kit.RegisterRound

/-! # One register adjustment per forward warpgroup

The site depends on the group. The bit numbering and coherence proof
are identical for all three setmaxnreg instructions.
-/

namespace Lachesis.FA4SplitContext.W15
open Front Exec Classical
open Dispatch (Location)
variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {x g pc i j k : Nat} {e w : H.E}

def Adjusted (H : History c S p f a) (x g pc l : Nat) (e : H.E) :=
  ∃ t q k v, H.X.ev e = .own t q k
    (.acc ⟨[(some 1,Loc.wg x g)],.rmw .weak (.wg pc l (2^128-1)) none v⟩)

structure Adjustments (H : History c S p f a) (x g pc : Nat) : Prop where
  where_ : ∀ e, H.X.Writes e → H.X.In e (some 1,.wg x g) → ¬H.X.IsInit e →
    ∃ l < 128, Adjusted H x g pc l e
  once : ∀ l < 128, ∀ a b, Adjusted H x g pc l a → Adjusted H x g pc l b → a = b
  full : S.prog.Complete H.runs → ∀ l < 128, ∃ e, Adjusted H x g pc l e

def Index (H : History c S p f a) (e : H.E) : Nat :=
  match H.X.ev e with
  | .own _ _ _ (.acc ⟨_,.rmw _ (.wg _ l _) _ _⟩) => l
  | _ => 0


theorem Adjusted.index {l : Nat} (h : Adjusted H x g pc l e) : Index H e = l := by
  obtain ⟨_,_,_,_,ev⟩ := h
  rw [Index,ev]

theorem Adjustments.valid (A : Adjustments H x g pc) (wr : H.X.Writes w)
    (hit : H.X.In w (some 1,.wg x g)) (ni : ¬H.X.IsInit w) :
    (∀ op ∈ H.X.acc? w, op.2.defined) ∧
    (S.prog.Complete H.runs → (∀ w', ¬ H.X.co w w') → (H.X.wv w).owed = false) := by
  let B := (H.graph.finite_own (Q:=fun e => ∃ l < 128, Adjusted H x g pc l e)
    (by rintro _ ⟨_,_,_,_,_,_,ev⟩; exact ⟨_,_,_,_,ev⟩)).toFinset
  have mem (e) : e ∈ B ↔ ∃ l < 128, Adjusted H x g pc l e := by simp [B]
  have exact_ (e) (he : e ∈ B) : Index H e < 128 ∧ Adjusted H x g pc (Index H e) e := by
    obtain ⟨l,le,at_⟩ := (mem _).mp he
    rw [at_.index]
    exact ⟨le,at_⟩
  have own : w ∈ B := (mem w).mpr (A.where_ _ wr hit ni)

  have initial (z : H.E) (init : H.X.IsInit z) (hz : H.X.In z (some 1,.wg x g)) :
      H.X.wv z = .wg 0 0 := by
    obtain ⟨l,v,ev⟩ := init
    rw [In,fp,ev,List.mem_singleton] at hz
    subst l
    rw [wv,ev,H.graph.initial_value ev]
    simp only [Launches.prog,Option.bind_some,H.launches]
    rfl
  obtain ⟨defined,last⟩ := register_round H.ok (A:=B) (site:=pc) (mask:=2^128-1)
    (bit:=Index H) initial
    (fun z wz inZ => or_iff_not_imp_left.mpr (fun nz => (mem z).mpr (A.where_ z wz inZ nz)))
    (fun e he => (exact_ e he).2)
    (fun e he => by rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (exact_ e he).1)
    (by
      intro a ha b hb eq
      apply A.once _ (exact_ a ha).1 a b (exact_ a ha).2
      rw [eq]
      exact (exact_ b hb).2)
  refine ⟨defined _ own,?_⟩
  intro done finals
  rw [last ?_ _ own finals]
  · rfl
  intro bit ok
  rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at ok
  obtain ⟨z,h⟩ := A.full done bit ok
  exact ⟨z,(mem z).mpr ⟨_,ok,h⟩,h.index⟩


set_option maxRecDepth 8192 in
theorem group_mask (H : History c S p f a) (ht : t.1.val = 1) :
    (S.prog.env t).wgLanes = 2^128-1 := by
  have len : S.launches[t.1].ℓ.nthreads = 512 := by
    rw [KLaunch.nthreads,(Tile.geometry H ht).2.1]; rfl
  have lanes : ((List.range 128).filter (fun j =>
      decide (t.2.2.val/128*128 + j < S.launches[t.1].ℓ.nthreads))) = List.range 128 := by
    apply List.filter_eq_self.mpr
    intro j hj
    apply decide_eq_true
    have := List.mem_range.mp hj
    have := (Tile.limits H ht).2
    omega
  have sum : ((List.range 128).map (2 ^ ·)).sum = 2^128-1 := by decide +kernel
  rw [Launches.env_own,Launches.late]
  split <;> change ((List.range 128).filter (fun j =>
    decide (t.2.2.val/128*128 + j < S.launches[t.1].ℓ.nthreads)) |>.map (2^·)).sum = _ <;>
    rw [lanes,sum]

theorem group_tid (t : S.Thread) : (S.prog.env t).tid = t.2.2.val := by
  rw [Launches.env_own,Launches.late]
  split <;> rfl

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.Adjustments.valid
#print axioms Lachesis.FA4SplitContext.W15.group_mask
