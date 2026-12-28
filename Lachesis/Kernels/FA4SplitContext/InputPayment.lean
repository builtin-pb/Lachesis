import Kernels.FA4SplitContext.InputCovered
import Kernels.FA4SplitContext.KVRetrieve

/-! # A completed K or V payment has a write for every byte of its strip -/
namespace Lachesis.FA4SplitContext.Tile.KV
open Front Flow Exec Ring2
open Corr.Fix (Block)
open Loader (Runner)
open Matrix (Reader)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {B : Block c}
  {R : Runner H B t} {M : Reader H B u} {s i j k m n d p' : Nat}
  {e w q : H.E} {full : Bool}
open Loader
open Corr.Fix.Output (atByte)
variable {o : Nat}

theorem paid_byte (U : H.Units) (paid : R.Payment k (d+1) q)
    (lo : slice k d≤o) (hi : o<slice k d+8192) :
    ∃ w, Fill R k d w ∧ H.X.Writes w ∧ H.X.In w (atByte t.2.1.val o) ∧ ¬H.X.IsInit w := by
  have bound := paid.bound
  have fit := paid.fit
  have yes := paid.at_
  rw [if_neg (Nat.succ_ne_zero _)] at yes
  obtain ⟨i,z,_,pt,issue,_⟩ := yes
  obtain ⟨j,rfl|rfl⟩ : ∃ j, k=2*j ∨ k=2*j+1 := ⟨k/2,by omega⟩
  · have hj : j<Soft.size B := by omega
    have hd : d<3 := by unfold Index.parts at fit;split at fit <;> omega
    rw [Runner.payAt,Index.even,show 3+2*(d+1)=5+2*d by omega] at pt
    obtain ⟨_,get⟩ := Index.k_at (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
      (Runner.rounds hj) hd R.ordinary
    obtain ⟨w,h,ok⟩ := (R.straight_target get).covers U pt issue lo hi
    exact ⟨_,key hj hd h,ok⟩
  have hj : j<Soft.size B := by omega
  have hd : d<2 := by unfold Index.parts at fit;split at fit <;> omega
  rw [Runner.payAt,Index.odd,show 3+2*(d+1)=5+2*d by omega] at pt
  obtain ⟨_,a,b,get⟩ := Index.v_at (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
    R.ordinary (Runner.rounds hj) hd
  obtain ⟨w,h,ok⟩ := (R.mapped_target U a b get).covers U pt issue lo hi
  exact ⟨_,val hj hd h,ok⟩

theorem present (R : Runner H B t) (U : H.Units) (take : Use M k e)
    (lo : Matrix.buffer (k%4)≤o)
    (hi : o<Matrix.buffer (k%4)+8192*Index.parts k) :
    ∃ d w, Fill R k d w ∧ H.X.Writes w ∧ H.X.In w (atByte t.2.1.val o) ∧ ¬H.X.IsInit w := by
  let d := (o-Matrix.buffer (k%4))/8192
  obtain ⟨r,got,_⟩ := take.begin_
  obtain ⟨q,paid,_⟩ := consumed (exchange R M U) take.bound got
    (d:=d+1) (by unfold d;omega)
  refine ⟨d,paid_byte U paid ?_ ?_⟩ <;> unfold d slice <;> unfold Matrix.buffer at * <;> omega

end Lachesis.FA4SplitContext.Tile.KV
#print axioms Lachesis.FA4SplitContext.Tile.KV.present
