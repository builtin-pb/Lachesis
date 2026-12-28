import Kernels.FA4SplitContext.CorrPush
import Kernels.FA4SplitContext.CorrLseWrite
import Kernels.FA4SplitContext.CombineSlots

/-! # Inverse of the correction warp's output mapping
A byte chooses one issuing lane, instruction, and destination register
of that instruction. In part, the instruction stores two 64-bit words.
-/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile Rows
variable {c : FA4SplitContext.Call} {p f a : Launched}
  {B C : Block c} {t t' i k l n n' pc pc' : Nat}
  {x : Buffer} (K : Host c p f a)

inductive Target (B : Block c) (tid : Nat) : Buffer → Nat → Nat → Nat → Nat → Prop where
  | log {u : Nat} (stage : u<2) (valid : B.live tid u) :
      Target B tid .logs (B.logOff tid u) 4 (5277+12*u) 0
  | part {u j v d : Nat} (stage : u<2) (row : j<8) (stripe : v<4) (pair : d<2)
      (valid : B.has tid u j) :
      Target B tid .part (B.out tid u j v+8*d) 8 (resume u j-4+v) d

theorem same (b : B.b=C.b) (m : B.m=C.m) (h : B.h=C.h) (s : B.s=C.s) : B=C := by
  cases B; cases C
  cases b; cases m; cases h; cases s
  rfl

include K

theorem Target.room (P : B.Target t x i n pc k) : i+n ≤ c.bytes x := by
  cases P with
  | log _ ok =>
    rw [B.log_eq K]
    exact Call.logIndex_bound (K.query_lt B.hb ok) B.hh (B.hs.trans_le B.slots)
  | part _ _ hv hd ok =>
    have := B.bound K ok
    unfold out
    omega

theorem Target.unique {j : Nat} (P : B.Target t x i n pc k) (Q : C.Target t' x j n' pc' l)
    (lane : t/128 = 2) (lane' : t'/128 = 2)
    (lo : i < j+n') (hi : j < i+n) :
    B=C ∧ t=t' ∧ i=j ∧ n=n' ∧ pc=pc' ∧ k=l := by
  cases P with
  | @log u stage valid =>
    cases Q with
    | @log v stage' valid' =>
      rw [B.log_eq K,C.log_eq K] at lo hi
      have eq : c.logIndex (c.q B.b+B.laneRow t u) B.h B.s =
          c.logIndex (c.q C.b+C.laneRow t' v) C.h C.s := by omega
      obtain ⟨rr,hh,ss⟩ := Call.logIndex_inj (K.query_lt B.hb valid) B.hh
        (K.query_lt C.hb valid') C.hh eq
      obtain ⟨bb,rows⟩ := K.query_inj B.hb valid C.hb valid' rr
      unfold laneRow at rows
      have equal := same bb (by omega) hh ss
      have et : t = t' := by omega
      have eu : u = v := by omega
      subst C t' v
      exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | @part u a v d stage hr hv hd valid =>
    cases Q with
    | @part u' a' v' d' stage' hr' hv' hd' valid' =>
      rw [B.out_eq K,C.out_eq K] at lo hi
      have eq : c.vector (c.q B.b+B.row t u a) B.h (col t+32*v) B.s =
          c.vector (c.q C.b+C.row t' u' a') C.h (col t'+32*v') C.s := by
        unfold Call.vector col at lo hi ⊢
        omega
      obtain ⟨rr,hh,cc,ss⟩ := Call.vector_inj (K.query_lt B.hb valid) B.hh
        (by unfold col; omega) (K.query_lt C.hb valid') C.hh (by unfold col; omega) eq
      obtain ⟨bb,rows⟩ := K.query_inj B.hb valid C.hb valid' rr
      have ed : k=l := by rw [eq] at lo hi; omega
      have bankEq : bank t = bank t' := by unfold row at rows; unfold bank at rows ⊢; omega
      have et : t=t' := by unfold bank at bankEq; unfold col at cc; omega
      have ev : v=v' := by unfold col at cc; omega
      unfold row at rows
      rw [bankEq] at rows
      have equal := same bb (by omega) hh ss
      have eu : u=u' := by omega
      have ea : a=a' := by omega
      subst C t' v' u' a' l
      exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Lachesis.FA4SplitContext.Corr.Fix.Block

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.Target.unique
