import Kernels.FA4SplitContext.SoftCertified
import Kernels.FA4SplitContext.SoftRendezvous

/-! # All lanes in one softmax warp have the same range of meeting ordinals -/
namespace Lachesis.FA4SplitContext.Soft
open Front Flow Prepare Tile
open Dispatch (Location)
open Corr.Fix (Block FitsRun)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c}
  {D : Transcript} {w i j k m n : Nat} {xs : List (Entry Location)}

structure Span (H : History c S p f a) (t : S.Thread) (xs : List (Entry Location))
    (m n : Nat) : Prop where
  path : ∃ l, FitsRun H t xs l
  pulse : ∀ x ∈ xs.drop (startup c f t (t.2.2.val/32)).length, Pulse (S.prog.env t) x
  full : meetings xs=n
  first : meetings (xs.take (startup c f t (t.2.2.val/32)).length)=m
  prior : (startup c f t (t.2.2.val/32)).length ≤ xs.length

private theorem setup (H : History c S p f a) (ht : t.1.val=1)
    (warp : t.2.2.val/32=w) :
    meetings (startup c f t (t.2.2.val/32)) = setupCount w := by
  rw [warp]
  simpa only [Nat.zero_add] using (setup_script H ht w).total

theorem starting (H : History c S p f a) (ht : t.1.val=1)
    (warp : t.2.2.val/32=w) :
    meetings (initialScan c p f t) = setupCount w + 9 := by
  rw [initialScan,W15.meetings_append,setup H ht warp]
  congr 1
  unfold scan loads fetch requestCount
  dsimp only
  split_ifs <;> rfl

private theorem count_more : meetings (more f t D 0 0 j k) = 10*k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [more,W15.meetings_append,ih]
    have step : meetings (moreBlock f t D 0 0 j) = 10 :=
      turn_count (j:=j+1)
    omega

private theorem count_blocks :
    meetings (blocks f t B D 0 0) = 10+10*(size B-1)+1 := by
  rw [blocks,W15.meetings_append,W15.meetings_append,count_more]
  have step : meetings (openBlock f t D 0 0)=10 := turn_count (j:=0)
  rw [step]
  rfl

theorem Certified.idle_span (C : Certified H) (ht : t.1.val=1)
    (warp : t.2.2.val/32=w) (hw : t.2.2.val<256) (ended : c.tickets c.batch ≤ t.2.1.val) :
    Span H t (standby c p f t) (setupCount w) (setupCount w + 10) := by
  refine ⟨⟨_,C.idle ht hw ended⟩,standby_pulse,?_,?_,?_⟩
  · rw [standby,W15.meetings_append,starting H ht warp]
    rfl
  · rw [standby,initialScan,List.append_assoc,List.take_append_of_le_length le_rfl,
        List.take_length,setup H ht warp]
  simp [standby,initialScan]

theorem Certified.active_span (C : Certified H) (ht : t.1.val=1)
    (warp : t.2.2.val/32=w) (hw : t.2.2.val<256) (B : Block c)
    (owner : c.owner B.b (256*B.m) B.h B.s = t.2.1.val) :
    Span H t (trace p f t B (actual H t B)) (setupCount w)
      (setupCount w + 9 + (if B.b=0 then 3 else 4) + (10+10*(size B-1)+1) + 1) := by
  refine ⟨⟨_,C.active ht hw B owner⟩,trace_pulse,?_,?_,?_⟩
  · rw [trace,W15.meetings_append,W15.meetings_append,count_blocks,priorBlock,
        List.append_assoc,W15.meetings_append,starting H ht warp]
    unfold choices prior
    split <;> rfl
  · rw [trace,priorBlock,initialScan]
    simp only [List.append_assoc,List.take_append_of_le_length le_rfl,List.take_length,
      setup H ht warp]
  simp [trace,priorBlock,initialScan]

end Lachesis.FA4SplitContext.Soft
#print axioms Lachesis.FA4SplitContext.Soft.Certified.active_span
