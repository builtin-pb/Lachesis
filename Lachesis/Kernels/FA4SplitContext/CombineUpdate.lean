import Kernels.FA4SplitContext.CombineCursor

/-! # The two packed multiply-adds

In every loop body the duplicate weight is packed before multiplication.
The high two columns are added first. These are separate .rn operations.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare
open Lachesis.Float (f32)

def active {L : Type} (B : Inputs L) (c : Call) (t sh r h visits : Nat) (j : Fin 5) (k x y : Nat) : Regs :=
  (if j.val = 4 then [(473,sh+16*t+4096*(k%4))] else []) ++ primed B c t sh r h visits j k x y

variable {L : Type} {e : Env Reg L} {n m W : Nat} {tail : List (Entry L)}
  {B : Inputs L} {c : Call} {t sh d r h visits k x y : Nat}
  (V : Ready e c t sh d r h visits B) (code : OfText e combine.line 567 W)

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 12000 in
include V code in
theorem update (j : Fin 5) (live : visit j k < visits)
    (aligned : j.val < 4 → k%4 = 0)
    (go : skipPair (B.weight (visit j k)) = 0)
    (prior : Accum B (visit j k) x y)
    (next : ∀ a b, Accum B (visit j k+1) a b →
      Walk e n ((site j).load+6) m (after c t sh r h visits j k a b) tail) :
    Walk e (n+6) (site j).load m (active B c t sh r h visits j k x y)
      (consume B j (visit j k) ++ tail) := by
  rw [consume,if_pos go,List.singleton_append]
  let idx := visit j k
  let wt := B.weight idx
  let lo := B.lo idx
  let hi := B.hi idx
  let mul := AluOp.apply (.pack 32) [wt,wt]
  have valid (a b l u : Nat)
      (hl : (AluOp.flt .mul f32 2 .rn false false).gives [mul,lo] l)
      (hu : (AluOp.flt .mul f32 2 .rn false false).gives [mul,hi] u)
      (hb : (AluOp.flt .add f32 2 .rn false false).gives [y,u] b)
      (ha : (AluOp.flt .add f32 2 .rn false false).gives [x,l] a) :
      Accum B (visit j k+1) a b := by
    rw [Accum,if_pos go]
    exact ⟨x,y,prior,⟨l,hl,ha⟩,⟨u,hu,hb⟩⟩
  have mem := V.pair idx live
  have bounded := (V.bounded idx live).2
  have room := V.vectors.room idx
  fin_cases j
  all_goals
    refine get_pair code rfl rfl ?_ mem bounded.1 bounded.2 ?_
    · first
      | exact address (x:=sh+16*t+1152) rfl (by simp [idx,visit,ring] at aligned ⊢; omega) room
      | exact address (x:=sh+16*t) rfl (by simp [idx,visit,ring] at aligned ⊢; omega) room
      | exact address (x:=sh+16*t+4096*(k%4)) rfl (by simp [idx,visit,ring]; omega) room
    refine Go.alu (ns:=[wt,wt]) (w:=mul) code rfl rfl rfl rfl rfl rfl ?_
    refine Go.any (ns:=[mul,lo]) code rfl rfl rfl rfl (AluOp.exists_result _ (by decide) _) ?_
    intro l hl
    refine Go.any (ns:=[mul,hi]) code rfl rfl rfl rfl (AluOp.exists_result _ (by decide) _) ?_
    intro u hu
    refine Go.any (ns:=[y,u]) code rfl rfl rfl rfl (AluOp.exists_result _ (by decide) _) ?_
    intro b hb
    refine Go.any (ns:=[x,l]) code rfl rfl rfl rfl (AluOp.exists_result _ (by decide) _) ?_
    intro a ha
    refine Go.sel ?_ (next a b (valid a b l u hl hu hb ha))
    repeat' first | exact trivial | refine ⟨rfl,?_⟩

end Lachesis.FA4SplitContext.Combine
