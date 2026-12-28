import Kernels.FA4SplitContext.CorrCue
import Kernels.FA4SplitContext.CorrLse
import Kernels.FA4SplitContext.CorrRedistribute
import Kernels.FA4SplitContext.CorrUpperStats

/-! # One correction thread on an active CTA
The initial ticket determines all four coordinates. Arguments describe
data replies, including votes whose offers are checked in the script. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile
variable {S : Launches} {t : S.Thread} {p f a : Launched} {c : FA4SplitContext.Call}
  {m n : Nat} (B : Block c) (H : History c S p f a) (ht : t.1.val = 1)

noncomputable def stageOut (k : KLaunch) (t : S.Thread) (u : Nat) (F : Final) (z : Packed) :=
  stats (S.prog.env t) t.2.1.val t.2.2.val u F ++ (publish t u F ++
    B.distribution k t.2.1.val t.2.2.val u z)

noncomputable def ending (p f : Launched) (t : S.Thread)
    (F : Nat → Final) (z : Nat → Packed) :=
  let e := S.prog.env t
  let tid := t.2.2.val
  let x := t.2.1.val
  let winner := Fin.ofNat 32 (f.ℓ.leader x (tid/32) full)
  B.stageOut p.ℓ t 0 (F 0) (z 0) ++ (B.stageOut p.ℓ t 1 (F 1) (z 1) ++
      (B.logs p.ℓ tid x F ++ handoff e (Tile.shared x) winner c.batch))

noncomputable def script (p f : Launched) (t : S.Thread)
    (A : Nat → Nat → Factors) (F : Nat → Final) (z : Nat → Packed) :=
  (cue c p t B.b ++ series t A (turns c B.b B.s)) ++ B.ending p f t F z

include H ht in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem walk (owned : c.owner B.b (256*B.m) B.h B.s = t.2.1.val)
    (A : Nat → Nat → Factors) (F : Nat → Final) (z : Nat → Packed) :
    Walk (S.prog.env t) (n+1278+467*turns c B.b B.s+179) 3321 m
      (dispatched c t.2.2.val t.2.1.val (t.2.2.val/32)) (B.script p f t A F z) := by
  have ticket := H.contract.decode_owner B.hb B.hm B.hh B.hs
  dsimp only at ticket
  rw [owned,Nat.mul_div_cancel_left _ (by decide : 0 < 256)] at ticket
  obtain ⟨lo,hi,q,h,s⟩ := ticket
  unfold script
  refine cue_walk H ht A B.hb lo hi q.symm h.symm s.symm ?_
  simp only [ending,stageOut,List.append_assoc]
  refine stats_zero H ht B.hb (F 0) ?_
  refine B.redistributed H ht 0 (.inl rfl) F (z 0) ?_
  refine stats_one (F₀:=F 0) (q:=B.m) (h:=B.h) (s:=B.s)
    (dst:=B.rows.partBase t.2.2.val) (extent:=limit c.queries (c.q B.b) (c.nq B.b)) H ht B.hb (F 1) ?_
  refine B.redistributed H ht 1 (.inr rfl) F (z 1) ?_
  refine B.logs_walk H ht F ?_
  exact handoff_walk (Tile.text H ht) (units H ht).1 (Tile.mail H ht) H.contract.batch_le (chosen H ht)
    (array H ht (k:=8) (n:=8) (off:=264) (by decide) (by decide) (by decide) (by decide))
    (array H ht (k:=8) (n:=8) (off:=256) (by decide) (by decide) (by decide) (by decide))

end Lachesis.FA4SplitContext.Corr.Fix.Block

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.walk
