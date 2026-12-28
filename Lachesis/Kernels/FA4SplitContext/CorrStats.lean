import Kernels.FA4SplitContext.CorrInfo
import Kernels.FA4SplitContext.CorrPublish
import Kernels.FA4SplitContext.CorrApprox
import Kernels.FA4SplitContext.CorrCue

/-! # Final sums and reference scores from the two normalizer groups -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile

variable {S : Launches} {t : S.Thread} {p f a : Launched} {c : FA4SplitContext.Call}
  {m n b q h s : Nat} {tail : List (Entry (Option Nat × Loc))}
  (H : History c S p f a) (ht : t.1.val = 1)

theorem location {r j tid u k : Nat} {bank : Regs} (st : u < 2) (stat : k=0 ∨ k=1024)
    (src : bank.lookup r = some (1024+4*(tid%128))) (off : j = 316+512*u+k) :
    opd 0 bank (.disp r 32 ↑j) = some (1024+(shift tid u+k)) := by
  rw [opd,src]
  change some (ofInt 32 ((↑(1024+4*(tid%128) : Nat) : Int) + ↑j)) = _
  congr 1
  rw [show ((↑(1024+4*(tid%128) : Nat) : Int) + ↑j) = ↑(1024+(shift tid u+k)) by
    unfold shift; omega]
  exact ofInt_nat (by unfold shift; omega)

include H ht

theorem stat_bytes (u k : Nat) (st : u < 2) (stat : k=0 ∨ k=1024) :
    (S.prog.env t).bytes (.sp .shared) 4 4 (1024+(shift t.2.2.val u+k)) =
      some (Tile.shared t.2.1.val (shift t.2.2.val u+k) 4) :=
  array H ht (by decide) (by unfold shift; omega) (by decide) (by unfold shift; omega)

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 16384 in
theorem stats_zero (hb : b < c.batch) (F : Final)
    (next : Walk (S.prog.env t) n 4444 (m+19)
      (late 0 q (c.q b) ++ carry 0 t.2.2.val (c.nk b) q (c.q b)
        (raw0 F (base c t.2.2.val t.2.1.val b q h s))) tail) :
    Walk (S.prog.env t) (n+413) 4031 m (base c t.2.2.val t.2.1.val b q h s)
      (stats (S.prog.env t) t.2.1.val t.2.2.val 0 F ++ (publish t 0 F ++ tail)) := by
  have code := Tile.text H ht
  have lt := (limits H ht).2
  have ok := H.contract.nk_bounds hb
  have at216 := array H ht (off:=216) (k:=8) (n:=8) (by decide) (by decide) (by decide) (by decide)
  have at208 := array H ht (off:=208) (k:=8) (n:=8) (by decide) (by decide) (by decide) (by decide)
  have at160 := array H ht (off:=160) (k:=8) (n:=8) (by decide) (by decide) (by decide) (by decide)
  refine Go.alu code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu code rfl rfl rfl rfl rfl (rowMask lt) ?_
  refine Go.alu code rfl rfl rfl rfl rfl (offset (tid:=t.2.2.val) (by decide)) ?_
  refine Go.alu code rfl rfl rfl rfl rfl rfl ?_
  refine arrive code rfl rfl rfl at216 rfl rfl (by decide) fun _ => ?_
  refine syncNamed code (units H ht).1 (slot t.2.2.val 0) 64 true rfl rfl rfl (by decide) ?_
  refine get code rfl rfl (location (j:=316) (u:=0) (k:=0) (tid:=t.2.2.val) (by decide) (.inl rfl) rfl rfl)
    (stat_bytes H ht 0 0 (by decide) (.inl rfl)) F.fit ?_
  refine get code rfl rfl (location (j:=1340) (u:=0) (k:=1024) (tid:=t.2.2.val) (by decide) (.inr rfl) rfl rfl)
    (stat_bytes H ht 0 1024 (by decide) (.inr rfl)) F.bound ?_
  refine arrive code rfl rfl rfl at208 rfl rfl (by decide) fun _ => ?_
  refine Go.alu (w:=F.nz) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=F.divisor) code rfl rfl rfl rfl rfl rfl ?_
  refine Prepare.approx (v:=F.divisor) code rfl rfl rfl rfl fun y div => ?_
  refine Go.alu code rfl rfl rfl rfl rfl rfl ?_
  refine Tile.wait (v:=0) code rfl rfl rfl at160 rfl ?_
  refine plain_fence code rfl rfl ?_
  refine plain_fence code rfl rfl ?_
  refine Go.alu code rfl rfl rfl rfl rfl (present_key ok) ?_
  refine Go.alu code rfl rfl rfl rfl rfl rfl ?_
  have low : Below (cut 0) (raw0 F (base c t.2.2.val t.2.1.val b q h s)) :=
    below (ks:=[(3185,F.nz),(3186,F.ref),(3187,F.total)]) (base_low.grow (by decide)) rfl
  refine Go.sel ?_ (publish_walk (F:=F) H ht (.inl rfl) low ok div next)
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.stats_zero
