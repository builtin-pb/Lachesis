import Kernels.FA4SplitContext.CorrStats

/-! # The second final row, after redistribution of the first -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile

variable {S : Launches} {t : S.Thread} {p f a : Launched} {c : FA4SplitContext.Call}
  {m n b q h s dst extent : Nat} {tail : List (Entry (Option Nat × Loc))}
  {F₀ : Final} (H : History c S p f a) (ht : t.1.val = 1)

include H ht in
set_option maxHeartbeats 1900000 in
set_option maxRecDepth 16384 in
theorem stats_one (hb : b < c.batch) (F : Final)
    (next : Walk (S.prog.env t) n 5051 (m+19)
      (carry 1 t.2.2.val (c.nk b) q (c.q b)
        (raw1 F (nextHalf F₀ (base c t.2.2.val t.2.1.val b q h s) dst extent))) tail) :
    Walk (S.prog.env t) (n+416) 4635 m
      (nextHalf F₀ (base c t.2.2.val t.2.1.val b q h s) dst extent)
      (stats (S.prog.env t) t.2.1.val t.2.2.val 1 F ++ (publish t 1 F ++ tail)) := by
  have code := Tile.text H ht
  have lt := (limits H ht).2
  have ok := H.contract.nk_bounds hb
  have at112 := array H ht (off:=112) (k:=8) (n:=8) (by decide) (by decide) (by decide) (by decide)
  have at216 := array H ht (off:=216) (k:=8) (n:=8) (by decide) (by decide) (by decide) (by decide)
  have at168 := array H ht (off:=168) (k:=8) (n:=8) (by decide) (by decide) (by decide) (by decide)
  refine Go.alu (w:=t.2.2.val) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu code rfl rfl rfl rfl rfl (rowMask lt) ?_
  refine Go.alu code rfl rfl rfl rfl rfl (offset (tid:=t.2.2.val) (by decide)) ?_
  refine Go.alu code rfl rfl rfl rfl rfl (present_key ok) ?_
  refine Go.alu code rfl rfl rfl rfl rfl rfl ?_
  refine arrive code rfl rfl rfl at112 rfl rfl (by decide) fun _ => ?_
  refine syncNamed code (units H ht).1 (slot t.2.2.val 1) 64 true rfl rfl rfl (by decide) ?_
  refine Go.alu code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu code rfl rfl rfl rfl rfl (laneMask lt) ?_
  refine Go.alu (w:=1024+4*(t.2.2.val%128)) code rfl rfl rfl rfl rfl (by rw [a_add]; omega) ?_
  refine get code rfl rfl (location (j:=828) (u:=1) (k:=0) (tid:=t.2.2.val) (by decide) (.inl rfl) rfl rfl)
    (stat_bytes H ht 1 0 (by decide) (.inl rfl)) F.fit ?_
  refine get code rfl rfl (location (j:=1852) (u:=1) (k:=1024) (tid:=t.2.2.val) (by decide) (.inr rfl) rfl rfl)
    (stat_bytes H ht 1 1024 (by decide) (.inr rfl)) F.bound ?_
  refine arrive code rfl rfl rfl at216 rfl rfl (by decide) fun _ => ?_
  refine Go.alu (w:=F.nz) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=F.divisor) code rfl rfl rfl rfl rfl rfl ?_
  refine Prepare.approx (v:=F.divisor) code rfl rfl rfl rfl fun y div => ?_
  refine Go.alu code rfl rfl rfl rfl rfl rfl ?_
  refine Tile.wait (v:=0) code rfl rfl rfl at168 rfl ?_
  refine plain_fence code rfl rfl ?_
  refine plain_fence code rfl rfl ?_
  refine Go.alu code rfl rfl rfl rfl rfl rfl ?_
  let k := raw1 F (nextHalf F₀ (base c t.2.2.val t.2.1.val b q h s) dst extent)
  have low : Below (cut 1) k := below (ks:=k) (b:=[]) (by simp [Below]) rfl
  refine Go.sel ?_ (publish_walk (F:=F) H ht (.inr rfl) low ok div next)
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.stats_one
