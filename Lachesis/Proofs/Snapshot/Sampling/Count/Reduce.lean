import Proofs.Snapshot.Sampling.Count.Loop
import Proofs.Snapshot.Sampling.Scan.Sites

/-!
# The drawn token's weighing: from the threads' shares to four words

The weights above the two thresholds, then the two numbers, are summed as pairs: over each warp by halving, its lane 0 storing
the pair (words 32 + 8 w and 328 + 8 w), then over the warps by thread 0, which stores the four totals at 2060 to 2075.
-/

namespace Lachesis.Samp
open Front Lockstep Lockstep.Read
open Targets.FiTopkToppSampling hiding text V arg

variable {ℓ : KLaunch} {c : Fin ℓ.nctas} {C : Nat → Cfg ℓ.nthreads} {r : Nat → Fin ℓ.nthreads → StepOut Loc} {b e : Nat}

/-- A step of a warp's sum of weights, on both of a pair's sides: the shuffle's line, the addition's, the choice's, the stride's,
and the register that tells the lanes past the last source, 0 by `zero`. -/
local macro "weigh_ " S:term:max on:term:max zero:term:max p:term:max a:term:max s:term:max k:term:max past:term:max q:term:max : tactic => `(tactic| (
  intro t ht lt
  have h := (line% $S ($on ⟨t, by omega⟩) $p $q).1
  have k1 := line% $S ($on ⟨t, by omega⟩) $k $q
  have k2 := line% $S ($on ⟨t, by omega⟩) 1223 $q
  rw [k1, k2, shfl_down _ (by omega), ite_eq_left lt, col_mate (by omega) _ lt] at h
  have a := line% $S ($on ⟨t, by omega⟩) $a $q
  have s := line% $S ($on ⟨t, by omega⟩) $s $q
  rw [show V (_ : Cfg _) _ $past = 0 from $zero (at% $S ($on ⟨t, by omega⟩) $q) (fixed% fixed c t $past) lt (by omega), ite_eq_left rfl] at s
  rw [h] at a
  simp only [col_eq] at a s
  rw [s, show ∀ k, t + k = 32 * (t / 32) + (t % 32 + k) by omega]
  exact .of a))

/-- A step of a warp's count: the shuffle's line, the choice's between its number and 0, the addition's. -/
local macro "count_ " S:term:max on:term:max zero:term:max p:term:max s:term:max a:term:max k:term:max past:term:max q:term:max : tactic => `(tactic| (
  intro t ht lt
  have h := (line% $S ($on ⟨t, by omega⟩) $p $q).1
  have k1 := line% $S ($on ⟨t, by omega⟩) $k $q
  have k2 := line% $S ($on ⟨t, by omega⟩) 1354 $q
  rw [k1, k2, shfl_down _ (by omega), ite_eq_left lt, col_mate (by omega) _ lt] at h
  have a := line% $S ($on ⟨t, by omega⟩) $a $q
  have s := line% $S ($on ⟨t, by omega⟩) $s $q
  rw [show V (_ : Cfg _) _ $past = 0 from $zero (at% $S ($on ⟨t, by omega⟩) $q) (fixed% fixed c t $past) lt (by omega), ite_eq_left rfl, h] at s
  rw [s] at a
  simp only [col_eq] at a
  rw [a, Nat.add_comm, show ∀ k, t + k = 32 * (t / 32) + (t % 32 + k) by omega]
  rfl))

section
variable (S : Sweep table c b e C r) (snd : Sound (c := c) written fixed (C b)) (lo : b ≤ 1221) (on : ∀ u, On C 1221 u)
include S snd lo on

/-- The register that tells the lanes past a step's last source, lane `m`, is 0 before them. -/
theorem past_ {q x k m : Nat} (code : (Nat.ble 1221 q && Nat.blt q 1506 && fixed.set.testBit x && (written.known q).testBit x) = true) (hi : q ≤ e)
    {u : Fin ℓ.nthreads} (at_ : On C q u)
    (val : fixed.val c u x = if (if true = true then decide (toInt 32 m < toInt 32 (fixed.val c u 2)) else decide (m < fixed.val c u 2 % 4294967296)) = true
      then 1 else 0) (lt : u.val % 32 + k < 32) (last : m + k = 31) : V (C q) u x = 0 := by
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at code
  obtain ⟨⟨⟨lo', top⟩, f⟩, k⟩ := code
  rw [(S.sound snd (by omega) hi).value at_ (by rw [size]; omega) f k, val, r2]
  have e : toInt 32 (u.val % 32) = (u.val % 32 : Nat) ∧ toInt 32 m = m := by unfold toInt; omega
  simp [e.1, e.2]; omega

variable (H : Shape ℓ) {R : Nat → Nat} {y : Nat} {D : Finset Nat} {w : Nat} (hw : w < 32)
include H hw

/-- **The warps' sums** in their lanes 0: the weights above the first threshold and the second, -/
theorem warp_weight (hi : 1267 ≤ e) {f : Nat → Nat} (pos : ∀ t, Pos (f t)) (h : ∀ u : Fin ℓ.nthreads, V (C 1221) u 1011 = f u) :
    col (C 1267) 1261 (32 * w) = halved f 5 (32 * w) := by
  have n := H.threads
  refine halved_eq pos (v₀ := col (C 1267) 1011) (v₁ := col (C 1267) 1221) (v₂ := col (C 1267) 1231) (v₃ := col (C 1267) 1241)
    (v₄ := col (C 1267) 1251) (fun t ht => ?_) ?_ ?_ ?_ ?_ ?_
  · have := h ⟨t, by omega⟩
    rwa [← S.kept (q := 1267) (by by_reduction) (by omega) (by omega) hi, col_eq] at this
  · weigh_ S on (past_ S snd lo on (by by_reduction) hi) 1225 1228 1230 1222 1218 1267
  · weigh_ S on (past_ S snd lo on (by by_reduction) hi) 1233 1236 1238 1232 1228 1267
  · weigh_ S on (past_ S snd lo on (by by_reduction) hi) 1241 1244 1246 1240 1238 1267
  · weigh_ S on (past_ S snd lo on (by by_reduction) hi) 1249 1252 1254 1248 1248 1267
  · weigh_ S on (past_ S snd lo on (by by_reduction) hi) 1257 1260 1262 1256 1258 1267

theorem warp_weight' (hi : 1267 ≤ e) {f : Nat → Nat} (pos : ∀ t, Pos (f t)) (h : ∀ u : Fin ℓ.nthreads, V (C 1221) u 1014 = f u) :
    col (C 1267) 1262 (32 * w) = halved f 5 (32 * w) := by
  have n := H.threads
  refine halved_eq pos (v₀ := col (C 1267) 1014) (v₁ := col (C 1267) 1222) (v₂ := col (C 1267) 1232) (v₃ := col (C 1267) 1242)
    (v₄ := col (C 1267) 1252) (fun t ht => ?_) ?_ ?_ ?_ ?_ ?_
  · have := h ⟨t, by omega⟩
    rwa [← S.kept (q := 1267) (by by_reduction) (by omega) (by omega) hi, col_eq] at this
  · weigh_ S on (past_ S snd lo on (by by_reduction) hi) 1226 1229 1231 1222 1218 1267
  · weigh_ S on (past_ S snd lo on (by by_reduction) hi) 1234 1237 1239 1232 1228 1267
  · weigh_ S on (past_ S snd lo on (by by_reduction) hi) 1242 1245 1247 1240 1238 1267
  · weigh_ S on (past_ S snd lo on (by by_reduction) hi) 1250 1253 1255 1248 1248 1267
  · weigh_ S on (past_ S snd lo on (by by_reduction) hi) 1258 1261 1263 1256 1258 1267

/-- and the numbers. -/
theorem warp_count (hi : 1392 ≤ e) (h : ∀ u : Fin ℓ.nthreads, Tally R y (share D u (u + 1)) (V (C 1221) u 1012)) :
    Tally R y (share D (32 * w) (32 * (w + 1))) (col (C 1392) 1436 (32 * w)) := by
  have n := H.threads
  refine ((tallies (P := R) (x := y)).tree D).halve (v₀ := col (C 1392) 1012) (v₁ := col (C 1392) 1400) (v₂ := col (C 1392) 1409) (v₃ := col (C 1392) 1418)
    (v₄ := col (C 1392) 1427) (fun t ht => ?_) ?_ ?_ ?_ ?_ ?_
  · have := h ⟨t, by omega⟩
    rwa [← S.kept (q := 1392) (by by_reduction) (by omega) (by omega) hi, col_eq] at this
  · count_ S on (past_ S snd lo on (by by_reduction) hi) 1356 1358 1359 1353 1391 1392
  · count_ S on (past_ S snd lo on (by by_reduction) hi) 1363 1365 1366 1362 1390 1392
  · count_ S on (past_ S snd lo on (by by_reduction) hi) 1370 1372 1373 1369 1389 1392
  · count_ S on (past_ S snd lo on (by by_reduction) hi) 1377 1379 1380 1376 1388 1392
  · count_ S on (past_ S snd lo on (by by_reduction) hi) 1384 1386 1387 1383 1387 1392

theorem warp_count' (hi : 1392 ≤ e) (h : ∀ u : Fin ℓ.nthreads, Tally R y (share D u (u + 1)) (V (C 1221) u 1013)) :
    Tally R y (share D (32 * w) (32 * (w + 1))) (col (C 1392) 1438 (32 * w)) := by
  have n := H.threads
  refine ((tallies (P := R) (x := y)).tree D).halve (v₀ := col (C 1392) 1013) (v₁ := col (C 1392) 1402) (v₂ := col (C 1392) 1411) (v₃ := col (C 1392) 1420)
    (v₄ := col (C 1392) 1429) (fun t ht => ?_) ?_ ?_ ?_ ?_ ?_
  · have := h ⟨t, by omega⟩
    rwa [← S.kept (q := 1392) (by by_reduction) (by omega) (by omega) hi, col_eq] at this
  · count_ S on (past_ S snd lo on (by by_reduction) hi) 1357 1360 1361 1353 1391 1392
  · count_ S on (past_ S snd lo on (by by_reduction) hi) 1364 1367 1368 1362 1390 1392
  · count_ S on (past_ S snd lo on (by by_reduction) hi) 1371 1374 1375 1369 1389 1392
  · count_ S on (past_ S snd lo on (by by_reduction) hi) 1378 1381 1382 1376 1388 1392
  · count_ S on (past_ S snd lo on (by by_reduction) hi) 1385 1388 1389 1383 1387 1392

end

end Lachesis.Samp
