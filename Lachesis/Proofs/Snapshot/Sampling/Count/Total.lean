import Proofs.Snapshot.Sampling.Count.Reduce

/-! # The drawn token's weighing: thread 0's four totals -/

namespace Lachesis.Samp
open Front Lockstep Lockstep.Read
open Targets.FiTopkToppSampling hiding text V arg

variable {ℓ : KLaunch} {c : Fin ℓ.nctas} {C : Nat → Cfg ℓ.nthreads} {r : Nat → Fin ℓ.nthreads → StepOut Loc} {b e : Nat}

/-! ## The warps' pairs, and thread 0's sums -/

theorem added {v w z : Nat} (h : z = (w + v) % 4294967296) : z = (v + w) % 2 ^ 32 := Nat.add_comm w v ▸ h

section
variable (S : Sweep table c b e C r) (snd : Sound (c := c) written fixed (C b)) (lo : b ≤ 1221) (on : ∀ u, On C 1221 u) (H : Shape ℓ) {u : Fin ℓ.nthreads}
include S snd lo on H

theorem on1266 (hi : 1266 ≤ e) (u : Fin ℓ.nthreads) : On C 1266 u ↔ u.val % 32 = 0 := by who H S snd on c u 1265 1266 1263
theorem on1391 (hi : 1391 ≤ e) (u : Fin ℓ.nthreads) : On C 1391 u ↔ u.val % 32 = 0 := by who H S snd on c u 1390 1391 1263
theorem on1270 (hi : 1270 ≤ e) (u : Fin ℓ.nthreads) : On C 1270 u ↔ u.val = 0 := by who H S snd on c u 1269 1270 1264
theorem on1395 (hi : 1395 ≤ e) (u : Fin ℓ.nthreads) : On C 1395 u ↔ u.val = 0 := by who H S snd on c u 1394 1395 1439
theorem on1474 (hi : 1474 ≤ e) (u : Fin ℓ.nthreads) : On C 1474 u ↔ u.val = 0 := by who H S snd on c u 1473 1474 1439

/-- After the barriers the array holds the warps' weights, then their numbers. -/
theorem weights_ (hi : 1269 ≤ e) : Words c (C 1269) 8 32 (fun w => col (C 1267) 1261 (32 * w) % 2 ^ 32) ∧
    Words c (C 1269) 8 36 (fun w => col (C 1267) 1262 (32 * w) % 2 ^ 32) := by
  have n := H.threads
  have two : ∀ w < 32, Holds (C 1269).mem (cells c table 4 (32 + 8 * w)) (col (C 1267) 1261 (32 * w) % 2 ^ 32) ∧
      Holds (C 1269).mem (cells c table 4 (36 + 8 * w)) (col (C 1267) 1262 (32 * w) % 2 ^ 32) := by
    intro w hw
    let u : Fin ℓ.nthreads := ⟨32 * w, by omega⟩
    have here := (on1266 S snd lo on H (by omega) u).mpr (show 32 * w % 32 = 0 by omega)
    have h := store% S here 1266 1269
    rw [fix% S snd (on u) 155 1269, r155 H] at h
    have z := past_ (q := 1267) S snd lo on (by by_reduction) (by omega) (at% S (on u) 1267) (fixed% fixed c u 1258) (show 32 * w % 32 + 16 < 32 by omega) (by omega)
    have s := line% S (on u) 1262 1267
    have s' := line% S (on u) 1263 1267
    rw [z, ite_eq_left rfl] at s s'
    have k := S.kept (p := 1267) (q := 1269) (x := 1259) (by by_reduction) (by omega) (by omega) hi u
    have k' := S.kept (p := 1267) (q := 1269) (x := 1260) (by by_reduction) (by omega) (by omega) hi u
    rw [k, k', ← s, ← s', col_eq, col_eq] at h
    have e : (1024 + 8 * (u.val / 32) + 32) % 4294967296 - 1024 = 32 + 8 * w := by
      show (1024 + 8 * (32 * w / 32) + 32) % 4294967296 - 1024 = _; omega
    rw [e] at h
    exact ⟨h.1, by rw [show 36 + 8 * w = 32 + 8 * w + 4 by omega]; exact h.2⟩
  exact ⟨fun w hw => (two w hw).1, fun w hw => (two w hw).2⟩

theorem numbers' (hi : 1394 ≤ e) : Words c (C 1394) 8 328 (fun w => col (C 1392) 1436 (32 * w) % 2 ^ 32) ∧
    Words c (C 1394) 8 332 (fun w => col (C 1392) 1438 (32 * w) % 2 ^ 32) := by
  have n := H.threads
  have two : ∀ w < 32, Holds (C 1394).mem (cells c table 4 (328 + 8 * w)) (col (C 1392) 1436 (32 * w) % 2 ^ 32) ∧
      Holds (C 1394).mem (cells c table 4 (332 + 8 * w)) (col (C 1392) 1438 (32 * w) % 2 ^ 32) := by
    intro w hw
    let u : Fin ℓ.nthreads := ⟨32 * w, by omega⟩
    have here := (on1391 S snd lo on H (by omega) u).mpr (show 32 * w % 32 = 0 by omega)
    have h := store% S here 1391 1394
    rw [fix% S snd (on u) 155 1394, r155 H] at h
    have k := S.kept (p := 1392) (q := 1394) (x := 1436) (by by_reduction) (by omega) (by omega) hi u
    have k' := S.kept (p := 1392) (q := 1394) (x := 1438) (by by_reduction) (by omega) (by omega) hi u
    rw [k, k', col_eq, col_eq] at h
    have e : (1024 + 8 * (u.val / 32) + 328) % 4294967296 - 1024 = 328 + 8 * w := by
      show (1024 + 8 * (32 * w / 32) + 328) % 4294967296 - 1024 = _; omega
    rw [e] at h
    exact ⟨h.1, by rw [show 332 + 8 * w = 328 + 8 * w + 4 by omega]; exact h.2⟩
  exact ⟨fun w hw => (two w hw).1, fun w hw => (two w hw).2⟩

variable {R : Nat → Nat} {y : Nat} {D : Finset Nat}

/-- **Thread 0's four totals**, over all the tokens: the weight above the first threshold and above the second, -/
theorem total_weight (hi : 1348 ≤ e) (zero : u.val = 0) {f : Nat → Nat} (pos : ∀ t, Pos (f t)) (h : ∀ u : Fin ℓ.nthreads, V (C 1221) u 1011 = f u) :
    V (C 1348) u 1261 = chained (fun w => halved f 5 (32 * w)) 31 := by
  have on' := (on1270 S snd lo on H (by omega) u).mpr zero
  let g := fun w => halved f 5 (32 * w)
  have gp : ∀ w, Pos (g w) := fun w => halved_pos pos 5 _
  have warps := fun w (hw : w < 32) => warp_weight S snd lo on H hw (by omega) pos h
  have join : ∀ {w s z}, 0 < w → w < 32 → s = chained g (w - 1) → Plus s (col (C 1267) 1261 (32 * w) % 2 ^ 32) z → z = chained g (w + 1 - 1) := fun {w s z} p hw hs a => by
    obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    rw [warps _ hw, Nat.mod_eq_of_lt (halved_pos pos 5 _).lt, hs] at a
    exact a.eq (chained_pos gp w) (gp (w + 1))
  have t := warps 0 (by omega)
  rw [show col (C 1267) 1261 (32 * 0) = V (C 1271) u 1261 by
    rw [S.kept (p := 1267) (q := 1271) (x := 1261) (by by_reduction) (by omega) (by omega) (by omega) u, col_eq, zero]] at t
  gather_ 2 0 (fun w s => s = chained g (w - 1)) Plus join (weights_ S snd lo on H (by omega)).1 (during S (p := 1269) (z := 1348) (by by_reduction) (by omega) hi)
    Plus.of S on' 1348 t [1270 2 1, 1273 4 2, 1278 4 4, 1283 4 6, 1288 4 8, 1293 4 10, 1298 4 12, 1303 4 14, 1308 4 16, 1313 4 18, 1318 4 20, 1323 4 22,
      1328 4 24, 1333 4 26, 1338 4 28, 1343 4 30]
  exact t

theorem total_weight' (hi : 1348 ≤ e) (zero : u.val = 0) {f : Nat → Nat} (pos : ∀ t, Pos (f t)) (h : ∀ u : Fin ℓ.nthreads, V (C 1221) u 1014 = f u) :
    V (C 1348) u 1262 = chained (fun w => halved f 5 (32 * w)) 31 := by
  have on' := (on1270 S snd lo on H (by omega) u).mpr zero
  let g := fun w => halved f 5 (32 * w)
  have gp : ∀ w, Pos (g w) := fun w => halved_pos pos 5 _
  have warps := fun w (hw : w < 32) => warp_weight' S snd lo on H hw (by omega) pos h
  have join : ∀ {w s z}, 0 < w → w < 32 → s = chained g (w - 1) → Plus s (col (C 1267) 1262 (32 * w) % 2 ^ 32) z → z = chained g (w + 1 - 1) := fun {w s z} p hw hs a => by
    obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    rw [warps _ hw, Nat.mod_eq_of_lt (halved_pos pos 5 _).lt, hs] at a
    exact a.eq (chained_pos gp w) (gp (w + 1))
  have t := warps 0 (by omega)
  rw [show col (C 1267) 1262 (32 * 0) = V (C 1272) u 1262 by
    rw [S.kept (p := 1267) (q := 1272) (x := 1262) (by by_reduction) (by omega) (by omega) (by omega) u, col_eq, zero]] at t
  gather_ 2 1 (fun w s => s = chained g (w - 1)) Plus join (weights_ S snd lo on H (by omega)).2 (during S (p := 1269) (z := 1348) (by by_reduction) (by omega) hi)
    Plus.of S on' 1348 t [1270 2 1, 1273 4 2, 1278 4 4, 1283 4 6, 1288 4 8, 1293 4 10, 1298 4 12, 1303 4 14, 1308 4 16, 1313 4 18, 1318 4 20, 1323 4 22,
      1328 4 24, 1333 4 26, 1338 4 28, 1343 4 30]
  exact t

/-- and the numbers. -/
theorem total_count (hi : 1473 ≤ e) (zero : u.val = 0) (h : ∀ u : Fin ℓ.nthreads, Tally R y (share D u (u + 1)) (V (C 1221) u 1012)) :
    Tally R y D (V (C 1473) u 1436) := by
  have on' := (on1395 S snd lo on H (by omega) u).mpr zero
  have warps := fun w (hw : w < 32) => warp_count S snd lo on H hw (by omega) h
  have sums : ∀ w < 32, Tally R y (share D (32 * w) (32 * (w + 1))) (col (C 1392) 1436 (32 * w) % 2 ^ 32) := fun w hw =>
    (Nat.mod_eq_of_lt (tallies.lt (warps w hw))).symm ▸ warps w hw
  have t := warps 0 (by omega)
  rw [show col (C 1392) 1436 (32 * 0) = V (C 1396) u 1436 by
    rw [S.kept (p := 1392) (q := 1396) (x := 1436) (by by_reduction) (by omega) (by omega) (by omega) u, col_eq, zero]] at t
  gather_ 2 0 (fun w s => Tally R y (share D (32 * 0) (32 * w)) s) (fun s v z => z = (s + v) % 2 ^ 32)
    (fun {_ _ _} _ hw h a => ((tallies (P := R) (x := y)).tree D).warps.join (Nat.zero_le _) (by omega) (.inl (by omega)) h (sums _ hw) a) (numbers' S snd lo on H (by omega)).1 (during S (p := 1394) (z := 1473) (by by_reduction) (by omega) hi)
    added S on' 1473 t [1395 4 1, 1400 4 3, 1405 4 5, 1410 4 7, 1415 4 9, 1420 4 11, 1425 4 13, 1430 4 15, 1435 4 17, 1440 4 19, 1445 4 21, 1450 4 23,
      1455 4 25, 1460 4 27, 1465 4 29, 1470 2 31]
  exact share_all D ▸ t

theorem total_count' (hi : 1473 ≤ e) (zero : u.val = 0) (h : ∀ u : Fin ℓ.nthreads, Tally R y (share D u (u + 1)) (V (C 1221) u 1013)) :
    Tally R y D (V (C 1473) u 1438) := by
  have on' := (on1395 S snd lo on H (by omega) u).mpr zero
  have warps := fun w (hw : w < 32) => warp_count' S snd lo on H hw (by omega) h
  have sums : ∀ w < 32, Tally R y (share D (32 * w) (32 * (w + 1))) (col (C 1392) 1438 (32 * w) % 2 ^ 32) := fun w hw =>
    (Nat.mod_eq_of_lt (tallies.lt (warps w hw))).symm ▸ warps w hw
  have t := warps 0 (by omega)
  rw [show col (C 1392) 1438 (32 * 0) = V (C 1397) u 1438 by
    rw [S.kept (p := 1392) (q := 1397) (x := 1438) (by by_reduction) (by omega) (by omega) (by omega) u, col_eq, zero]] at t
  gather_ 2 1 (fun w s => Tally R y (share D (32 * 0) (32 * w)) s) (fun s v z => z = (s + v) % 2 ^ 32)
    (fun {_ _ _} _ hw h a => ((tallies (P := R) (x := y)).tree D).warps.join (Nat.zero_le _) (by omega) (.inl (by omega)) h (sums _ hw) a) (numbers' S snd lo on H (by omega)).2 (during S (p := 1394) (z := 1473) (by by_reduction) (by omega) hi)
    added S on' 1473 t [1395 4 1, 1400 4 3, 1405 4 5, 1410 4 7, 1415 4 9, 1420 4 11, 1425 4 13, 1430 4 15, 1435 4 17, 1440 4 19, 1445 4 21, 1450 4 23,
      1455 4 25, 1460 4 27, 1465 4 29, 1470 2 31]
  exact share_all D ▸ t

end

/-- A load of the pairs finds numbers. -/
theorem Words.pairs_full {A : Cfg ℓ.nthreads} {o : Nat} {v v' f : Nat → Nat} (words : Words c A 8 o v) (words' : Words c A 8 (o + 4) v') {n len : Nat}
    (at_ : (Nat.ble (1024 + o) n && Nat.ble (n + 4 * len) (1280 + o) && Nat.beq ((n - 1024 - o) % 8) 0) = true) :
    ∀ i < len, ∃ v, Holds A.mem (cells c table 4 (valueOf f (.shared n) - 1024 + i * 4)) v := by
  intro i hi
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at at_
  rw [value_shared]
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · exact ⟨_, (show o + 8 * ((n - 1024 - o) / 8 + i / 2) = n - 1024 + i * 4 by omega) ▸ words ((n - 1024 - o) / 8 + i / 2) (by omega)⟩
  · exact ⟨_, (show o + 4 + 8 * ((n - 1024 - o) / 8 + i / 2) = n - 1024 + i * 4 by omega) ▸ words' ((n - 1024 - o) / 8 + i / 2) (by omega)⟩

end Lachesis.Samp
