import Proofs.Snapshot.Sampling.Count.Total

/-! # The drawn token is weighed

From the drawn token's line to its verdict's: the row is read again, and the weights and the numbers of the tokens above its
probability and above the midpoint of that and `high` stand in the array. -/

namespace Lachesis.Samp
open Front Lockstep Lockstep.Read
open Targets.FiTopkToppSampling hiding text V arg Apart

variable {ℓ : KLaunch} {c : Fin ℓ.nctas} {C : Nat → Cfg ℓ.nthreads} {r : Nat → Fin ℓ.nthreads → StepOut Loc} {b e : Nat}

set_option maxRecDepth 4000

/-- Lanes 0 of two warps store their pairs apart. -/
theorem leaders_apart (H : Shape ℓ) {u v : Fin ℓ.nthreads} (ne : u ≠ v) (hu : u.val % 32 = 0) (hv : v.val % 32 = 0) {k : Nat} :
    Apart (valueOf (fixed.val c v) (.disp 155 32 k)) 8 (valueOf (fixed.val c u) (.disp 155 32 k)) 8 := by
  have := H.lt u; have := H.lt v
  have : u.val ≠ v.val := fun h => ne (Fin.ext h)
  simp only [value_disp (Int.natCast_nonneg k), r155 H, Apart, Int.toNat_natCast]
  omega

section
variable (H : Shape ℓ) (snd : Sound (c := c) written fixed (C b)) (lo : b ≤ 1221) (on : ∀ u, On C 1221 u)
include H snd lo on

/-- **Each line of the reductions that meets or accesses the array is sound.** -/
theorem can_reduce {p : Nat} (S : Sweep table c b p C r) {L : List Nat} (cl : Clear ℓ c 2048 L (C 1221)) (hp : p ∈ table.busy 1221 1478) :
    Can program c p (C p) := by
  rw [show table.busy 1221 1478 = [1225, 1226, 1233, 1234, 1241, 1242, 1249, 1250, 1257, 1258, 1266, 1268, 1270, 1273, 1278, 1283, 1288, 1293, 1298, 1303, 1308,
    1313, 1318, 1323, 1328, 1333, 1338, 1343, 1356, 1357, 1363, 1364, 1370, 1371, 1377, 1378, 1384, 1385, 1391, 1393, 1395, 1400, 1405, 1410, 1415, 1420,
    1425, 1430, 1435, 1440, 1445, 1450, 1455, 1460, 1465, 1470, 1474, 1475, 1476, 1477] from by by_reduction] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  lines_ hp [1225, 1226, 1233, 1234, 1241, 1242, 1249, 1250, 1257, 1258] => exact shfl% H S snd on c here_ 1213
  rcases hp with rfl | hp
  · have ph := (cl.phase (r := r) (b := 1221)).on (p := 1266) (S.take le_rfl) snd (by by_reduction) lo (by omega) le_rfl
    rw [show table.array_ 1221 1266 = [] from by by_reduction] at ph
    refine site_st S snd (by omega) (by rw [size]; omega) ph rfl (line := rfl) rfl (On C 1266) (fun _ => id) (fun u hu => ?_) (fun y hy => ?_) fun u v ne hu hv => ?_
    · have := H.lt u
      have dyn := H.dyn
      have at_ := inside_of H c (a := .disp 155 32 32) (w := 8) (by rfl) u
      refine ⟨at_, ?_⟩
      rw [value_disp (by decide), r155 H]
      change (1024 + 8 * (u.val / 32) + 32) % 2 ^ 32 + 8 ≤ 1024 + 2048
      omega
    · cases hy
    · exact .inl (leaders_apart H ne ((on1266 S snd lo on H le_rfl u).mp hu) ((on1266 S snd lo on H le_rfl v).mp hv) (k := 32))
  rcases hp with rfl | hp
  · exact bar% H S snd on 1268
  lines_ hp [1270, 1273, 1278, 1283, 1288, 1293, 1298, 1303, 1308, 1313, 1318, 1323, 1328, 1333, 1338, 1343] =>
    exact load% H S snd on here_ (fun u hu => by
      have w := weights_ S snd lo on H (by omega)
      unfold Words at w
      rw [← during S (p := 1269) (z := here_) (by by_reduction) (by omega) le_rfl here_ (by omega) le_rfl] at w
      exact Words.pairs_full (o := 32) w.1 w.2 rfl)
  lines_ hp [1356, 1357, 1363, 1364, 1370, 1371, 1377, 1378, 1384, 1385] => exact shfl% H S snd on c here_ 1394
  lines_ hp [1391] => exact store_ H S snd on here_ (fun u v ne hu hv => .inl (leaders_apart H ne ((on1391 S snd lo on H le_rfl u).mp hu)
    ((on1391 S snd lo on H le_rfl v).mp hv) (k := 328)))
  rcases hp with rfl | hp
  · exact bar% H S snd on 1393
  lines_ hp [1395, 1400, 1405, 1410, 1415, 1420, 1425, 1430, 1435, 1440, 1445, 1450, 1455, 1460, 1465, 1470] =>
    exact load% H S snd on here_ (fun u hu => by
      have w := numbers' S snd lo on H (by omega)
      unfold Words at w
      rw [← during S (p := 1394) (z := here_) (by by_reduction) (by omega) le_rfl here_ (by omega) le_rfl] at w
      exact Words.pairs_full (o := 328) w.1 w.2 rfl)
  lines_ hp [1474, 1475, 1476] => exact store_ H S snd on here_ (fun u v ne hu hv => absurd (Fin.ext
    (((by who H S snd on c u 1473 here_ 1439 : On C here_ u ↔ u.val = 0).mp hu).trans ((by who H S snd on c v 1473 here_ 1439 : On C here_ v ↔ v.val = 0).mp hv).symm)) ne)
  subst hp
  exact bar% H S snd on 1477

end

variable {t low high q g x mid n : Nat} {Q : Cfg ℓ.nthreads → Prop} {C0 : Cfg ℓ.nthreads}

/-- The chunks cover the row, where there are any. -/
theorem covered (small : voc ℓ < 2 ^ 32) (some_ : 0 < chunks ℓ) : voc ℓ ≤ 4096 * chunks ℓ := by unfold chunks at *; omega

/-- **The two reductions**: from the threads' shares to the four words. -/
theorem reduced (K : Known ℓ c) (W : Weighing ℓ c t low high q g x mid (chunks ℓ) C0) (here : ∀ u, (C0.st u).pc = 1221)
    (px : Pos (prb ℓ c x)) (pm : Pos mid) (isMid : Midpoint (prb ℓ c x) high mid) (some_ : 0 < chunks ℓ) (lt : x < voc ℓ)
    (cand : Less low (prb ℓ c x) = true)
    (rest : ∀ C m n' m' n'', Weighed ℓ c t low high q g x m n' mid m' n'' C → Wins program c Q n C) : Wins program c Q (n + (1478 - 1221)) C0 := by
  have H := K.shape
  obtain ⟨L, cl⟩ := W.clear
  refine Wins.run H.flat written fixed (by omega) (by rw [size]; omega) (by by_reduction) (fun u => (here u).ge) W.sound
    (fun C r h0 p hp S _ _ => ?_) fun C r h0 S snd => ?_
  · subst h0
    exact can_reduce H W.sound le_rfl here S cl hp
  subst h0
  have on : ∀ u, On C 1221 u := here
  have legal : Legal ℓ c (C 1478) := Legal.on S W.legal (by omega) le_rfl fun m hm => by
    rw [show globals 1221 1478 = [] from by by_reduction] at hm; cases hm
  -- thread 0's totals, and the words it leaves
  let u : Fin ℓ.nthreads := ⟨0, by have := H.threads; omega⟩
  have floats : ∀ j, line_ ℓ c j < 2 ^ 32 := row_lt fun j _ => K.probs j
  have w1 : _ = weight (line_ ℓ c) (prb ℓ c x) (chunks ℓ) := total_weight S W.sound le_rfl on H (u := u) (by omega) rfl
    (fun t => ran_pos floats px t (chunks ℓ)) fun u => (W.sums u).1.1
  have w2 : _ = weight (line_ ℓ c) mid (chunks ℓ) := total_weight' S W.sound le_rfl on H (u := u) (by omega) rfl
    (fun t => ran_pos floats pm t (chunks ℓ)) fun u => (W.sums u).2.1
  have n1 := total_count S W.sound le_rfl on H (u := u) (by omega) rfl fun u => (W.sums u).1.2
  have n2 := total_count' S W.sound le_rfl on H (u := u) (by omega) rfl fun u => (W.sums u).2.2
  rw [← S.kept (q := 1478) (by by_reduction) (by omega) (by omega) le_rfl] at w1 w2 n1 n2
  have on' : On C 1474 u := (on1474 S W.sound le_rfl on H (by omega) u).mpr rfl
  have s1 := store% S on' 1474 1478
  have s2 := store% S on' 1475 1478
  have s3 := store% S on' 1476 1478
  rw [w1, keep32 (weight_weigh floats px _).2.1.lt] at s1
  rw [w2, keep32 (weight_weigh floats pm _).2.1.lt, keep32 (tallies.lt n1)] at s2
  rw [keep32 (tallies.lt n2)] at s3
  have line : table.line 1477 = some (none, .bar (.imm 0) (.imm 0) .sync) := rfl
  have small := K.inputs.small
  have cover := covered small some_
  exact rest _ _ _ _ _ { Held.on S (by omega) W.toHeld legal (by by_reduction) with
    here := fun u => at% S (on u) 1478
    clear := fun far => (show reach.near 1478 = [185] from by by_reduction) ▸
      clear_of (Phase.start reach S (p := 1477) (by omega) (by omega) (fun u => at% S (on u) 1477) line far)
    token := fun u => kept% S (W.token u) 1478
    lt := lt
    candidate := cand
    prob := fun u => kept% S (W.prob u) 1478
    middle := fun u => kept% S (W.middle u) 1478
    midpoint := isMid
    words := ⟨s1, s2.1, s2.2, s3⟩
    weight := rfl
    count := count_row px cover small n1
    weight' := rfl
    count' := count_row pm cover small n2 }

/-- **The drawn token is weighed.** -/
theorem count (K : Known ℓ c) (P : Pivot ℓ c t low high q g x C0) (I : Span low high q)
    (rest : ∀ C m n' mid m' n'', Weighed ℓ c t low high q g x m n' mid m' n'' C → Wins program c Q n C) :
    Wins program c Q (n + 354 + 138 * chunks ℓ) C0 := by
  have px := (less_pos I.posLow (K.probs x) P.candidate).1
  refine (shares (n := n + (1478 - 1221)) K P I fun C mid isMid pm W here => ?_).mono (by omega)
  exact reduced K W here px pm isMid P.read P.lt P.candidate fun C m n' m' n'' => rest C m n' mid m' n''

end Lachesis.Samp
