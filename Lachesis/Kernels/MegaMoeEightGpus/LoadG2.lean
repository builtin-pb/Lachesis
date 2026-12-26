import Kernels.MegaMoeEightGpus.LoadG
import Kernels.MegaMoeEightGpus.CellsY

/-!
# What the matrix unit takes from the stages

Each of its products and copies of scales reads, in step `g`, bytes that fill the step's stage (`take_at`): rows of tokens as many as the task has, of the weights those that an FP4 or FP8 matrix has, and their scales. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- A product reads no map of a tensor. -/
theorem mma_ops {e : Env Nat Loc} {ss : List (Lachesis.Side Loc)} {x : Mma} {h : Nat} {rs : List (List Loc × AsyncOperand)} (hr : e.mmaReads x ss h = some rs) : ∀ p ∈ rs, ∀ m, p.2 ≠ .map m := by
  unfold Env.mmaReads at hr
  simp only [Option.bind_eq_bind] at hr
  obtain ⟨cc, -, hr⟩ := Option.bind_eq_some_iff.1 hr
  intro p hp m
  split at hr
  all_goals
    obtain ⟨as, has, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨bs, hbs, hr⟩ := Option.bind_eq_some_iff.1 hr
    split at hr
  all_goals
    obtain ⟨cs, hcs, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨fs, hfs, hr⟩ : ∃ fs : List (List Loc × AsyncOperand), (∀ p ∈ fs, ∀ m, p.2 ≠ .map m) ∧ some (as :: bs ++ cs ++ fs) = some rs := by
      split at hr
      · exact ⟨[], by simp, by simpa using hr⟩
      · obtain ⟨fa, -, hr⟩ := Option.bind_eq_some_iff.1 hr
        obtain ⟨fb, -, hr⟩ := Option.bind_eq_some_iff.1 hr
        refine ⟨_, ?_, by simpa only [Option.pure_def, Option.bind_some] using hr⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false]
        rintro q (rfl | rfl) <;> simp
    simp only [Option.some.injEq] at hr
    subst hr
    rcases List.mem_append.1 hp with hp | hp
    swap
    · exact hfs p hp m
    rcases List.mem_cons.1 hp with rfl | hp
    · simp only [Option.map_eq_some_iff] at has
      obtain ⟨_, -, rfl⟩ := has; simp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨c', -, hpc⟩ := mapM_mem hbs p hp
      simp only [Option.map_eq_some_iff] at hpc
      obtain ⟨_, -, rfl⟩ := hpc; simp
    · first
      | (simp only [Option.map_eq_some_iff] at hcs
         obtain ⟨ds, -, rfl⟩ := hcs
         split at hp
         · cases hp
         · rw [List.mem_singleton.1 hp]; simp)
      | (cases hcs; cases hp)

/-- At these lines the step's number and the turn's are in this relation. -/
theorem takes_lap : ∀ x ∈ takeL, 24 ≤ x.1 ∧ x.1 < 6503 ∧ x.2 ≤ 1 ∧ termAt mmP.T x.1 = some (st 129442 129443 (x.2 + 1)) ∧ (standAt mmT.T x.1).any deepOk = true := by decide +kernel
theorem lap_num {x y δ s : Nat} (hx : x ≤ 5) (hy : y ≤ 1) (hδ : δ ≤ 1) (h : (((x + y * 6 % 2 ^ 32) % 2 ^ 32 + (δ + 1)) % 2 ^ 32) % 2 ^ 32 % 12 = (s + 1) % 12) : (x + δ) % 6 = s % 6 := by
  have e : (((x + y * 6 % 2 ^ 32) % 2 ^ 32 + (δ + 1)) % 2 ^ 32) % 2 ^ 32 = x + y * 6 + (δ + 1) := by omega
  rw [e] at h; omega
theorem cp_split : ∀ x ∈ takeL, x.1 ∈ cpLs ∨ ∃ j, (x.1, x.2, j) ∈ mulL := by
  have key : ∀ x ∈ takeL, x.1 ∈ cpLs ∨ ∃ j ∈ [0, 1, 2, 3], (x.1, x.2, j) ∈ mulL := by decide
  exact fun x h => (key x h).imp_right fun ⟨j, _, h⟩ => ⟨j, h⟩

variable {k : Job} {C : Calls} {W : World k C}
namespace World

/-- **The step of a line at which the matrix unit takes from a stage.** -/
theorem take_step {t : Thread k} {i δ : Nat} (hx : (W.pc t i, δ) ∈ takeL) (hi : i < (W.runs t).length) (hp : W.Past t i) (hw : wp t = 6) (hr : rk t = 0) :
    ∃ n g, rnd W t i = n + 1 ∧ stp W t i = g + 1 ∧ turnOf W t.1 g = n ∧ (W.ρ t i 129442 + δ) % 6 = g % 6 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := takes_lap _ hx
  simp only at h1 h2 h3 h4 h5
  obtain ⟨s, h6, h7⟩ := (Option.any_eq_true _ _).1 h5
  obtain ⟨n, g, g1, g2, g3⟩ := in_round (by omega) hi.le hp (by unfold tlen; omega) (by rw [hw, hr]; exact h6) h7
  have hs := (fit hi.le hp ⟨h1, h2⟩).1.small
  have hl := laps (F := MegaMoeEightGpus.st 129442 129443 (δ + 1)) (by omega) hi hp (by unfold tlen; omega) (by rw [hw, hr]; exact h4)
  simp only [MegaMoeEightGpus.st, twelveT, addT, mulT, remT, Term.eval, op_add, op_mul, op_rem _ 12 (by decide)] at hl
  exact ⟨n, g, g1, g2, g3, lap_num (hs 129442 5 (by decide)) (hs 129443 1 (by decide)) h3 (by rw [hl, g2])⟩

/-- **What the matrix unit reads of the stages**, at one of its lines: one kind of what fills the step's stage, in one block of the pair. -/
theorem take_at (TN : Sums W) {t : Thread k} {i δ : Nat} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hp : W.Past t i) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) (hx : (W.pc t i, δ) ∈ takeL) {un : List (Access Loc Nat .unit)} (hun : un ∈ rc.unit) {b0 : Access Loc Nat .unit} (hb0 : b0 ∈ un) (hw : b0.op.writes = false) {c o : Nat} (hm : sm k c o ∈ b0.fp) :
    (wp t = 6 ∧ rk t = 0 ∧ ld t.1 = ld c) ∧ (∀ l ∈ b0.fp, ∃ o', l = sm k c o') ∧ (∃ o1 v, b0.op = .read .weak (.feed o1) v ∧ ∀ m, o1 ≠ .map m) ∧ ∃ g j, stp W t i = g + 1 ∧ (3 ≤ j ∧ j ≤ 6) ∧ W.InStage t.1 g j o := by
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have N := W.nx hr
  have hok := List.all_eq_true.1 takes_ok _ hx
  have hs6 : (W.ρ t i 129442 + δ) % 6 < 6 := Nat.mod_lt _ (by decide)
  have hsm : smBytes = 229764 := rfl
  unfold takeOk at hok
  simp only at hok
  rw [Bool.and_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, decide_eq_true_eq] at hok
  obtain ⟨h24, hok⟩ := hok
  -- an operand's value by trying, with the number of the turn's stage
  have look : ∀ {tm : Term} {P : (w r l : Nat) → (Nat → Nat) → Nat → Bool}, (onTurn (W.pc t i) tm && tryAt (W.pc t i) tm P) = true → ∃ σ : Nat → Nat, σ 129442 = W.ρ t i 129442 ∧ P (wp t) (rk t) (ln t) σ (tm.eval (W.ρ t i)) = true := fun h => by
    rw [Bool.and_eq_true] at h
    obtain ⟨σ, h1, h2⟩ := tried hi hp h24 h.2
    obtain ⟨u, h3, h4⟩ := List.any_eq_true.1 h.1
    rw [Nat.beq_eq] at h4; subst h4
    exact ⟨σ, h2 _ h3 (by decide), h1⟩
  rcases cp_split _ hx with hcp | ⟨j, hmul⟩
  · -- a copy of scales
    obtain ⟨h4, h3, n, r, w, q, tq, L, u, e1, e2, e3, e4, e5, -, ⟨a, hln⟩, e6, e7, e8, e9⟩ := cp_at TN hr hp hv hcp
    obtain ⟨n', g, g1, g2, g3, g4⟩ := take_step hx hi hp h4 h3
    rw [hln] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq, true_and] at hok
    obtain ⟨tb, b1, b2⟩ := (Option.any_eq_true _ _).1 hok
    obtain rfl : tb = tq := Option.some.inj (b1.symm.trans e6)
    obtain ⟨σ, h1, h2⟩ := look b2
    simp only [h1, Bool.and_eq_true, Nat.beq_eq] at h2
    have h5 := h2.2
    rw [← e7, g4] at h5
    rw [g4] at hs6
    obtain ⟨m, hn, hm18, hj⟩ : ∃ m, w = cpV m ∧ m < 18 ∧ ∃ j ∈ [4, 6], stOff j (g % 6) ≤ 219136 + 512 * m ∧ 219136 + 512 * m + 512 ≤ stOff j (g % 6) + stLen j := by
      generalize g % 6 = s at h5 hs6 ⊢
      cases hc : (Nat.beq (W.pc t i) 2216 || Nat.beq (W.pc t i) 2315) with
      | true =>
        rw [hc] at h5
        simp only [Bool.cond_true, Nat.beq_eq] at h5
        exact ⟨_, h5, by omega, 6, by decide, by simp only [stOff, stLen, show Nat.beq 6 3 = false from rfl, show Nat.beq 6 4 = false from rfl, show Nat.beq 6 5 = false from rfl, Bool.cond_false]; omega⟩
      | false =>
        rw [hc] at h5
        simp only [Bool.cond_false, Bool.or_eq_true, Nat.beq_eq] at h5
        have e : ∀ s, stOff 4 s = 219136 + 1024 * s := fun _ => rfl
        have e' : stLen 4 = 1024 := rfl
        rcases h5 with h5 | h5 <;> exact ⟨_, h5, by omega, 4, by decide, by rw [e, e']; omega⟩
    rw [e8] at hun
    obtain ⟨j0, hj0, rfl⟩ := List.mem_map.1 hun
    have hj0 := List.mem_range.1 hj0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb0
    rcases hb0 with rfl | rfl
    swap
    · cases hw
    obtain ⟨ss, cc, dc, k1, k2, k3, k4⟩ := e9 j0 hj0
    have hmid := List.all_eq_true.1 stage_cps m (List.mem_range.2 hm18)
    rw [← hn, k3, Option.any_some] at hmid
    obtain ⟨lls, g7, hfl⟩ := Option.map_eq_some_iff.1 k4
    obtain ⟨i2, hi2, hsh⟩ := (side_of W.set k1).2 cc (List.mem_of_getElem? k2)
    have key : ∀ l ∈ L j0, ∃ o, l = sm k (ld t.1 + i2) o ∧ 219136 + 512 * m ≤ o ∧ o < 219136 + 512 * m + 512 := fun l hl => by
      rw [← hfl] at hl
      obtain ⟨l1, g8, g9⟩ := List.mem_flatten.1 hl
      obtain ⟨⟨r', j'⟩, m1, m2⟩ := mapM_mem g7 _ g8
      have m3 := List.all_eq_true.1 hmid _ m1
      simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at m3
      simp only at m2
      generalize dc.address false 4 r' j' = v1 at *
      obtain ⟨⟨w', a'⟩, m4, m2⟩ := bind_iff.1 m2
      rw [hsh v1 (by omega) (by omega)] at m4
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj m4)
      obtain ⟨j', m5, m6⟩ := mem_bytes m2 g9
      obtain ⟨c', o', m7, -, m8, m9, rfl⟩ := W.set.both_inv t m6
      have m9 : adr (ld t.1 + i2) (v1 - 1024 + j') = adr c' o' := by rw [← m9, adr_def, adr_def]; omega
      obtain ⟨rfl, rfl⟩ := adr_pair m7 hi2 (by omega) m8 m9
      exact ⟨_, rfl, by omega, by omega⟩
    obtain ⟨o1, k5, k6⟩ := key _ hm
    obtain ⟨rfl, rfl⟩ := sm_inj k5
    obtain ⟨j, hj, h6, h7⟩ := hj
    refine ⟨⟨h4, h3, by unfold ld; omega⟩, fun l hl => let ⟨o2, h5, _⟩ := key l hl; ⟨o2, h5⟩, ⟨_, _, rfl, by intro m h; cases h⟩, g, j, g2, ?_, by omega, ?_, ?_⟩
    · exact (by decide : ∀ j ∈ [4, 6], 3 ≤ j ∧ j ≤ 6) j hj
    · rw [ite_eq_right ((by decide : ∀ j ∈ [4, 6], j ≠ 3) j hj)]; omega
    · intro h; exact absurd h ((by decide : ∀ j ∈ [4, 6], j ≠ 5) j hj)
  · -- a product
    obtain ⟨h4, h3, n, h, vx, vb, kd, acc, ss, rs, ds, v, u, y, b, i', en, sc, a, e1, e2, e3, e4, e5, e6, e7, e8, e9, hln, y1, y2, -, e10, e11⟩ := mma_at TN hr hp hv hmul
    obtain ⟨n', g, g1, g2, g3, g4⟩ := take_step hx hi hp h4 h3
    obtain rfl : n' = n := by omega
    rw [hln] at hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨hy, hb⟩ := hok
    obtain ⟨ty, q1, q2⟩ := (Option.any_eq_true _ _).1 hy
    obtain ⟨tb, q3, q4⟩ := (Option.any_eq_true _ _).1 hb
    obtain ⟨σ, h1, h2⟩ := look q2
    obtain ⟨τ, h1', h2'⟩ := look q4
    simp only [h1, Bool.and_eq_true] at h2
    simp only [h1'] at h2'
    obtain ⟨qa, r1, r2⟩ := List.any_eq_true.1 h2.2
    obtain ⟨qb, r1', r2'⟩ := List.any_eq_true.1 h2'
    rw [Nat.beq_eq, g4] at r2 r2'
    rw [g4] at hs6
    have vy := rd_ok N.win N.lt32 N.on.2 q1
    have vb' := rd_ok N.win N.lt32 N.on.2 q3
    rw [y1, r2] at vy; rw [y2, r2'] at vb'
    cases vy; cases vb'
    have hrow := List.all_eq_true.1 stage_rows _ (List.mem_range.2 hs6)
    rw [Bool.and_eq_true] at hrow
    rw [e11] at hun
    obtain ⟨j1, g5, rfl⟩ := List.mem_map.1 hun
    obtain ⟨g6, -⟩ := e10 j1 (List.mem_range.1 g5)
    rcases List.mem_append.1 hb0 with hb0 | hb0
    swap
    · split at hb0
      · cases hb0
      · rw [List.mem_singleton.1 hb0] at hw; cases hw
    obtain ⟨⟨⟨fp, op⟩, q⟩, g7, rfl⟩ := List.mem_map.1 hb0
    have hr16 : r16 h = (h + 15) / 16 * 16 := rfl
    have g8 := List.fst_mem_of_mem_zipIdx g7
    obtain ⟨s1, s2, s3⟩ := mma_rows W.set e8 (by omega) (by omega) (by omega) hrow.1 hrow.2 (List.mem_range.1 r1) (List.mem_range.1 r1') g6 g8 hm
    refine ⟨⟨h4, h3, s1⟩, s2, ⟨_, _, rfl, mma_ops g6 _ g8⟩, ?_⟩
    have e5' : ∀ s, stOff 5 s = 120832 + 16384 * s := fun _ => rfl
    have e3' : ∀ s, stOff 3 s = 47104 + 12288 * s := fun _ => rfl
    rcases s3 with ⟨s3, s4, s5⟩ | ⟨s3, s4⟩
    · refine ⟨g, 5, g2, by decide, by rw [e5']; exact s3, by rw [e5']; exact s4, fun _ hh => s5 ?_⟩
      rw [g3] at hh
      have := (half_iff e6).1 hh
      rw [ite_eq_left (by omega)]
    · refine ⟨g, 3, g2, by decide, by rw [e3']; exact s3, ?_, fun h => by cases h⟩
      rw [e3', ite_eq_left rfl, g3, tileB, rowsAt_eq e3 e4 e2]; omega
end World
end Lachesis.MegaMoeEightGpus
