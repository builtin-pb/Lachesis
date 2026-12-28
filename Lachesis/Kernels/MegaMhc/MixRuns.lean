import Kernels.MegaMhc.Bytes
import Kernels.MegaMhc.SplitRuns
import Kernels.MegaMhc.MixNums

/-! # Mix's numbers for a token

`Ways.mix_run`: the numbers that a warp of Mix has over token `T` are a `MixRun` of the row, of the sums and products that the splits' warps store. `Ways.mix_out`: it stores the three outputs. -/

namespace Lachesis.MegaMhc
open Front Flow Exec

/-! ## The legs -/

/-- The leg `k` of a token of `n` passes. -/
def mixTag (n : Nat) (z : Bool) (k l : Nat) : Tag :=
  if k = 0 then .tok (if l < 4 then 0 else if l < 8 then 1 else if l < 20 then 2 else if l < 24 then 3 else 4) (decide (n < 2)) else if k = n then .tokE (decide (23 < l)) z else .pass (decide (k + 1 = n))

theorem body_log : ∀ o : Bool, ∀ l < 32, (Tag.tok (if l < 4 then 0 else if l < 8 then 1 else if l < 20 then 2 else if l < 24 then 3 else 4) o).log = mixBody o l := by
  intro o l hl
  interval_cases l <;> rfl
theorem mixTag_log {n : Nat} (hn : 1 ≤ n) (z : Bool) {k l : Nat} (hl : l < 32) : (mixTag n z k l).log = mixLeg n z k l := by
  unfold mixTag mixLeg
  split
  · rw [body_log _ l hl]; congr 1
    cases h : decide (n < 2) with
    | true => have := of_decide_eq_true h; obtain rfl : n = 1 := by omega
              rfl
    | false => have := of_decide_eq_false h; exact (beq_eq_false_iff_ne.2 (by omega)).symm
  split
  · unfold mixEnd
    by_cases h : l < 24
    · rw [show Nat.blt l 24 = true by rw [Nat.blt_eq]; exact h, decide_eq_false (by omega)]; cases z <;> rfl
    · rw [show Nat.blt l 24 = false by rw [← Bool.not_eq_true, Nat.blt_eq]; exact h, decide_eq_true (by omega)]; cases z <;> rfl
  · unfold mixPass
    by_cases h : k + 1 = n
    · rw [decide_eq_true h, beq_iff_eq.2 h]; rfl
    · rw [decide_eq_false h, beq_eq_false_iff_ne.2 h]; rfl

namespace Ways
variable {S : Launches} {X : Run S} (W : Ways X) (κ : Fin S.launches.length)

/-- Lane `l` of the warp of token `T`, and its numbers over leg `k` of the token's. -/
noncomputable abbrev mixer (T l : Nat) : Threads S := W.at_ κ (T / 4 % 148) (16 + T % 4) l
noncomputable abbrev mixLegOf (T k l : Nat) : Nat := W.legOf (W.mixer κ T l) (((input S.launches[κ].ℓ T).iters + 1) * (T / 592) + k)
noncomputable abbrev mixAt (T k l : Nat) : Valuation := W.val (W.mixer κ T l) (W.mixLegOf κ T k l)
noncomputable abbrev mixLast (T : Nat) : Bool := decide (T / 592 + 1 = (W.who (W.mixer κ T 0)).tokens)

variable {W κ} {T : Nat}

theorem mixer_is {l : Nat} (hl : l < 32) : (W.mixer κ T l).1 = κ ∧ (W.who (W.mixer κ T l)).b = T / 4 % 148 ∧ (W.who (W.mixer κ T l)).w = 16 + T % 4 ∧ (W.who (W.mixer κ T l)).l = l :=
  W.at_is κ (Nat.mod_lt _ (by omega)) (by omega) hl

theorem mix_leg (hT : T < Job.rows ⟨S, κ⟩) {k l : Nat} (hl : l < 32) (hk : k ≤ (input S.launches[κ].ℓ T).iters) :
    W.tag (W.mixer κ T l) (W.mixLegOf κ T k l) = some (mixTag (input S.launches[κ].ℓ T).iters (W.mixLast κ T) k l, (W.who (W.mixer κ T l)).spell (T / 592) k) ∧ (W.who (W.mixer κ T l)).token (T / 592) = T ∧ W.mixLegOf κ T (k + 1) l = W.mixLegOf κ T k l + 1 := by
  obtain ⟨e1, e2, e3, e4⟩ := mixer_is (W := W) (κ := κ) (T := T) hl
  obtain ⟨e0, d2, d3, -⟩ := mixer_is (W := W) (κ := κ) (T := T) (l := 0) (by omega)
  have hi : (W.who (W.mixer κ T l)).iters = (input S.launches[κ].ℓ T).iters := (W.isPrm _ 214).trans (by rw [e1]; exact (Setup.given_input (k := ⟨S, κ⟩) T).2.2.2.2.1)
  unfold mixLegOf
  rw [← hi] at hk ⊢
  have hr : (W.who (W.mixer κ T l)).rows = Job.rows ⟨S, κ⟩ := by rw [W.rows_eq, e1]
  have hr0 : (W.who (W.mixer κ T 0)).rows = Job.rows ⟨S, κ⟩ := by rw [W.rows_eq, e0]
  have htok : (W.who (W.mixer κ T l)).token (T / 592) = T := by simp only [Who.token, e2, e3]; omega
  have hz : (W.who (W.mixer κ T 0)).tokens = (W.who (W.mixer κ T l)).tokens := by unfold Who.tokens Who.token; rw [hr, hr0, e2, e3, d2, d3]
  have hn : T / 592 < (W.who (W.mixer κ T l)).tokens := by unfold Who.tokens; simp only [Who.token, e2, e3, hr] at htok ⊢; omega
  unfold mixLast
  rw [hz]
  clear hi hr hr0 e1 e0 hz d2 d3
  generalize W.mixer κ T l = v at *
  have htu : (W.who v).turns = ((W.who v).iters + 1) * (W.who v).tokens := by unfold Who.turns; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have hi' : ((W.who v).iters + 1) * (T / 592) + k < (W.who v).turns := by
    rw [htu]
    calc _ < ((W.who v).iters + 1) * (T / 592 + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ hn
  obtain ⟨h1, h2⟩ := W.legOf_tag v hi'
  refine ⟨h2.trans ?_, htok, by unfold legOf at h1 ⊢; have := W.skip_le v; omega⟩
  unfold Who.turn
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have d1 : (((W.who v).iters + 1) * (T / 592) + k) / ((W.who v).iters + 1) = T / 592 := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (Nat.lt_succ_of_le hk), Nat.add_zero]
  have d2 : (((W.who v).iters + 1) * (T / 592) + k) % ((W.who v).iters + 1) = k := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hk)]
  dsimp only
  rw [d1, d2]
  unfold Who.lane mixTag
  rw [e4]

/-! ## A token -/

set_option maxRecDepth 100000 in
theorem tok_on : ∀ o : Bool, ∀ c < 4, ((Nat.ble 3 c || (Tag.tok c o).log.on false 3751 0 .squares 1) && ((List.range 20).all fun s => (Tag.tok c o).log.on false (3770 + 2 * s) 0 (.products s) 1) && (Tag.tok c o).log.on false 3818 0 .base 1 && (Tag.tok c o).log.scales?) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem drain_on : ∀ q < 4, ∀ w e z : Bool, ((Tag.drain w e q false z).log.on true 3657 0 .square 1 && [false, true].all fun h => (List.range 3).all fun n => (List.range 2).all fun b =>
    (Tag.drain w e q h z).log.on true ([3609, 3612, 3617, 3618, 3623, 3624].getD (2 * n + b) 0) 0 (.product b n) 2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem end_on : ∀ z : Bool, (Tag.tokE false z).log.on true 3881 0 .new 1 = true := by decide +kernel

/-- What Mix takes from the splits: the sums and the products that it loads are the words that warps 12 to 15 store. -/
theorem mix_scratch (h : ∀ u : Threads S, u.1 = κ → X.Left u) (hT : T < Job.rows ⟨S, κ⟩) {l : Nat} (hl : l < 24) :
    (∀ (_ : l < 20), W.squareAt κ (20 * (T / 64) + l) (T % 64) < 2 ^ 32 → W.mixAt κ T 0 l ((mixLeg (input S.launches[κ].ℓ T).iters (W.mixLast κ T) 0 l).at 3751 0 0) = W.squareAt κ (20 * (T / 64) + l) (T % 64)) ∧
    ∀ s < 20, W.productAt κ (20 * (T / 64) + s) (T % 64) l < 2 ^ 32 → W.mixAt κ T 0 l ((mixLeg (input S.launches[κ].ℓ T).iters (W.mixLast κ T) 0 l).at (3770 + 2 * s) 0 0) = W.productAt κ (20 * (T / 64) + s) (T % 64) l := by
  obtain ⟨e1, e2, e3, e4⟩ := mixer_is (W := W) (κ := κ) (T := T) (l := l) (by omega)
  obtain ⟨hx, htok, -⟩ := mix_leg (W := W) hT (l := l) (by omega) (Nat.zero_le _)
  have hit : 1 ≤ (input S.launches[κ].ℓ T).iters := (Setup.given_iters (X.setup κ)).1
  rw [← mixTag_log hit _ (by omega : l < 32)]
  have hc : (if l < 4 then 0 else if l < 8 then 1 else if l < 20 then 2 else if l < 24 then 3 else 4) < 4 := by split_ifs <;> omega
  have hc3 : l < 20 → (if l < 4 then 0 else if l < 8 then 1 else if l < 20 then 2 else if l < 24 then 3 else 4) < 3 := by intro; split_ifs <;> omega
  have on := tok_on (decide ((input S.launches[κ].ℓ T).iters < 2)) _ hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range] at on
  have hr : (W.who (W.mixer κ T l)).rows = Job.rows ⟨S, κ⟩ := by rw [W.rows_eq, e1]
  constructor
  · intro h20 hlt
    obtain ⟨g1, g2, g3, g4⟩ := W.at_is κ (c := (20 * (T / 64) + l) % 148) (w := 12 + T % 64 / 16) (l := T % 64 % 16) (Nat.mod_lt _ (by omega)) (by omega) (by omega)
    obtain ⟨a, ha, hy, -⟩ := drain_leg (W := W) (κ := κ) (d := 20 * (T / 64) + l) (by omega) (p := T % 64 / 16) (l := T % 64 % 16) (by omega) (by omega)
    have t1 : (W.who (W.at_ κ ((20 * (T / 64) + l) % 148) (12 + T % 64 / 16) (T % 64 % 16))).tiles = (Job.rows ⟨S, κ⟩ + 63) / 64 := by unfold Who.tiles; rw [W.rows_eq, g1]
    rw [show Nat.ble 16 (T % 64 % 16) = false by rw [← Bool.not_eq_true, Nat.ble_eq]; omega] at hy
    have don := drain_on ((20 * (T / 64) + l) / 148 % 4) (by omega) (T % 64 / 16 == 0) (W.elAt κ (20 * (T / 64) + l) (12 + T % 64 / 16) (T % 64 % 16)) (W.lastAt κ (20 * (T / 64) + l))
    rw [Bool.and_eq_true] at don
    refine (scratch_word (h _ g1) hy nofun (cnt := 1) don.1 (by simp [Tag.heap]) rfl (i := 0) (by omega) (h _ e1) hx nofun (cnt' := 1) (on.1.1.1.resolve_left (by have := hc3 h20; omega)) (by omega)
      (by simp [Tag.heap, mixTag, hc3 h20]) rfl (i' := 0) (by omega) (g1.trans e1.symm) ?_).trans ?_
    · simp only [Glo.off, t1, ha, g3, g4, e4]
      simp only [Who.spell, htok, Who.tiles, hr]
      omega
    · refine Eq.trans ?_ (Nat.mod_eq_of_lt hlt)
      unfold squareAt drainOut drainLeg
      rw [show Nat.ble 16 (T % 64 % 16) = false by rw [← Bool.not_eq_true, Nat.ble_eq]; omega]
      rfl
  · intro s hs hlt
    obtain ⟨d, hd⟩ : ∃ d, d = 20 * (T / 64) + s := ⟨_, rfl⟩
    obtain ⟨p, hp⟩ : ∃ p, p = T % 64 / 16 := ⟨_, rfl⟩
    obtain ⟨i, hi⟩ : ∃ i, i = T % 64 % 16 := ⟨_, rfl⟩
    rw [← hd] at hlt ⊢
    have hd' : d < 20 * ((Job.rows ⟨S, κ⟩ + 63) / 64) := by omega
    have hdl : drainLane i l < 32 := by unfold drainLane; omega
    obtain ⟨g1, g2, g3, g4⟩ := W.at_is κ (c := d % 148) (w := 12 + p) (l := drainLane i l) (Nat.mod_lt _ (by omega)) (by omega) hdl
    obtain ⟨a, ha, hy, -⟩ := drain_leg (W := W) (κ := κ) hd' (p := p) (l := drainLane i l) (by omega) hdl
    have don := drain_on (d / 148 % 4) (by omega) (p == 0) (W.elAt κ d (12 + p) (drainLane i l)) (W.lastAt κ d)
    rw [Bool.and_eq_true] at don
    have don := List.all_eq_true.1 don.2 (Nat.ble 16 (drainLane i l)) (by cases Nat.ble 16 (drainLane i l) <;> simp)
    have don := List.all_eq_true.1 (List.all_eq_true.1 don (l / 8) (List.mem_range.2 (by omega))) (i / 8) (List.mem_range.2 (by omega))
    refine (scratch_word (h _ g1) hy nofun (cnt := 2) don (by
        simp only [Tag.heap, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
        exact .inr ⟨i / 8, by omega, l / 8, by omega, rfl⟩) rfl (i := l % 2) (by omega) (h _ e1) hx nofun (cnt' := 1) (on.1.1.2 s hs) (by omega)
      (by simp only [Tag.heap, mixTag, ite_true, List.mem_append, List.mem_map, List.mem_range]; exact .inr ⟨s, hs, rfl⟩) rfl (i' := 0) (by omega) (g1.trans e1.symm) ?_).trans ?_
    · simp only [Glo.off, ha, g3, g4, e4]
      simp only [Who.spell, htok, laneRow, drainLane]
      omega
    · refine Eq.trans ?_ (Nat.mod_eq_of_lt hlt)
      have e := (drain_run (W := W) h hd' (p := p) (by omega)).products (i := i) (j := l) (by omega) (by omega)
      rw [ite_eq_left (by omega), show 16 * p + i = T % 64 by omega] at e
      exact congrArg (· % 2 ^ 32) e

/-- **Mix over token `T` is a run of its row**, of the words that the splits' warps store. -/
theorem mix_run (h : ∀ u : Threads S, u.1 = κ → X.Left u) (hT : T < Job.rows ⟨S, κ⟩) (hs : ∀ s < 20, W.squareAt κ (20 * (T / 64) + s) (T % 64) < 2 ^ 32) (hp : ∀ j < 24, ∀ s < 20, W.productAt κ (20 * (T / 64) + s) (T % 64) j < 2 ^ 32) :
    MixRun (input S.launches[κ].ℓ T) (W.mixLast κ T) (fun s => W.squareAt κ (20 * (T / 64) + s) (T % 64)) (fun j s => W.productAt κ (20 * (T / 64) + s) (T % 64) j) (W.mixAt κ T) := by
  have hit : 1 ≤ (input S.launches[κ].ℓ T).iters := (Setup.given_iters (X.setup κ)).1
  have hc : ∀ l < 24, (if l < 4 then 0 else if l < 8 then 1 else if l < 20 then 2 else if l < 24 then 3 else 4) < 4 := by intro l hl; split_ifs <;> omega
  have hon := fun l hl => by
    have on := tok_on (decide ((input S.launches[κ].ℓ T).iters < 2)) _ (hc l hl)
    simp only [Bool.and_eq_true] at on
    exact on
  refine ⟨hit, fun k hk => ?_, fun k hk l hl => ?_, fun k hk l hl i hi t ht => ?_, fun l hl => (mix_scratch h hT (by omega)).1 hl (hs l hl), fun l hl s hs' => (mix_scratch h hT hl).2 s hs' (hp l hl s hs'), fun l hl => ?_, fun l hl => ?_⟩
  · have e := fun l => W.legOf_same (u := W.mixer κ T 0) (v := W.mixer κ T l) ((W.at_launch κ _ _ _).trans (W.at_launch κ _ _ _).symm) (((input S.launches[κ].ℓ T).iters + 1) * (T / 592) + k)
    have R := W.runs h (κ := κ) (c := T / 4 % 148) (w := 16 + T % 4) (Nat.mod_lt _ (by omega)) (by omega) (by omega) (j := W.mixLegOf κ T k 0) (P := mixLeg (input S.launches[κ].ℓ T).iters (W.mixLast κ T) k) fun l hl =>
      ⟨(mixTag (input S.launches[κ].ℓ T).iters (W.mixLast κ T) k l, (W.who (W.mixer κ T l)).spell (T / 592) k), by have := (mix_leg (W := W) hT hl hk).1; unfold mixLegOf at this ⊢; rwa [e l] at this, by unfold mixTag; split_ifs <;> exact nofun, mixTag_log hit _ hl⟩
    exact (funext fun l => by unfold mixAt mixLegOf; rw [e l] : W.mixAt κ T k = _) ▸ R
  · obtain ⟨e1, -⟩ := mixer_is (W := W) (κ := κ) (T := T) hl
    have hx := (mix_leg (W := W) hT hl hk).1
    have g := Setup.given_input (k := ⟨S, κ⟩) T
    have low : ∀ v, sure v = true → 19 ≤ v → W.mixAt κ T k l v = given ⟨S, κ⟩ (parAt v) (parSize v) := fun v hv h19 => by
      refine (W.val_low _ hx hv).trans ?_
      obtain ⟨n, rfl⟩ : ∃ n, v = n + 19 := ⟨v - 19, by omega⟩
      exact (W.isPrm _ _).trans (by rw [e1])
    exact ⟨(low 210 rfl (by omega)).trans g.1, (low 211 rfl (by omega)).trans g.2.1, (low 212 rfl (by omega)).trans g.2.2.1, (low 213 rfl (by omega)).trans g.2.2.2.1⟩
  · obtain ⟨e1, -⟩ := mixer_is (W := W) (κ := κ) (T := T) hl
    obtain ⟨hx, -, hn⟩ := mix_leg (W := W) hT hl (Nat.le_of_lt hk)
    have hy := (mix_leg (W := W) hT hl (Nat.succ_le_of_lt hk)).1
    unfold mixAt
    rw [← mixTag_log hit _ hl] at ht
    rw [hn] at hy ⊢
    refine W.handed (h _ e1) hx (by unfold mixTag; split_ifs <;> exact nofun) hy (k := i) (r := freeM.getD i 0) (by omega) ?_ ht
    have hf : (mixTag (input S.launches[κ].ℓ T).iters (W.mixLast κ T) (k + 1) l).free = freeM := by unfold mixTag; rw [ite_eq_right (Nat.succ_ne_zero k)]; split <;> rfl
    change (mixTag (input S.launches[κ].ℓ T).iters (W.mixLast κ T) (k + 1) l).free[i]? = _
    rw [hf]; interval_cases i <;> rfl
  · obtain ⟨e1, -, -, e4⟩ := mixer_is (W := W) (κ := κ) (T := T) (l := l) (by omega)
    rw [← mixTag_log hit _ (by omega : l < 32)]
    refine (scale_word (h _ e1) (mix_leg (W := W) hT (by omega) (Nat.zero_le _)).1 nofun (hon l hl).2).trans ?_
    rw [e1, e4]
    change KLaunch.word _ _ = KLaunch.word _ _
    congr 3
    split_ifs <;> omega
  · obtain ⟨e1, -, -, e4⟩ := mixer_is (W := W) (κ := κ) (T := T) (l := l) (by omega)
    rw [← mixTag_log hit _ (by omega : l < 32)]
    refine (input_word (h _ e1) (mix_leg (W := W) hT (by omega) (Nat.zero_le _)).1 nofun (cnt := 1) (hon l hl).1.2 (by omega) (by simp [Tag.heap, mixTag, hc l hl]) (by simp [Glo.buf, inputs]) (i := 0) (by omega) (o := l) (by simp only [Glo.off, e4])).trans ?_
    rw [e1]; rfl

/-- **What Mix stores for token `T`** is its last word, in one of three outputs. -/
theorem mix_out (h : ∀ u : Threads S, u.1 = κ → X.Left u) (hT : T < Job.rows ⟨S, κ⟩) {l : Nat} (hl : l < 24) {b : Buf} {o : Nat} (hb : b = if l < 4 then .newPre else if l < 8 then .newPost else .newComb)
    (ho : o = if l < 4 then 4 * T + l else if l < 8 then 4 * T + (l - 4) else 16 * T + (l - 8)) (hv : mixWord (input S.launches[κ].ℓ T).iters (W.mixLast κ T) (W.mixAt κ T) l < 2 ^ 32) :
    Output X.H κ b 4 o (mixWord (input S.launches[κ].ℓ T).iters (W.mixLast κ T) (W.mixAt κ T) l) := by
  have hit : 1 ≤ (input S.launches[κ].ℓ T).iters := (Setup.given_iters (X.setup κ)).1
  obtain ⟨e1, -, -, e4⟩ := mixer_is (W := W) (κ := κ) (T := T) (l := l) (by omega)
  obtain ⟨hx, htok, -⟩ := mix_leg (W := W) hT (l := l) (by omega) le_rfl
  have ht : ∀ n z, 1 ≤ n → mixTag n z n l = .tokE false z := fun n z hn => by unfold mixTag; rw [ite_eq_right (by omega), ite_eq_left rfl, decide_eq_false (by omega)]
  rw [ht _ _ hit] at hx
  have hw : mixWord (input S.launches[κ].ℓ T).iters (W.mixLast κ T) (W.mixAt κ T) l = ((Tag.tokE false (W.mixLast κ T)).log.arg 3881 0 (1 + 0)).eval (W.mixAt κ T (input S.launches[κ].ℓ T).iters l) := by
    unfold mixWord; rw [← ht _ (W.mixLast κ T) hit, mixTag_log hit _ (by omega : l < 32)]
    unfold mixLeg; rw [ite_eq_right (by omega), ite_eq_left rfl]
  have hbuf : Glo.buf (W.who (W.mixer κ T l)) .new = b := by simp only [Glo.buf, e4]; exact hb.symm
  have hne : b ≠ .counters ∧ b ≠ .y := by rw [hb]; split_ifs <;> exact ⟨nofun, nofun⟩
  rw [hw] at hv ⊢
  have := out_word (h _ e1) hx nofun (cnt := 1) (end_on _) (by simp [Tag.heap]) (hbuf ▸ hne.1) (fun h => absurd (hbuf.symm.trans h) hne.2) (i := 0) (by omega) (o := o) (by
    simp only [Glo.off, e4, Who.spell, htok, ho]; split_ifs <;> omega) hv
  rwa [hbuf, e1] at this
end Ways
end Lachesis.MegaMhc
