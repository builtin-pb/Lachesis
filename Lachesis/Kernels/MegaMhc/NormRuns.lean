import Kernels.MegaMhc.MixRuns
import Kernels.MegaMhc.NormNums
import Kernels.MegaMhc.CopySource

/-! # Norm's numbers for a ticket

`Ways.norm_run`: the numbers of the warp that draws the ticket of partition `p` of rows `2 P` and `2 P + 1` are a `NormRun`, of the sums and the activation that the splits store, and it stores the two rows. -/

namespace Lachesis.MegaMhc
open Front Flow Exec

/-- The lane class of a ticket. -/
def pairOn (s : Bool) (l : Nat) : Nat := if s then (if l = 0 then 0 else if l = 1 then 2 else 4) else if l = 0 then 1 else 3
theorem tick_log : ∀ p < 3, ∀ s : Bool, ∀ l < 32, (Tag.tick p (pairOn s l)).log = normLeg p s l := by
  intro p hp s l hl
  rcases l with _ | _ | l
  · interval_cases p <;> cases s <;> rfl
  · interval_cases p <;> cases s <;> rfl
  · interval_cases p <;> cases s <;> rfl

/-- The places of a partition's `k`-th pack, in the row or the weights. -/
def yGlo (p r k : Nat) : Glo := .y (partAt p) (k - 2) (512 * min k 2) (r == 1)
def wGlo (p k : Nat) : Glo := .weight (partAt p) (k - 2) (512 * min k 2)

set_option maxRecDepth 100000 in
theorem tick_loads : ∀ p < 3, ∀ s : Bool, ∀ c < 5, (c % 2 == 0) = s → ((List.range (partLen p)).all fun k => (List.range 2).all fun r => (Nat.beq r 1 && !s) ||
    (Tag.tick p c).log.on false (loadAt r k).1 (loadAt r k).2 (yGlo p r k) 4 && (Tag.tick p c).log.on true (4141 + 2 * r) k (.out (partAt p) k (r == 1)) 4) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem tick_weights : ∀ p < 3, ∀ c < 5, ((List.range (partLen p)).all fun k => (Tag.tick p c).log.on false (loadAt 2 k).1 (loadAt 2 k).2 (wGlo p k) 4) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem tick_squares : ∀ p < 3, ∀ c < 3, ((List.range 20).all fun i => (Tag.tick p c).log.on false (3993 + 2 * i) 0 (.preSquares i) 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem coef_on : ∀ q < 4, ∀ e z : Bool, ∀ o < 2, (Tag.coef e z q).log.on true (1603 + 3 * o) 0 (.preSquare o) 1 = true := by decide +kernel
theorem pack_part : ∀ p < 3, partAt p = 256 * packs p ∧ packs (p + 1) - packs p = partLen p ∧ packs p + partLen p ≤ 20 := by decide

theorem three (m : Nat) : min m 2 ∈ [0, 1, 2] := by
  have : min m 2 = 0 ∨ min m 2 = 1 ∨ min m 2 = 2 := by omega
  simpa only [List.mem_cons, List.not_mem_nil, or_false] using this

namespace Ways
variable {S : Launches} {X : Run S} {W : Ways X} {κ : Fin S.launches.length}

/-- **A ticket of Norm is a run**, for the rows of its pair, and stores them. -/
theorem norm_run (h : ∀ u : Threads S, u.1 = κ → X.Left u) {P p : Nat} (hP : 2 * P < Job.rows ⟨S, κ⟩) (h3 : p < 3) {s : Bool} (hs : s = decide (2 * P + 1 < Job.rows ⟨S, κ⟩))
    (hsq : ∀ r < 2, 2 * P + r < Job.rows ⟨S, κ⟩ → ∀ i < 20, W.x1SquareAt κ (20 * ((2 * P + r) / 64) + i) ((2 * P + r) % 64) < 2 ^ 32)
    (hx1 : ∀ R < Job.rows ⟨S, κ⟩, ∀ h' < 5120, ∀ q < 2, ∀ a : X.E, (∃ i c s, X.H.ev a = .unit i c ∧ c.op = .copy s) → X.H.Writes a → X.H.In a (hp ⟨S, κ⟩ .y (2 * (R * 5120 + h') + q)) →
      X.H.Puts a (hp ⟨S, κ⟩ .y (2 * (R * 5120 + h') + q)) (W.resid κ R 4 h' / 256 ^ q % 256) ∧ ∃ n, X.H.wv a = .num n) :
    ∃ ρ, (∀ R, NormRun (input S.launches[κ].ℓ R) p s (fun r i => W.x1SquareAt κ (20 * ((2 * P + r) / 64) + i) ((2 * P + r) % 64)) (fun r h => W.resid κ (2 * P + r) 4 h) ρ) ∧
      ∀ r < 2, 2 * P + r < Job.rows ⟨S, κ⟩ → ∀ m < packs (p + 1) - packs p, ∀ i < 256, Output X.H κ .y 2 ((2 * P + r) * 5120 + (256 * (packs p + m) + i)) (normWord p s ρ r m i) := by
  obtain ⟨T, hT⟩ : ∃ T, T = 3 * P + p := ⟨_, rfl⟩
  have hT3 : T % 3 = p ∧ T / 3 = P := by omega
  obtain ⟨w, j, k, hw2, hw, H⟩ := W.task_warp h (T := T) (by omega)
  have hat := fun {l} (hl : l < 32) => W.at_is κ (c := T / 4 % 148) (w := w) (l := l) (Nat.mod_lt _ (by omega)) hw hl
  obtain ⟨b1, b2, b3⟩ := pack_part p h3
  -- the lanes' legs
  have leg : ∀ l < 32, ∃ a : Spot, pairOf (W.who (W.at_ κ (T / 4 % 148) w l)) a = P ∧ W.tag (W.at_ κ (T / 4 % 148) w l) j = some (.tick p (pairOn s l), a) := fun l hl => by
    obtain ⟨g1, g2, g3, g4⟩ := hat hl
    obtain ⟨h1, h2⟩ := H _ g1 g2 g3
    refine ⟨{ (W.who (W.at_ κ (T / 4 % 148) w l)).done with tk := k }, (by change (W.who (W.at_ κ (T / 4 % 148) w l)).task k / 3 = P; rw [h1, hT3.2]), h2.trans ?_⟩
    have : (W.who (W.at_ κ (T / 4 % 148) w l)).pair k = pairOn s l := by
      unfold Who.pair pairOn; rw [h1, hT3.2, W.rows_eq, g1, g4, hs]; simp only [decide_eq_true_eq]
    rw [this, hT3.1]
  have hc5 : ∀ l, pairOn s l < 5 := fun l => by unfold pairOn; split_ifs <;> omega
  have hcs : ∀ l, (pairOn s l % 2 == 0) = s := fun l => by unfold pairOn; cases s <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> split_ifs <;> rfl
  have hsr : ∀ {r}, r < 2 → (r = 1 → s = true) → 2 * P + r < Job.rows ⟨S, κ⟩ := fun {r} hr h => by
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · exact hP
    · have := h rfl; rw [hs, decide_eq_true_eq] at this; exact this
  have hrs : ∀ {r}, r < 2 → 2 * P + r < Job.rows ⟨S, κ⟩ → (Nat.beq r 1 && !s) = false := fun {r} hr h => by
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · rfl
    · rw [hs, decide_eq_true h]; rfl
  have lds := fun {l r m} (hr : r < 2) (hR : 2 * P + r < Job.rows ⟨S, κ⟩) (hm : m < partLen p) => by
    have := List.all_eq_true.1 (List.all_eq_true.1 (tick_loads p h3 s _ (hc5 l) (hcs l)) m (List.mem_range.2 hm)) r (List.mem_range.2 hr)
    rw [hrs hr hR, Bool.false_or, Bool.and_eq_true] at this
    exact this
  refine ⟨fun l => W.val (W.at_ κ (T / 4 % 148) w l) j, fun R => ⟨h3, ?_, fun l hl => ?_, fun r hr hrs' i hi => ?_, fun r hr hrs' m hm i hi => ?_, fun m hm i hi => ?_⟩, fun r hr hR m hm i hi => ?_⟩
  · refine W.runs h (Nat.mod_lt _ (by omega)) hw hw2 fun l hl => ?_
    obtain ⟨a, -, h1⟩ := leg l hl
    exact ⟨_, h1, nofun, tick_log p h3 s l hl⟩
  · obtain ⟨a, -, h1⟩ := leg l hl
    have g := Setup.given_input (k := ⟨S, κ⟩) R
    exact ⟨(W.val_low _ h1 rfl).trans ((W.isPrm _ 268).trans (by rw [(hat hl).1]; exact g.2.2.2.2.2.1)), (W.val_low _ h1 rfl).trans ((W.isPrm _ 269).trans (by rw [(hat hl).1]; exact g.2.2.2.2.2.2))⟩
  · -- the sums
    have hR := hsr hr hrs'
    have hrl : r < 32 := by omega
    obtain ⟨g1, g2, g3, g4⟩ := hat hrl
    obtain ⟨a, ha, h1⟩ := leg r hrl
    have hc3 : pairOn s r < 3 := by unfold pairOn; rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> [(split_ifs <;> omega); (rw [hrs' rfl]; decide)]
    obtain ⟨d, hd⟩ : ∃ d, d = 20 * ((2 * P + r) / 64) + i := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z, z = (2 * P + r) % 64 := ⟨_, rfl⟩
    have hlt := hsq r hr hR i hi
    rw [← hd, ← hz] at hlt ⊢
    have hd' : d < 20 * ((Job.rows ⟨S, κ⟩ + 63) / 64) := by omega
    obtain ⟨f1, f2, f3, f4⟩ := W.at_is κ (c := d % 148) (w := 3) (l := z % 32) (Nat.mod_lt _ (by omega)) (by omega) (by omega)
    obtain ⟨a', ha', hy, -⟩ := coef_leg (W := W) hd' (l := z % 32) (by omega)
    rw [← tick_log p h3 s r hrl]
    refine (scratch_word (h _ f1) hy nofun (cnt := 1) (coef_on (d / 148 % 4) (by omega) _ _ (z / 32) (by omega)) (by
        rcases (by omega : z / 32 = 0 ∨ z / 32 = 1) with e | e <;> rw [e] <;> simp [Tag.heap]) rfl (i := 0) (by omega) (h _ g1) h1 nofun (cnt' := 1) (List.all_eq_true.1 (tick_squares p h3 _ hc3) i (List.mem_range.2 hi)) (by omega)
      (by simp only [Tag.heap, hc3, ite_true, List.mem_cons, List.mem_append, List.mem_map, List.mem_range]; exact .inl (.inr ⟨i, hi, rfl⟩)) rfl (i' := 0) (by omega) (f1.trans g1.symm) ?_).trans (Nat.mod_eq_of_lt hlt)
    simp only [Glo.off, ha, ha', f4, g4]
    unfold Who.tiles
    rw [W.rows_eq, W.rows_eq, f1, g1]
    omega
  · -- the activation
    have hR := hsr hr hrs'
    have hl : i / 8 < 32 := by omega
    obtain ⟨g1, g2, g3, g4⟩ := hat hl
    obtain ⟨a, ha, h1⟩ := leg (i / 8) hl
    rw [b2] at hm
    have on := (lds (l := i / 8) hr hR hm).1
    have hbuf : Glo.buf (W.who (W.at_ κ (T / 4 % 148) w (i / 8))) (yGlo p r m) = .y := rfl
    have hoff : Glo.off (W.who (W.at_ κ (T / 4 % 148) w (i / 8))) a (yGlo p r m) = 10240 * (2 * P + r) + 512 * (packs p + m) + 16 * (i / 8) := by
      have hrow : (if (r == 1) = true ∧ 2 * P + 1 < (W.who (W.at_ κ (T / 4 % 148) w (i / 8))).rows then 1 else 0) = r := by
        rw [W.rows_eq, g1]
        rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
        · rfl
        · rw [ite_eq_left ⟨rfl, hR⟩]
      simp only [yGlo, Glo.off, ha, g4]
      rw [hrow, b1]; omega
    have key := fun q (hq : q < 4) => loaded (h _ g1) h1 nofun on (by omega) (by
        simp only [yGlo, Tag.heap, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_filter, Nat.blt_eq]
        refine .inr ⟨m - 2, by omega, .inl ⟨min m 2, ⟨by simpa only [List.mem_cons] using three m, by omega⟩, ?_⟩⟩
        rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> simp) (by rw [hbuf]; nofun) (i := i % 8 / 2) (by omega)
      (f := fun q => W.resid κ (2 * P + r) 4 (256 * (packs p + m) + 2 * (i / 2) + q / 2) / 256 ^ (q % 2) % 256) (fun e a' it q hq U hrf => by
        rw [hbuf, hoff, g1, show 10240 * (2 * P + r) + 512 * (packs p + m) + 16 * (i / 8) + 4 * (i % 8 / 2) + q = 2 * ((2 * P + r) * 5120 + (256 * (packs p + m) + 2 * (i / 2) + q / 2)) + q % 2 by omega] at hrf ⊢
        obtain ⟨c1, -, -⟩ := W.y_copied hrf
        obtain ⟨c4, -, c5, -⟩ := X.ha.wf.rf_wf _ _ _ hrf
        exact hx1 _ hR _ (by omega) _ (by omega) a' c1 c4 c5) hq
    unfold normHalf
    rw [← tick_log p h3 s _ hl]
    refine bytes_ext (bits_half _ _) ?_ fun q hq => (half_of hq).trans (((key (2 * (i % 2) + q) (by omega)).2).trans ?_)
    · unfold resid halfAt postOut; exact bits_half _ _
    · rw [show 256 * (packs p + m) + 2 * (i / 2) + (2 * (i % 2) + q) / 2 = 256 * (packs p + m) + i by omega, show (2 * (i % 2) + q) % 2 = q by omega]
  · -- the weights
    have hl : i / 8 < 32 := by omega
    obtain ⟨g1, g2, g3, g4⟩ := hat hl
    obtain ⟨a, ha, h1⟩ := leg (i / 8) hl
    rw [b2] at hm
    have on := List.all_eq_true.1 (tick_weights p h3 _ (hc5 (i / 8))) m (List.mem_range.2 hm)
    have hoff : Glo.off (W.who (W.at_ κ (T / 4 % 148) w (i / 8))) a (wGlo p m) = 4 * (128 * (packs p + m) + 4 * (i / 8)) := by
      simp only [wGlo, Glo.off, g4]; rw [b1]; omega
    have key := input_word (h _ g1) h1 nofun on (by omega) (by
        simp only [wGlo, Tag.heap, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_filter, Nat.blt_eq]
        refine .inr ⟨m - 2, by omega, .inl ⟨min m 2, ⟨by simpa only [List.mem_cons] using three m, by omega⟩, ?_⟩⟩
        simp) (by simp [wGlo, Glo.buf, inputs]) (i := i % 8 / 2) (by omega) hoff
    unfold normHalf
    rw [← tick_log p h3 s _ hl]
    refine (congrArg (bits · _ _) key).trans ?_
    rw [g1]
    change bits (KLaunch.word S.launches[κ].ℓ (Buf.addr S.launches[κ].ℓ .weight + _)) _ _ = Nat.field (KLaunch.word S.launches[κ].ℓ (Buf.addr S.launches[κ].ℓ .weight + _)) _ _
    rw [show 128 * (packs p + m) + 4 * (i / 8) + i % 8 / 2 = (256 * (packs p + m) + i) / 2 by omega, show (256 * (packs p + m) + i) % 2 = i % 2 by omega]
    unfold bits Nat.field
    rw [show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul, ← Nat.pow_mul, show 8 * (2 * (i % 2)) = 16 * (i % 2) by omega]
  · -- the store
    have hl : i / 8 < 32 := by omega
    obtain ⟨g1, g2, g3, g4⟩ := hat hl
    obtain ⟨a, ha, h1⟩ := leg (i / 8) hl
    rw [b2] at hm
    have on := (lds (l := i / 8) hr hR hm).2
    have := out_half (h _ g1) h1 nofun on (by
        simp only [Tag.heap, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range]
        refine .inr ⟨m, hm, ?_⟩
        rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
        · exact .inr (.inl rfl)
        · have hs1 : s = true := by rw [hs, decide_eq_true hR]
          have := hcs (i / 8); rw [hs1, beq_iff_eq] at this
          rw [hs1, this]; exact .inr (.inr (by simp))) nofun (fun _ => rfl) (i := i % 8 / 2) (k := i % 2) (by omega) (by omega) (o := (2 * P + r) * 5120 + (256 * (packs p + m) + i)) (by
        have hrow : (if (r == 1) = true then 1 else 0) = r := by rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> rfl
        simp only [Glo.off, ha, g4]; rw [hrow, b1]; omega)
    rw [g1] at this
    unfold normWord
    rw [← tick_log p h3 s _ hl]
    exact this
end Ways
end Lachesis.MegaMhc
