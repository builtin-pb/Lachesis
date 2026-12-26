import Kernels.MegaMoe.EpiZ
import Kernels.MegaMoe.OwnCross

/-! # The epilogue's writes in the device's memory, each by its task; and one lane to a copy -/

namespace Lachesis.MegaMoe.Epi
open Lachesis.MegaMoe Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t : Thread k}

/-- **A copy's write**, by its task: of slice `s` and the lane's rank, 64 bytes of each of 40 rows of block `b`. -/
theorem mid_is (TN : Totals W N) {x : W.E} {u : Thread k} {iu : Nat} (hx : W.Of x u iu) (hw : W.H.Writes x) (hl : W.pc u iu ∈ rowCp) :
    ∃ n b s, World.rnd W u iu = n + 1 ∧ Job W u.1 n 1 b s ∧ b ≤ 87 ∧ s ≤ 15 ∧ (wp u = 8 ∨ wp u = 12) ∧ ∀ l, W.H.In x l ↔ ∃ y z, 120 * ((wp u - 8) / 4) + cpRow (W.pc u iu) ≤ y ∧ y < 120 * ((wp u - 8) / 4) + cpRow (W.pc u iu) + 40 ∧ z < 64 ∧ k.allocLoc 1 (bufA k + midB b s (rk u) y z) = some l := by
  obtain ⟨i0, j0, y0, h1, h2⟩ := hx
  have hil := own_lt h1
  have hp := past_of h1
  have hr := List.getElem?_eq_getElem hil
  have hpath : ∀ p ∈ rowCp, within path1 p = true ∧ 24 ≤ p ∧ (∀ j < 32, (roleAt p).testBit j = true → j / 2 = 8 ∨ j / 2 = 12) := by
    have h : (rowCp.all fun p => within path1 p && Nat.ble 24 p && (List.range 32).all fun j => !(roleAt p).testBit j || Nat.beq (j / 2) 8 || Nat.beq (j / 2) 12) = true := by decide +kernel
    intro p hp
    have := List.all_eq_true.1 h p hp
    simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at this
    refine ⟨this.1.1, this.1.2, fun j hj hb => ?_⟩
    have := List.all_eq_true.1 this.2 j (List.mem_range.2 hj)
    rw [hb] at this; simpa using this
  obtain ⟨q1, q2, q3⟩ := hpath _ hl
  obtain ⟨n, a1, a2, a3, a4, -, a5⟩ := epi_job TN hil hp (.inl q1)
  rw [ite_eq_left q1] at a2
  have hwp : wp u = 8 ∨ wp u = 12 := by
    have := q3 (2 * wp u + rk u) (by have := W.wp_lt u; have := rk_lt u; omega) (role hil hp q2)
    have := rk_lt u; omega
  refine ⟨n, _, _, a1, a2, a3, a4, hwp, ?_⟩
  obtain ⟨r, -, hu⟩ := (dev_lines _ (List.mem_append_left _ (List.mem_append_right _ hl))).2.2.2 hl
  -- it is the unit's write
  have hxi : W.H.issueOf x = some i0 ∧ ∃ b, W.H.ev x = .unit i0 b := by
    rcases h2 with h2 | h2
    · exfalso
      have hv : y0 = .fail ∨ y0 ≠ .fail := by by_cases h : y0 = .fail <;> simp [h]
      rcases hv with rfl | hv
      · simp [Exec.Writes, Exec.acc?, h2, h1] at hw
      · obtain ⟨_, _, _, hrc, -⟩ := cp_rec hr hp (valid_of_ev h1 hv hr) hu rfl
        obtain ⟨i', n', rc', c1, c2, c3⟩ := own_pos h1
        cases c1
        obtain rfl := Option.some.inj (hr.symm.trans c2)
        rw [hrc] at c3
        cases j0 with
        | succ j0 => simp at c3
        | zero =>
          cases n' with
          | succ n' => simp at c3
          | zero => simp at c3; subst c3; simp [Exec.Writes, Exec.acc?, h2, h1] at hw
    · refine ⟨h2, ?_⟩
      unfold Exec.issueOf at h2; split at h2
      · rename_i b hb; cases h2; exact ⟨b, hb⟩
      · cases h2
  obtain ⟨-, b, hb⟩ := hxi
  obtain ⟨t', n', u', j', rc', b0, x', c1, c2, c3, -, c5, -, -, c6, -⟩ := unit_pos hb
  rw [h1] at c3; cases c3
  have hv : Valid (env k d u) (W.st u iu) rc' (W.st u (iu + 1)) := by
    rcases (W.nx c1).next with hv | hf
    · exact hv
    · rw [((W.nx c1).fails rfl hf).1] at c2; simp at c2
  obtain ⟨ls, ld, v, rfl, g1⟩ := cp_places TN c1 hp hv hu rfl
  have hb0 : b0.fp = ld := by
    obtain ⟨un, d1, d2⟩ := Option.bind_eq_some_iff.1 c2
    cases u' with
    | succ u' => simp at d1
    | zero =>
      cases d1
      match j', d2 with
      | 0, d2 =>
        exfalso; cases d2
        have : b.op.writes = false := c6
        simp only [Exec.Writes, Exec.acc?, hb] at hw
        rcases b with ⟨fp, op⟩; cases op <;> simp [Op.writes, Op.mapR] at hw this
      | 1, d2 => cases d2; rfl
      | j' + 2, d2 => simp at d2
  intro l
  rw [← g1 l, ← hb0, ← c5]
  simp only [Exec.In, Exec.fp, hb]

/-- A store that has an event with a place has not failed. -/
theorem gst_good {x : W.E} {u : Thread k} {iu w : Nat} {a : Src Nat} {xs : List (Src Nat)} (hx : W.Of x u iu) (b1 : line (W.pc u iu) = (none, .st .weak (.sp .global) w a xs)) {l0 : Loc} (hl : W.H.In x l0) {rc : Rec} (hr : (W.runs u)[iu]? = some rc) : rc.fails = false := by
  obtain ⟨i0, j0, y0, h1, h2⟩ := hx
  have hf : rc.fails = false ∨ y0 = .fail := by
    rcases (W.nx hr).next with hv | hf
    · left
      obtain ⟨told, pick, h⟩ := (W.nx hr).step_of b1 hv
      simp only [Instr.step] at h
      replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
      replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
      replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
      rw [← (Prod.mk.inj (Option.some.inj h)).1]
      simp [StepOut.fails]
    · right
      obtain ⟨i', n', rc', c1, c2, c3⟩ := own_pos h1
      cases c1
      obtain rfl := Option.some.inj (hr.symm.trans c2)
      rw [((W.nx c2).fails rfl hf).1] at c3
      cases j0 with
      | succ j0 => simp at c3
      | zero => cases n' with
        | succ n' => simp at c3
        | zero => simp at c3; exact c3.symm
  rcases hf with hf | rfl
  · exact hf
  · exfalso
    rcases h2 with h2 | h2
    · simp [Exec.In, Exec.fp, h2, h1, Ev.fp] at hl
    · obtain ⟨b, hb⟩ : ∃ b, W.H.ev x = .unit i0 b := by
        unfold Exec.issueOf at h2; split at h2
        · rename_i b hb; cases h2; exact ⟨b, hb⟩
        · cases h2
      obtain ⟨t', n', u', j', rc', b0, x', c1, c2, c3, c4, -⟩ := unit_pos hb
      rw [h1] at c3; cases c3
      rcases (W.nx c1).next with hv | hf
      · obtain ⟨told, pick, h⟩ := (W.nx c1).step_of b1 hv
        simp only [Instr.step] at h
        replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
        replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
        replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
        obtain rfl := (Prod.mk.inj (Option.some.inj h)).1
        simp at c2
      · rw [((W.nx c1).fails rfl hf).1] at c2; simp at c2

/-- **A scale's store**, by its task: 2 bytes for row `y` of block `b`, of the round's 40; the lane is the row's, by 32. -/
theorem sca_is (TN : Totals W N) {x : W.E} {u : Thread k} {iu p h v : Nat} (hx : W.Of x u iu) (hpx : (p, h, v) ∈ scaG) (hpc : W.pc u iu = p) {l0 : Loc} (hl : W.H.In x l0) :
    ∃ n b s y, World.rnd W u iu = n + 1 ∧ Job W u.1 n 1 b s ∧ b ≤ 87 ∧ s ≤ 15 ∧ 8 ≤ wp u ∧ 120 * ((wp u - 8) / 4) + h ≤ y ∧ y < 120 * ((wp u - 8) / 4) + h + 40 ∧ (y - (120 * ((wp u - 8) / 4) + h)) % 32 = ln u ∧ W.H.Writes x ∧ ∀ l, W.H.In x l → ∃ z < 2, k.allocLoc 1 (bufA k + scaB b s (rk u) y z) = some l := by
  obtain ⟨i0, j0, y0, h1, h2⟩ := hx
  have hil := own_lt h1
  have hp := past_of h1
  have hr := List.getElem?_eq_getElem hil
  have q1 : within path1 (W.pc u iu) = true := by
    rw [hpc]; have : ∀ x ∈ scaG, within path1 x.1 = true := by decide
    exact this _ hpx
  obtain ⟨n, a1, a2, a3, a4, -, a5⟩ := epi_job TN hil hp (.inl q1)
  rw [ite_eq_left q1] at a2
  obtain ⟨a, z, b1, x0, b2, -, b3, b4⟩ := scale_at TN hil hp hpx hpc
  have hf := gst_good ⟨i0, j0, y0, h1, h2⟩ b1 hl hr
  obtain ⟨g1, -⟩ := gst_use hr (good_valid hr hf) b1 b4
  have ho : W.Of x u iu := ⟨i0, j0, y0, h1, h2⟩
  refine ⟨n, _, _, 120 * ((wp u - 8) / 4) + h + x0, a1, a2, a3, a4, a5.1, by omega, by omega, by rw [Nat.add_sub_cancel_left]; exact b3, (g1 x l0 ho hl).2.1, fun l hl => ?_⟩
  obtain ⟨-, -, -, -, z', c1, c2⟩ := g1 x l ho hl
  exact ⟨z', c1, by rw [show bufA k + scaB (W.ρ u iu 23468) (W.ρ u iu 23532) (rk u) (120 * ((wp u - 8) / 4) + h + x0) z' = bufA k + scaB (W.ρ u iu 23468) (W.ρ u iu 23532) (rk u) (120 * ((wp u - 8) / 4) + h + x0) 0 + z' by unfold scaB; omega]; exact c2⟩

/-- **A store of results**, by its task: 16 bytes for a row of block `b`, in the row of the results that the lane has loaded as the origin of its place. -/
theorem out_is (TN : Totals W N) {x : W.E} {u : Thread k} {iu p br H v c : Nat} (hx : W.Of x u iu) (hpx : (p, br, H, v, c) ∈ outG) (hpc : W.pc u iu = p) {l0 : Loc} (hl : W.H.In x l0) :
    ∃ n b s, World.rnd W u iu = n + 1 ∧ Job W u.1 n 2 b s ∧ b ≤ 87 ∧ s ≤ 7 ∧ 8 ≤ wp u ∧ W.H.Writes x ∧ (∀ l, W.H.In x l → ∃ z < 16, k.allocLoc 1 (bufA k + outB (min (W.ρ u iu v) 17279) s (rk u) (16 * (ln u % 16) + z)) = some l) ∧
      ∃ j < iu, W.pc u j = H - 1 ∧ W.ρ u iu v = W.ρ u (j + 1) (ans (H - 1) 0) ∧ tk W u j = tk W u iu ∧ 2 * (wp u % 4) + ln u / 16 + 120 * ((wp u - 8) / 4) + c < W.ρ u iu 23676 % 2 ^ 32 := by
  have hx' := hx
  obtain ⟨i0, j0, y0, h1, h2⟩ := hx
  have hil := own_lt h1
  have hp := past_of h1
  have hr := List.getElem?_eq_getElem hil
  have q1 : within path1 (W.pc u iu) = false ∧ within path2 (W.pc u iu) = true := by
    rw [hpc]; have : ∀ x ∈ outG, within path1 x.1 = false ∧ within path2 x.1 = true := by decide
    exact this _ hpx
  obtain ⟨n, a1, a2, a3, -, a4, a5⟩ := epi_job TN hil hp (.inr q1.2)
  rw [q1.1] at a2
  obtain ⟨a, xs, b1, b2, b3, b4⟩ := out_at TN hil hp hpx hpc
  have hf := gst_good hx' b1 hl hr
  obtain ⟨g1, -⟩ := gst_use hr (good_valid hr hf) b1 b3
  refine ⟨n, _, _, a1, a2, a3, a4 q1.1, a5.1, (g1 x l0 hx' hl).2.1, fun l hl => ?_, b4⟩
  obtain ⟨-, -, -, -, z', c1, c2⟩ := g1 x l hx' hl
  rw [b2] at c1
  exact ⟨z', c1, by rw [show ∀ q, bufA k + outB q (W.ρ u iu 23532) (rk u) (16 * (ln u % 16) + z') = bufA k + outB q (W.ρ u iu 23532) (rk u) (16 * (ln u % 16)) + z' from fun q => by unfold outB; omega]; exact c2⟩

/-! ## One lane copies -/

/-- A lane that copies is the one that its warp elects. -/
theorem copy_led {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hm : W.pc t i ∈ rowCp) : led k d t = ln t := by
  have h : ∀ p ∈ rowCp, soleOk 3616 p = true ∨ soleOk 4250 p = true ∨ soleOk 4889 p = true := by decide +kernel
  rcases h _ hm with h | h | h <;> exact sole_led hi rfl (W.clean hp) h
/-- **In one round a half has one copy at a line**: one thread, one record. -/
theorem cp_one {t u : Thread k} {i j : Nat} (hi : i < (W.runs t).length) (hj : j < (W.runs u).length) (hp : W.Past t i) (hq : W.Past u j) (hm : W.pc t i ∈ rowCp) (hpc : W.pc u j = W.pc t i) (hc : t.1.val = u.1.val) (hh : (wp t - 8) / 4 = (wp u - 8) / 4) (hr : World.rnd W t i = World.rnd W u j) : t = u ∧ i = j := by
  have hroles : ∀ p ∈ rowCp, ∀ j < 32, (roleAt p).testBit j = true → j / 2 = 8 ∨ j / 2 = 12 := by
    have h : (rowCp.all fun p => (List.range 32).all fun j => !(roleAt p).testBit j || Nat.beq (j / 2) 8 || Nat.beq (j / 2) 12) = true := by decide +kernel
    intro p hp j hj hb
    have := List.all_eq_true.1 (List.all_eq_true.1 h p hp) j (List.mem_range.2 hj)
    rw [hb] at this; simpa using this
  have h24 : ∀ p ∈ rowCp, 24 ≤ p := by decide
  have wh : ∀ {v : Thread k} {m : Nat}, m < (W.runs v).length → W.Past v m → W.pc v m ∈ rowCp → wp v = 8 ∨ wp v = 12 := fun {v m} h1 h2 h3 => by
    have := hroles _ h3 (2 * wp v + rk v) (by have := W.wp_lt v; have := rk_lt v; omega) (role h1 h2 (h24 _ h3))
    have := rk_lt v; omega
  have hmu : W.pc u j ∈ rowCp := hpc ▸ hm
  have w1 := wh hi hp hm
  have w2 := wh hj hq hmu
  have hmate : Mate t u := ⟨Fin.ext hc, by omega⟩
  have htu := W.same_lane hmate (copy_led hi hp hm) (copy_led hj hq hmu)
  subst htu
  refine ⟨rfl, ?_⟩
  have hdev : W.pc t i ∈ devL := List.mem_append_left _ (List.mem_append_right _ hm)
  have h1 := (rnd_line hi hp hdev).1
  have h2 := (rnd_line hj hq (hpc ▸ hdev)).1
  have h3 : ∀ p ∈ rowCp, (tab segT p).isSome ∧ within [(3590, 3612), (4223, 4246), (4862, 4885)] p = false ∧ within tailL p = false := by decide
  obtain ⟨g1, g2, g3⟩ := h3 _ hm
  exact once hi hj rfl hpc g1 g2 g3 (by change tk W t i = tk W t j; omega)
end Lachesis.MegaMoe.Epi
#print axioms Lachesis.MegaMoe.Epi.cp_one
#print axioms Lachesis.MegaMoe.Epi.out_is
#print axioms Lachesis.MegaMoe.Epi.mid_is
