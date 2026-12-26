import Kernels.MegaMoe.Mates

/-! # The scheduler's numbers are small enough to go on -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem fold_add : ∀ (l : List Nat) (a : Nat), l.foldl (fun a y => AluOp.apply (.add 32) [a, y]) a ≤ a + l.sum
  | [], a => by simp
  | x :: l, a => by
    simp only [List.foldl_cons, List.sum_cons, op_add]
    refine (fold_add l _).trans ?_
    have := Nat.mod_le (a + x) (2 ^ 32); omega

/-- Blocks of 240 rows, of an expert's number. -/
def blk (n : Nat) : Nat := (n % 2 ^ 32 + 239) % 2 ^ 32 / 240
def blkT : Term := .binary (.shr 32 false) (.binary (.mulHi 32 false) (.binary (.add 32) (.var 119200) (.lit 239)) (.lit 2290649225)) (.lit 7)
theorem blk_eval (ρ : Valuation) : blkT.eval ρ = blk (ρ 119200) := by
  have hm : ∀ w x y : Nat, AluOp.apply (.mulHi w false) [x, y] = ((x % 2 ^ w) * (y % 2 ^ w) / 2 ^ w) % 2 ^ w := fun w x y => by
    have h1 : AluOp.apply (.mulHi w false) [x, y] = ofInt w (product w false x y / 2 ^ w) := rfl
    have h2 : product w false x y = (((x % 2 ^ w) * (y % 2 ^ w) : Nat) : Int) := by simp [product]
    rw [h1, h2]; simp only [ofInt]; norm_cast
  unfold blkT blk
  simp only [Term.eval, op_add, hm, op_shr _ _ _ (show 7 ≤ 32 by decide) (show 7 < 2 ^ 32 by decide)]
  rw [show (ρ 119200 + 239) % 2 ^ 32 % 2 ^ 32 = (ρ 119200 % 2 ^ 32 + 239) % 2 ^ 32 by omega]
  have ha := Nat.mod_lt (ρ 119200 % 2 ^ 32 + 239) (show 0 < 2 ^ 32 by decide)
  generalize (ρ 119200 % 2 ^ 32 + 239) % 2 ^ 32 = a at ha
  rw [show 2290649225 % 2 ^ 32 = 2290649225 by rfl]
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 240 ∧ a = 240 * q + r := ⟨a / 240, a % 240, Nat.mod_lt _ (by decide), (Nat.div_add_mod a 240).symm⟩
  have h1 : (240 * q + r) * 2290649225 = 549755814000 * q + 2290649225 * r := by ring
  rw [h1]
  have hq : q ≤ 17895697 := by omega
  have h2 : (549755814000 * q + 2290649225 * r) / 2 ^ 32 < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h2, Nat.div_div_eq_div_mul, show (240 * q + r) / 240 = q by omega]
  refine Nat.div_eq_of_lt_le (by omega) (by omega)
theorem blk_le (n : Nat) : blk n ≤ 17895697 := by
  unfold blk; have := Nat.mod_lt (n % 2 ^ 32 + 239) (show 0 < 2 ^ 32 by decide); omega

theorem lanes_edge : ((edge 1195 1201).any fun (v, u) => Nat.beq v 119200 && match u with | some u => sameT (strip u) (.lit 0) | none => false) = true ∧ predT 1201 = [1195, 1200] ∧ headOf 1200 ≤ 1195 := by decide +kernel

namespace World

/-- Lanes over 15 have no expert's rows. -/
theorem high_zero {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hpc : W.pc t i = 1213) (hl : 15 < ln t) : W.ρ t i 119200 = 0 := by
  have T := W.way t
  obtain ⟨g1, g2, -, -⟩ := T.at_ (q := 1201) hi.le hpc (by decide) (by decide +kernel) (by decide)
  have g2 : W.pc t (i - 12) = 1201 := g2
  have h0 : 0 < i - 12 := Nat.pos_of_ne_zero fun h => by rw [h] at g2; have := T.pc0; rw [show W.pc t 0 = 0 from this] at g2; cases g2
  obtain ⟨j, hj⟩ : ∃ j, i - 12 = j + 1 := ⟨i - 12 - 1, by omega⟩
  rw [hj] at g2
  have hp := (T.came (i := j) (by omega) (by rw [show (W.st t (j + 1)).pc = 1201 from g2]; decide)).2
  rw [show (W.st t (j + 1)).pc = 1201 from g2] at hp
  have hp : (W.st t j).pc ∈ predT 1201 := by
    obtain ⟨B, hB⟩ : ∃ B, cutOf 1201 = some B := Option.isSome_iff_exists.1 (by decide +kernel)
    rw [hB] at hp; exact hp
  rw [lanes_edge.2.1] at hp
  have keep : W.ρ t i 119200 = W.ρ t (j + 1) 119200 := by
    have := T.still' (q := 1201) hi.le hpc (by decide) (by decide +kernel) (by decide) (t := .var 119200) (by decide)
    rw [show i - (1213 - 1201) = j + 1 by omega] at this
    exact this
  rw [keep]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp
  · obtain ⟨⟨v, u⟩, h1, h2⟩ := List.any_eq_true.1 lanes_edge.1
    rw [Bool.and_eq_true, Nat.beq_eq] at h2
    obtain ⟨rfl, h2⟩ := h2
    cases u with
    | none => cases h2
    | some u =>
      rw [T.enters' (i := j) (by omega) hp g2 rfl h1, ← strip_eval, sameT_eq h2]; rfl
  · exfalso
    have h3 := T.passed1 (i := j) (p := 1200) (q := 1195) (r := 884) (u := 1201) (c := .binary (.setp .gt 32 false) (.unary .mov (.var 2)) (.lit 15)) (by omega) hp (by decide) lanes_edge.2.2 (by decide) (by rfl) (by rfl) (by rfl)
    simp only [Term.eval, op_mov, op_gt, ln_num (show j ≤ (W.runs t).length by omega)] at h3
    have := ln_lt t
    rw [ite_eq_left (by omega)] at h3; cases h3

/-- **The number of all experts' blocks**, whatever the lanes read of the rows. -/
theorem blocks_le {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hc : W.Clean t (i + 1)) (hpc : W.pc t i = 1213) : W.ρ t (i + 1) (ans 1213 0) ≤ 286331152 := by
  have hr := List.getElem?_eq_getElem hi
  have N := W.nx hr
  have hl : line (W.st t i).pc = _ := (congrArg line hpc).trans (show line 1213 = (none, .redux (.add 32) 0 903 (.reg 893) (.reg 902)) by rfl)
  have hf := hc (Nat.lt_succ_self i) hr (by rw [show line (W.pc t i) = _ from hl]; rfl)
  have hv : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
    rcases N.next with h | h
    · exact h
    · rw [h.fail] at hf; cases hf
  obtain ⟨told, pick, hs⟩ := N.step_of hl hv
  simp only [Instr.step] at hs
  replace hs := bind_iff.1 hs
  obtain ⟨v, hva, hs⟩ := hs
  obtain ⟨u, h1, h2, h3⟩ := meet_gives (by fullmask) hs hf
  cases h1
  have hw := meet_wait (by fullmask) hs hf
  have h4 := (W.way t).gave hi (k := 0) (r := 903) (by rw [hl]; rfl) (by decide)
  rw [show (W.st t i).pc = 1213 from hpc, h2] at h4
  simp only [TState.set, ite_true, Option.getD_some] at h4
  rw [h4]
  have args : ∀ q f, told.ins q = some f → f.arg ≤ if q.val < 16 then 17895697 else 0 := fun q f hq => by
    obtain ⟨u, i', r', g1, g2, g3, g4, g5, g6, g7, y', g8⟩ := offer_of hr (hp i (Nat.lt_succ_self i)) ⟨_, hw⟩ h3 hq
    have hsite : f.site = 1213 := (meet_site hs hf hq).trans hpc
    have hpu : W.pc u i' = 1213 := g7.trans hsite
    have N' := W.nx g4
    have hl' : line (W.st u i').pc = _ := (congrArg line hpu).trans (show line 1213 = (none, .redux (.add 32) 0 903 (.reg 893) (.reg 902)) by rfl)
    obtain ⟨-, -, -, -, hv'⟩ := meets_at g4 g8
    obtain ⟨told', pick', hs'⟩ := N'.step_of hl' hv'
    simp only [Instr.step] at hs'
    replace hs' := bind_iff.1 hs'
    obtain ⟨v', hva', hs'⟩ := hs'
    obtain ⟨g9, -⟩ := meet_arg hs' (by simp) g8
    have hiu : i' < (W.runs u).length := (List.getElem?_eq_some_iff.1 g4).1
    have g10 := rd_ok N'.win N'.lt32 N'.on.2 (a := .reg 893) (t := blkT) (by rw [show (W.st u i').pc = 1213 from hpu]; rfl)
    rw [hva', blk_eval] at g10
    have g11 : f.arg = blk (W.ρ u i' 119200) % 2 ^ 32 := by rw [g9, Option.some.inj g10]
    have := blk_le (W.ρ u i' 119200)
    rw [g11, Nat.mod_eq_of_lt (by omega)]
    split
    · exact this
    · rw [high_zero hiu hpu (by omega)]; decide
  unfold reduxOf
  refine (fold_add _ _).trans ?_
  rw [Nat.zero_add]
  have key : ∀ l : List (Fin 32), (l.filterMap fun k => (told.ins k).map (·.arg)).sum ≤ (l.map fun q => if q.val < 16 then 17895697 else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
      cases hq : told.ins q with
      | none => simp only [Option.map_none]; omega
      | some f => have := args q f hq; simp only [Option.map_some, List.sum_cons]; omega
  refine (key _).trans (by decide)
end World

theorem d1213 : domOk 1213 [(1214, 1367), (2580, 2700)] = true := by decide +kernel
theorem d2630 : domOk 2630 [(2631, 2678)] = true := by decide +kernel
/-- The number of blocks times four. -/
def b4 : Term := .binary (.shl 32) (.var 9804) (.lit 2)
theorem claim_edges : ((edge 2601 2620).any fun (v, u) => Nat.beq v 137888 && u.any fun u => sameT u (.binary (.setp .ge 32 false) (.var 20836) b4)) = true ∧
    ((edge 2601 2620).any fun (v, u) => Nat.beq v 137890 && u.any fun u => sameT u (.ternary .selp (.binary (.shr 32 false) (.var 20836) (.lit 2)) (.var 137121) (.binary (.setp .lt 32 false) (.var 20836) b4))) = true ∧
    ((edge 2619 2620).any fun (v, u) => Nat.beq v 137888 && u.any fun u => sameT u (.binary (.setp .ge 32 false) (.var 21004) b4)) = true ∧
    ((edge 2619 2620).any fun (v, u) => Nat.beq v 137890 && u.any fun u => match u with | .ternary .selp _ y z => sameT y (.binary (.shr 32 false) (.var 21004) (.lit 2)) && sameT z (.binary (.setp .ge 32 false) (.var 21004) b4) | _ => false) = true ∧ predT 2620 = [2601, 2619] := by decide +kernel
theorem bump_other {p v : Nat} {s : State} {ρ : Valuation} (h : ¬(ans p 0 ≤ v ∧ v < ans p 8)) : bump p s ρ v = ρ v := by simp only [bump, h, ite_false]

/-- What an edge's table says of a head's number. -/
theorem Way.edge_any {e : Env Nat Loc} {rs : List Rec} {z : State} {st : Nat → State} {ρ : Nat → Valuation} (T : Way e rs z st ρ) {i p q v : Nat} {P : Term → Bool} (hi : i < rs.length) (hp : (st i).pc = p) (hq : (st (i + 1)).pc = q) (h : ((edge p q).any fun (w, u) => Nat.beq w v && u.any P) = true) : ∃ u, P u = true ∧ ρ (i + 1) v = u.eval (bump p (st (i + 1)) (ρ i)) := by
  obtain ⟨⟨w, u⟩, h1, h2⟩ := List.any_eq_true.1 h
  rw [Bool.and_eq_true, Nat.beq_eq] at h2
  obtain ⟨rfl, h2⟩ := h2
  cases u with
  | none => cases h2
  | some u => exact ⟨u, h2, T.enters' hi hp hq rfl h1⟩

namespace World

/-- **The block that the scheduler has claimed is one of so few that its numbers do not overflow.** -/
theorem claim_ok {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hc : W.Clean t i) (hpc : W.pc t i = 2677) : W.ρ t i 137890 < 286331152 := by
  have T := W.way t
  obtain ⟨j, hj, hj1, hj2⟩ := T.since_dom d2630 hi.le (by rw [show (W.st t i).pc = 2677 from hpc]; decide) (T.pc_lt hi)
  -- the block's number
  obtain ⟨jb, hb, hb1, hb2⟩ := T.since_dom d1213 (i := j) (by omega) (by rw [hj1]; decide) (by rw [hj1]; decide)
  have hB := blocks_le (t := t) (i := jb) (by omega) (hp.mono (by omega)) (fun h => hc (by omega)) hb1
  have hB' : W.ρ t j (ans 1213 0) ≤ 286331152 := by
    rw [T.hold_ans (K := 1213) (k := 0) (i := jb + 1) (j := j) (by decide) (by decide) (by omega) (by omega) fun m h1 h2 => by
      have := hb2 m (by omega) (by omega)
      intro h; rw [h] at this; cases this]
    exact hB
  -- the block's head
  obtain ⟨g1, g2, g3, g4⟩ := T.at_ (q := 2620) (i := j) (by omega) hj1 (by decide) (by decide +kernel) (by decide)
  have h0 : 0 < j - 10 := Nat.pos_of_ne_zero fun h => by
    rw [show j - (2630 - 2620) = j - 10 by omega, h] at g2; rw [T.pc0] at g2; cases g2
  obtain ⟨j0, hj0⟩ : ∃ j0, j - (2630 - 2620) = j0 + 1 := ⟨j - 11, by omega⟩
  rw [hj0] at g2
  have hpr : (W.st t j0).pc ∈ predT 2620 := by
    have := (T.came (i := j0) (by omega) (by rw [g2]; decide)).2
    rw [g2] at this
    obtain ⟨B, hB⟩ : ∃ B, cutOf 2620 = some B := Option.isSome_iff_exists.1 (by decide +kernel)
    rw [hB] at this; exact this
  have k0 := T.passed1 (i := j) (p := 2630) (q := 2629) (r := 1994) (u := 2678) (c := .var 137888) (by omega) hj1 (by decide) (by decide +kernel) (by decide) (by rfl) (by rfl) (by rfl)
  have kv : ∀ v, 100000 ≤ v → W.ρ t j v = W.ρ t (j0 + 1) v := fun v hv => by
    have := T.still' (i := j) (q := 2620) (by omega) hj1 (by decide) (by decide +kernel) (by decide) (t := .var v) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega)
    rw [hj0] at this; exact this
  obtain ⟨c1, c2, c3, c4, c5⟩ := claim_edges
  have kb : W.ρ t j0 9804 ≤ 286331152 := by
    have hlt : jb < j0 := by
      by_contra h
      by_cases h1 : jb = j0
      · rw [← h1, hb1, c5] at hpr; simp at hpr
      · obtain ⟨-, g5, -, -⟩ := T.at_ (q := 2630 - (j - jb)) (i := j) (by omega) hj1 (by decide) (by rw [show headOf 2630 = 2620 by decide +kernel]; omega) (by omega)
        rw [show j - (2630 - (2630 - (j - jb))) = jb by omega, hb1] at g5; omega
    have := T.hold_ans (K := 1213) (k := 0) (i := jb + 1) (j := j0) (by decide) (by decide) (by omega) (by omega) fun m h1 h2 => by
      have := hb2 m (by omega) (by omega)
      intro h; rw [h] at this; cases this
    change W.ρ t j0 (ans 1213 0) ≤ _
    rw [this]; exact hB
  have hold : W.ρ t i 137890 = W.ρ t j 137890 := T.hold (H := 2620) (fun q hq h => by
      have := own_head h hq
      have : headOfVar 137890 = some 2620 := by decide +kernel
      simp_all) (by decide) (by omega) hi.le fun m h1 h2 h3 => by
    have := hj2 m (by omega) (by omega); rw [h3] at this; cases this
  rw [hold, kv _ (by decide)]
  have k0' : W.ρ t (j0 + 1) 137888 = 0 := by rw [← kv _ (by decide)]; exact k0
  rw [c5] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with hpr | hpr
  · obtain ⟨u1, h1, h2⟩ := T.edge_any (i := j0) (by omega) hpr g2 c1
    obtain ⟨u2, h3, h4⟩ := T.edge_any (i := j0) (by omega) hpr g2 c2
    have h1 := sameT_eq h1; have h3 := sameT_eq h3
    subst h1 h3
    have b1 : ∀ v ∈ [20836, 9804, 137121], bump 2601 (W.st t (j0 + 1)) (W.ρ t j0) v = W.ρ t j0 v := fun v hv => bump_other (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; unfold ans; omega)
    rw [h2] at k0'
    simp only [b4, Term.eval, op_ge, op_shl _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide), b1 _ (show 20836 ∈ _ by decide), b1 _ (show 9804 ∈ _ by decide)] at k0'
    rw [h4]
    simp only [b4, Term.eval, op_sel, op_lt, op_shr _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide), op_shl _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide), b1 _ (show 20836 ∈ _ by decide), b1 _ (show 9804 ∈ _ by decide)]
    split at k0'
    · cases k0'
    · rw [ite_eq_right (by rw [ite_eq_left (by omega)]; decide)]; omega
  · obtain ⟨u1, h1, h2⟩ := T.edge_any (i := j0) (by omega) hpr g2 c3
    obtain ⟨u2, h3, h4⟩ := T.edge_any (i := j0) (by omega) hpr g2 c4
    have h1 := sameT_eq h1
    subst h1
    have b1 : ∀ v ∈ [21004, 9804], bump 2619 (W.st t (j0 + 1)) (W.ρ t j0) v = W.ρ t j0 v := fun v hv => bump_other (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; unfold ans; omega)
    rw [h2] at k0'
    simp only [b4, Term.eval, op_ge, op_shl _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide), b1 _ (show 21004 ∈ _ by decide), b1 _ (show 9804 ∈ _ by decide)] at k0'
    split at h3
    · rename_i x y z
      rw [Bool.and_eq_true] at h3
      have h5 := sameT_eq h3.1; have h6 := sameT_eq h3.2
      subst h5 h6
      rw [h4]
      simp only [b4, Term.eval, op_sel, op_ge, op_shr _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide), op_shl _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide), b1 _ (show 21004 ∈ _ by decide), b1 _ (show 9804 ∈ _ by decide)]
      split at k0'
      · cases k0'
      · rw [ite_eq_left (by rw [ite_eq_right (by omega)])]; omega
    · cases h3
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.claim_ok
