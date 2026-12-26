import Kernels.MegaMoe.UnitV
import Kernels.MegaMoe.Sched
import Kernels.MegaMoe.G7

/-! # No line fails, given what others told -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- **What a thread is owed at a line**: the numbers that others told it are in their ranges, and the few operands made of them name what they should. -/
structure Told' (W : World k d C) (t : Thread k) (i : Nat) : Prop where
  /-- The ranges `owed`: an expert's block below 88, a slice of numbers below 16, a row below 17,280, ... -/
  owed : Owed W t i
  /-- The tokens loader's task names a map. -/
  named : Named W t i
  /-- The rows that lanes copy lie in the buffer. -/
  rows : Rows W t i
  /-- So do the word of the table of rows, and the counter that the last part waits for. -/
  poll : W.pc t i = 663 ∨ W.pc t i = 5473 → ∀ x ∈ gtaps (line (W.pc t i)).2, ∃ v, (W.st t i).val (env k d t) x.1 = some v ∧ InBuf k v x.2
  /-- In the second layer a task's slice is below 8. -/
  slice : W.pc t i ∈ second → W.ρ t i 23532 ≤ 7
  /-- The allocation gave column 0. -/
  col0 : W.pc t i ≠ 2738
  /-- The matrix unit's task has 1 to 240 rows. -/
  height : Height W t i

namespace World
theorem param_valid {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) {g : Guard Nat} {sm : Strength Rd} {w : Nat} {ds : List Nat} {a : Src Nat} (hl : line (W.pc t i) = (g, .ld sm (.sp .param) w ds a)) :
    Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have key : ∀ {p j o w x}, ParLd p j o w x → W.pc t i = p → Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := fun {p j o w x} P hpc => by
    obtain ⟨⟨a, hl, ha⟩, h24, h0, how, v, hv, hvs, hva⟩ := P
    have hl' : line (W.st t i).pc = _ := (congrArg line hpc).trans hl
    have e1 := val hi hp hpc h24 _ _ ha (fun _ => rfl)
    obtain ⟨-, hvn, -⟩ := par_get hv
    have hb : (env k d t).elems (.sp .param) w 1 (2 ^ 18 * (j + 1) + o) = some [(List.range w).map fun q => .byte v.name none (o + q)] := by
      have := W.set.par t v hv (o := o) (al := w * 1) (by omega) (by rw [Nat.mul_one]; exact how) (by rw [Nat.mul_one]; exact hva)
      simp only [Env.elems, this, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some, List.range_one, List.mapM_cons, List.mapM_nil]
      rw [mapM_all (g := fun q => .byte v.name none (o + q)) fun q hq => ?_]
      · rfl
      · rw [List.mem_range] at hq
        have := W.set.par t v hv (o := o + q) (al := 1) (by omega) (Nat.mod_one _) (Nat.mod_one _)
        rw [show 2 ^ 18 * (j + 1) + o + 0 * w + q = 2 ^ 18 * (j + 1) + (o + q) by omega, this, hvn]
    obtain ⟨q, hq⟩ : ∃ q, (Instr.ld .weak (.sp .param) w [x] a).step (env k d t) (W.st t i) ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all = some q := by
      simp only [Instr.step, loadStep, e1, Option.bind_eq_bind, Option.bind_some, List.length_singleton, hb, Option.pure_def]
      exact ⟨_, rfl⟩
    exact N.takes (N.valid_of hl' hq)
  have h1 := List.all_eq_true.1 (by decide +kernel : ((List.range len).all fun p => match (line p).2 with | .ld _ (.sp .param) .. => [117, 248, 300, 312, 876, 5421, 5427, 5448].any (Nat.beq p) | _ => true) = true) _ (List.mem_range.2 N.lt)
  have h2 : [117, 248, 300, 312, 876, 5421, 5427, 5448].any (Nat.beq (W.pc t i)) = true := by
    have h1 := h1
    rw [show line (W.st t i).pc = _ from hl] at h1; exact h1
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Nat.beq_eq] at h2
  rcases h2 with h | h | h | h | h | h | h | h
  · exact key p117 h
  · exact key p248 h
  · exact key p300 h
  · exact key p312 h
  · exact key p876 h
  · exact key p5421 h
  · exact key p5427 h
  · exact key p5448 h

/-- The scheduler's second poll waits for more than nothing. -/
theorem poll2677 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hc : W.Clean t i) (hpc : W.pc t i = 2677) : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hl : line (W.st t i).pc = _ := (congrArg line hpc).trans (show line 2677 = (none, .spin (.strong .relaxed .sys) (.sp .global) 4 2064 (.disp 947 64 0) [(.setp .lt 32 false, 2065, [.reg 2064, .reg 2060]), (.mov, 1040, [.imm 2048]), (.mov, 1041, [.imm 2]), (.mov, 1042, [.imm 0]), (.mov, 960, [.reg 1999]), (.mov, 961, [.reg 2000]), (.mov, 1039, [.reg 1040])] 2065 true) by rfl)
  have hbk : bankAt (W.st t i).pc = bankAt 2677 := congrArg bankAt hpc
  have e1 := rd_ok N.win N.lt32 N.on.2 (a := .disp 947 64 0) (t := .disp (.binary (.add 64) (.var 1036) (.lit 32)) 64 0) (by rw [hbk]; rfl)
  have e2 := rd_ok N.win N.lt32 N.on.2 (a := .reg 1999) (t := .var 137889) (by rw [hbk]; rfl)
  have e3 := rd_ok N.win N.lt32 N.on.2 (a := .reg 2000) (t := .var 137890) (by rw [hbk]; rfl)
  have e4 := rd_ok N.win N.lt32 N.on.2 (a := .reg 2060) (t := .binary (.add 32) (.binary (.shl 32) (.var 137890) (.lit 3)) (.lit 8)) (by rw [hbk]; rfl)
  have hb := buf hi.le hp (by omega) N.lt
  obtain ⟨hB, h64, h16⟩ := buf_room W
  have hm := claim_ok hi hp hc hpc
  rw [show (0 : Int) = ((0 : Nat) : Int) from rfl] at e1
  simp only [Term.eval, ofInt_add, op_add, op_shl _ _ _ (show 3 ≤ 32 by decide) (show 3 < 2 ^ 32 by decide), hb] at e1 e2 e3 e4
  rw [show ((bufA k + 32) % 2 ^ 64 + 0) % 2 ^ 64 = bufA k + 32 by omega] at e1
  generalize W.ρ t i 137889 = m1 at *
  generalize W.ρ t i 137890 = m2 at *
  generalize hn0 : (m2 * 2 ^ 3 % 2 ^ 32 + 8) % 2 ^ 32 = n0 at e4
  have hpos : 0 < n0 % 2 ^ 32 := by omega
  let bd : LoopBody Nat := [(.setp .lt 32 false, 2065, [.reg 2064, .reg 2060]), (.mov, 1040, [.imm 2048]), (.mov, 1041, [.imm 2]), (.mov, 1042, [.imm 0]), (.mov, 960, [.reg 1999]), (.mov, 961, [.reg 2000]), (.mov, 1039, [.reg 1040])]
  let cb : LoopBody Nat := [(.setp .lt 32 false, 1, [.reg 0, .imm n0]), (.mov, 2, [.imm 2048]), (.mov, 3, [.imm 2]), (.mov, 4, [.imm 0]), (.mov, 5, [.imm m1]), (.mov, 6, [.imm m2]), (.mov, 7, [.reg 2])]
  have r1 : (W.st t i).regs 1999 = some m1 := e2
  have r2 : (W.st t i).regs 2000 = some m2 := e3
  have r3 : (W.st t i).regs 2060 = some n0 := e4
  obtain ⟨cnd, hcl⟩ : ∃ cnd, Cond.loop (env k d t) (W.st t i) 2064 bd 2065 true = some cnd := by
    refine Option.isSome_iff_exists.1 ?_
    simp [Cond.loop, closeBody, bd, Src.reg?, TState.val, r1, r2, r3, Option.filter]
  have hit : ∀ x, ∃ s1, iter (env k d t) (W.st t i) 2064 bd x = some s1 ∧ s1.regs 2065 = some (if x % 2 ^ 32 < n0 % 2 ^ 32 then 1 else 0) ∧ ∀ y ∈ [(1040, 2048), (1041, 2), (1042, 0), (960, m1), (961, m2), (1039, 2048)], s1.regs y.1 = some y.2 := fun x => by
    have u1 : ∀ xs, (AluOp.setp .lt 32 false).unspec xs = none := fun _ => rfl
    have u2 : ∀ xs, AluOp.mov.unspec xs = none := fun _ => rfl
    refine ⟨_, by simp only [iter, bd, runBody, List.mapM_cons, List.mapM_nil, TState.val, TState.set, r1, r2, r3, u1, u2, op_mov, op_lt, AluOp.arity, guard, List.length_cons, List.length_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl, ?_, ?_⟩
    · simp; exact op_lt 32 x n0
    · simp
  have hby := W.set.glBytes t hB (a := bufA k + 32) (w := 4) (by omega) (by omega) (by decide) (by omega)
  have hev : cnd.eval (.num 0) = some false := by
    obtain ⟨s1, h1, h2, -⟩ := hit 0
    rw [Cond.loop_iter hcl (by simp [bd]) 0, h1, Option.bind_some, h2, ite_eq_left (by rw [Nat.zero_mod]; exact hpos)]; rfl
  obtain ⟨q, hq⟩ : ∃ q, (Instr.spin (.strong .relaxed .sys) (.sp .global) 4 2064 (.disp 947 64 0) bd 2065 true).step (env k d t) (W.st t i) ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ ⟨fun _ => 0, fun _ _ _ => none⟩ = some q := by
    simp only [Instr.step]
    refine bind_ex e1 (bind_ex hby (bind_ex hcl (bind_ex (a := ()) ?_ ⟨_, rfl⟩)))
    rw [guard_iff]; exact ⟨by decide, hev⟩
  exact N.takes (N.valid_of hl hq)

theorem claim74 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hc : W.Clean t i) (hpc : W.pc t i = 2674) : W.ρ t i 137890 < 286331152 := by
  have T := W.way t
  obtain ⟨j, hj, hj1, hj2⟩ := T.since_dom d2630 hi.le (by rw [show (W.st t i).pc = 2674 from hpc]; decide) (T.pc_lt hi)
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

/-- The scheduler's first poll waits for more than nothing. -/
theorem poll2674 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 2674) : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hl : line (W.st t i).pc = _ := (congrArg line hpc).trans (show line 2674 = (none, .spin (.strong .relaxed .sys) (.sp .global) 4 2061 (.disp 930 64 0) [(.setp .lt 32 false, 2062, [.reg 2061, .reg 2060])] 2062 true) by decide +kernel)
  have hbk : bankAt (W.st t i).pc = bankAt 2674 := congrArg bankAt hpc
  have e1 := rd_ok N.win N.lt32 N.on.2 (a := .disp 930 64 0) (t := .disp (.binary (.add 64) (.var 1036) (.lit 28)) 64 0) (by rw [hbk]; rfl)
  have e4 := rd_ok N.win N.lt32 N.on.2 (a := .reg 2060) (t := .binary (.add 32) (.binary (.shl 32) (.var 137890) (.lit 3)) (.lit 8)) (by rw [hbk]; rfl)
  have hb := buf hi.le hp (by omega) N.lt
  obtain ⟨hB, h64, h16⟩ := buf_room W
  have hm := claim74 hi hp (W.clean hp) hpc
  rw [show (0 : Int) = ((0 : Nat) : Int) from rfl] at e1
  simp only [Term.eval, ofInt_add, op_add, op_shl _ _ _ (show 3 ≤ 32 by decide) (show 3 < 2 ^ 32 by decide), hb] at e1 e4
  rw [show ((bufA k + 28) % 2 ^ 64 + 0) % 2 ^ 64 = bufA k + 28 by omega] at e1
  generalize W.ρ t i 137890 = m2 at *
  generalize hn0 : (m2 * 2 ^ 3 % 2 ^ 32 + 8) % 2 ^ 32 = n0 at e4
  have hpos : 0 < n0 % 2 ^ 32 := by omega
  have r3 : (W.st t i).regs 2060 = some n0 := e4
  obtain ⟨cnd, hcl⟩ : ∃ cnd, Cond.loop (env k d t) (W.st t i) 2061 [(.setp .lt 32 false, 2062, [.reg 2061, .reg 2060])] 2062 true = some cnd := by
    refine Option.isSome_iff_exists.1 ?_
    simp [Cond.loop, closeBody, Src.reg?, TState.val, r3, Option.filter]
  have hit : iter (env k d t) (W.st t i) 2061 [(.setp .lt 32 false, 2062, [.reg 2061, .reg 2060])] 0 = some (((W.st t i).set 2061 0).set 2062 1) := by
    have g1 : ((W.st t i).set 2061 0).val (env k d t) (.reg 2061) = some 0 := rfl
    have g2 : ((W.st t i).set 2061 0).val (env k d t) (.reg 2060) = some n0 := r3
    have g3 : (AluOp.setp .lt 32 false).unspec [0, n0] = none := rfl
    have g4 : AluOp.apply (.setp .lt 32 false) [0, n0] = 1 := by rw [op_lt, ite_eq_left (by rw [Nat.zero_mod]; exact hpos)]
    simp only [iter, runBody, List.mapM_cons, List.mapM_nil, g1, g2, g3, g4, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    rfl
  have hev : cnd.eval (.num 0) = some false := by
    rw [Cond.loop_iter hcl (by simp) 0, hit]; simp [TState.set]
  have hby := W.set.glBytes t hB (a := bufA k + 28) (w := 4) (by omega) (by omega) (by decide) (by omega)
  obtain ⟨q, hq⟩ : ∃ q, (Instr.spin (.strong .relaxed .sys) (.sp .global) 4 2061 (.disp 930 64 0) [(.setp .lt 32 false, 2062, [.reg 2061, .reg 2060])] 2062 true).step (env k d t) (W.st t i) ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ ⟨fun _ => 0, fun _ _ _ => none⟩ = some q := by
    simp only [Instr.step]
    refine bind_ex e1 (bind_ex hby (bind_ex hcl (bind_ex (a := ()) ?_ ⟨_, rfl⟩)))
    rw [guard_iff]; exact ⟨by decide, hev⟩
  exact N.takes (N.valid_of hl hq)

/-- The other kinds of lines. -/
def restK : Instr Nat → Bool
  | .ld _ (.sp .param) .. | .cpBulk .. | .commit .. | .tcCp .. | .mma .. | .trap | .spin .. => true
  | _ => false
theorem kinds_all : ((List.range len).all fun p => (line p).2.mask.isSome || plainK (line p).2 || gK (line p).2 || !(taps (line p).2).isEmpty || restK (line p).2) = true := by decide +kernel
/-- A copy goes into the pair's shared memory, or out of the block's own. -/
theorem bulk_forms : ((List.range len).all fun p => match (line p).2 with
  | .cpBulk dw sw _ _ sz _ cm g => cm.isNone && !g && (decide (dw = .cluster) && decide (sw = .sp .global) || decide (dw = .sp .global) && decide (sw = .sp .shared)) && (match sz with | .im2col .. => false | _ => true)
  | _ => true) = true := by decide +kernel
theorem trap_at : ((List.range len).all fun p => match (line p).2 with | .trap => Nat.beq p 2738 | _ => true) = true := by decide +kernel
theorem byHand_all : ∀ p ∈ byHand, p ∈ second ∨ p = 335 ∨ p = 608 ∨ p = 663 ∨ p = 5473 ∨ p ∈ rowLs ∨ p ∈ outLs ∨ ∃ q ∈ clears, q.1 = p := by decide

/-- **Every address in the device's buffer is where it should be.** -/
theorem gaddr_all {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (T : Told' W t i) (ho : W.pc t i ∉ outLs) : ∀ x ∈ gtaps (line (W.pc t i)).2, ∃ v, (W.st t i).val (env k d t) x.1 = some v ∧ InBuf k v x.2 := by
  intro x hx
  cases hb : byHand.any (Nat.beq (W.pc t i)) with
  | false => exact gaddr hi hp T.owed hb hx
  | true =>
    obtain ⟨p, h1, h2⟩ := List.any_eq_true.1 hb
    rw [Nat.beq_eq] at h2
    rw [← h2] at h1
    rcases byHand_all _ h1 with h | h | h | h | h | h | h | ⟨⟨p', v, c, o, two⟩, h3, h4⟩
    · exact gaddr7 hi hp T.owed h (T.slice h) hx
    · exact gaddr335 hi hp T.owed h hx
    · exact (in608 hi hp h hx).imp fun _ h => ⟨h.1, h.2.buf⟩
    · exact T.poll (.inl h) x hx
    · exact T.poll (.inr h) x hx
    · exact (rows_in hi hp h hx).imp fun _ h => ⟨h.1, h.2.buf⟩
    · exact absurd h ho
    · exact (clears_in hi hp (v := v) (c := c) (o := o) (two := two) (h4 ▸ h3) hx).imp fun _ h => ⟨h.1, h.2.buf⟩

/-- **A line that meets nobody has its step.** -/
theorem line_valid {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (T : Told' W t i) (hm : (line (W.pc t i)).2.mask.isSome = false) : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hk := List.all_eq_true.1 kinds_all _ (List.mem_range.2 N.lt)
  simp only [Bool.or_eq_true] at hk
  change ((((line (W.pc t i)).2.mask.isSome = true ∨ plainK (line (W.pc t i)).2 = true) ∨ gK (line (W.pc t i)).2 = true) ∨ (!(taps (line (W.pc t i)).2).isEmpty) = true) ∨ restK (line (W.pc t i)).2 = true at hk
  rcases hk with (((h | h) | h) | h) | h
  · rw [hm] at h; cases h
  · exact plain_valid hi hp h
  · by_cases ho : W.pc t i ∈ outLs
    · obtain ⟨g, i1, hl⟩ : ∃ g i1, line (W.st t i).pc = (g, i1) := ⟨_, _, rfl⟩
      have hs := List.all_eq_true.1 (by decide +kernel : (outLs.all fun p => (line p).1.isNone && match (line p).2 with | .st _ (.sp .global) .. => true | _ => false) = true) _ ho
      rw [show line (W.pc t i) = _ from hl, Bool.and_eq_true] at hs
      obtain rfl := Option.isNone_iff_eq_none.1 hs.1
      have hs := hs.2
      cases i1 with
      | st sm sp w a xs =>
        cases sp with
        | sp z =>
          cases z <;> first | (exfalso; cases hs; done) | skip
          obtain ⟨v, w', m, h1, h2, h3, h4, h5⟩ := outs_in hi hp ho (x := (a, w * xs.length)) (by rw [show line (W.pc t i) = _ from hl]; exact List.mem_singleton_self _)
          obtain ⟨ls, h6⟩ := outs_elems W (t := t) h3 h4 h5 h2
          obtain ⟨vs, h7⟩ := Option.isSome_iff_exists.1 (Front.mapM_isSome (l := xs) (f := (W.st t i).val (env k d t)) fun b hb => by obtain ⟨tm, -, hv⟩ := N.reads hl b (List.mem_append_right _ (List.mem_cons_of_mem _ hb)); rw [hv]; rfl)
          obtain ⟨q, hq⟩ : ∃ q, (Instr.st sm (.sp .global) w a xs).step (env k d t) (W.st t i) ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all = some q := ⟨_, bind_eq h1 (bind_eq h6 (bind_eq h7 rfl))⟩
          exact N.takes (N.valid_of hl hq)
        | _ => cases hs
      | _ => cases hs
    · exact g_valid hi h (gaddr_all hi hp T ho)
  · exact s_valid hi hp (by simpa using h) fun x hx => saddr_all hi hp T.owed hx
  · obtain ⟨g, i1, hl⟩ : ∃ g i1, line (W.pc t i) = (g, i1) := ⟨_, _, rfl⟩
    have h : restK i1 = true := by rw [hl] at h; exact h
    cases i1 with
    | ld sm sp w ds a =>
      cases sp with
      | sp z => cases z <;> first | (exfalso; cases h; done) | exact param_valid hi hp hl
      | _ => cases h
    | cpBulk dw sw dst src sz mb cm gg =>
      have hf := List.all_eq_true.1 bulk_forms _ (List.mem_range.2 N.lt)
      rw [show line (W.st t i).pc = _ from hl] at hf
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', Option.isNone_iff_eq_none] at hf
      obtain ⟨⟨⟨rfl, rfl⟩, hw⟩, hz⟩ := hf
      cases sz with
      | bytes n => exact bytes_valid hi hp T.rows hl
      | tile bs =>
        rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact tile_valid hi hp T.named hl
        · exact store_valid hi hp T.owed hl
      | im2col => cases hz
    | commit a m => exact commit_valid hi hp T.owed hl
    | tcCp sh a o b => exact cp_valid hi hp hl
    | mma k d o a aT b i' ms sc en => exact mma_valid hi hp T.height hl
    | trap =>
      exfalso
      have h1 := List.all_eq_true.1 trap_at _ (List.mem_range.2 N.lt)
      rw [show line (W.st t i).pc = _ from hl] at h1
      exact T.col0 (Nat.beq_eq.symm ▸ h1 : W.pc t i = 2738)
    | spin sm sp w u a body x pos =>
      by_cases h1 : W.pc t i = 2674
      · exact poll2674 hi hp h1
      by_cases h2 : W.pc t i = 2677
      · exact poll2677 hi hp (W.clean hp) h2
      refine spin_valid hi hl ⟨h1, h2⟩ ?_
      have hs := List.all_eq_true.1 spins_global _ (List.mem_range.2 N.lt)
      rw [show line (W.st t i).pc = _ from hl] at hs
      obtain rfl := of_decide_eq_true hs
      have ho : W.pc t i ∉ outLs := fun ho => by
        have hs := List.all_eq_true.1 (by decide +kernel : (outLs.all fun p => match (line p).2 with | .st .. => true | _ => false) = true) _ ho
        rw [hl] at hs; cases hs
      exact gaddr_all hi hp T ho (a, w) (by rw [hl]; exact List.mem_singleton_self _)
    | _ => cases h

/-- What of a line is quiet once it has its step. -/
theorem alone_kinds : ((List.range len).all fun p => (line p).2.mask.isSome || alone (line p).2 || (match (line p).2 with | .cpBulk .. | .trap => true | _ => false)) = true := by decide +kernel

/-- The address of a tile's map names one. -/
theorem tile_map {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hn : Named W t i) {g : Guard Nat} {dw sw : Win} {dst src : Src Nat} {bs : List (List (Src Nat))} {mb cm : Option (Src Nat)} {gg : Bool} (hl : line (W.pc t i) = (g, .cpBulk dw sw dst src (.tile bs) mb cm gg)) :
    ((env k d t).tmap ((W.st t i).num (env k d t) (if sw = .sp .global then src else dst))).isSome := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hf := List.all_eq_true.1 bulk_forms _ (List.mem_range.2 N.lt)
  rw [show line (W.st t i).pc = _ from hl] at hf
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hf
  rcases hf.1.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h := List.all_eq_true.1 tiles_ok _ (List.mem_range.2 N.lt)
    change tileOk (W.pc t i) = true at h
    unfold tileOk at h
    rw [hl] at h
    split at h
    rotate_left
    · cases h
    · rename_i hne; exact absurd rfl (hne _ _ _ _ _ _ _)
    rename_i c cs mb heq
    cases heq
    simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h
    obtain ⟨-, h⟩ := h
    split at h
    swap
    · cases h
    rename_i v L n R hk
    unfold tileK at hk
    split at hk
    swap
    · cases hk
    rename_i v' hmv
    obtain ⟨x, hkv, hx⟩ := Option.map_eq_some_iff.1 hk
    cases hx
    have hnum := tile_num hi hn h hkv
    obtain ⟨m, hm, -, -, hsmall⟩ := kind_map (k := k) (C := C) (tileC_kind h) hkv hnum
    obtain ⟨ts, s1, s2⟩ := Option.bind_eq_some_iff.1 (show (rd (bankAt (W.pc t i)) src).bind mapT = some v from hmv)
    rw [ite_eq_left rfl, TState.num_of_val (rd_ok N.win N.lt32 N.on.2 s1), (mapT_ok s2 (W.ρ t i)).2 hsmall, Setup.tmap (t := t) W.set hm]; rfl
  · have h := List.all_eq_true.1 stores_ok _ (List.mem_range.2 N.lt)
    change storeOk (W.pc t i) = true at h
    unfold storeOk at h
    rw [hl] at h
    simp only [Bool.and_eq_true] at h
    have h := h.2
    split at h
    swap
    · cases h
    simp only [Bool.and_eq_true] at h
    obtain ⟨td, a1, a2⟩ := (Option.any_eq_true _ _).1 h.1.1.1
    obtain ⟨m, hm, -⟩ := mid_map (k := k) (C := C)
    have e : td.eval (W.ρ t i) = 2 ^ 42 + 2359296 := by rw [← strip_eval, sameT_eq a2]; rfl
    rw [ite_eq_right (by simp), TState.num_of_val (rd_ok N.win N.lt32 N.on.2 a1), e, Setup.tmap (t := t) W.set hm]; rfl

/-- **No line fails**, given what others told. -/
theorem fine_of (T : ∀ t i, i < (W.runs t).length → W.Past t i → Told' W t i) {t : Thread k} {i : Nat} {r : Rec} (hr : (W.runs t)[i]? = some r) (hd : W.Done t i) : r.fails = false := by
  rcases W.whole with hw | hw
  swap
  · refine no_fail fun st hst hf => ?_
    obtain ⟨a, h1⟩ := List.mem_iff_getElem?.1 hst
    obtain ⟨b, h2⟩ := List.mem_iff_getElem?.1 hf
    obtain ⟨e, he⟩ := hd ((own_of hr).2 (by rw [h1]; exact h2) : ownAt W.runs t i a b = some .fail)
    exact hw he
  have hp : W.Past t i := fun m _ => hw t m
  obtain ⟨hi, hrc⟩ := List.getElem?_eq_some_iff.1 hr
  have N := W.nx hr
  cases hm : (line (W.pc t i)).2.mask.isSome with
  | true => exact W.all_good hr hm hd hp
  | false =>
    have T := T t i hi hp
    have hv : Valid (env k d t) (W.st t i) r (W.st t (i + 1)) := hrc ▸ line_valid hi hp T hm
    have hk := List.all_eq_true.1 alone_kinds _ (List.mem_range.2 N.lt)
    obtain ⟨g, i1, hl⟩ : ∃ g i1, line (W.pc t i) = (g, i1) := ⟨_, _, rfl⟩
    unfold Valid at hv
    rw [N.fetch, show line (W.st t i).pc = _ from hl] at hv
    obtain ⟨told, pick, hv⟩ := hv
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨b, -, hv⟩ := hv
    cases b with
    | false => rw [← (Prod.mk.inj (Option.some.inj hv)).1]; rfl
    | true =>
      have hv : i1.step (env k d t) (W.st t i) told pick = some (r, W.st t (i + 1)) := hv
      rw [show line (W.st t i).pc = _ from hl] at hk
      rw [hl] at hm
      simp only [hm, Bool.false_or, Bool.or_eq_true] at hk
      rcases hk with hk | hk
      · exact alone_quiet hk hv
      · cases i1 with
        | cpBulk dw sw dst src sz mb cm gg =>
          have hf := List.all_eq_true.1 bulk_forms _ (List.mem_range.2 N.lt)
          rw [show line (W.st t i).pc = _ from hl] at hf
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', Option.isNone_iff_eq_none] at hf
          obtain ⟨⟨⟨rfl, rfl⟩, hw⟩, hz⟩ := hf
          cases sz with
          | bytes n => exact bulk_quiet hv (.inl ⟨n, rfl⟩)
          | tile bs => exact bulk_quiet hv (.inr (tile_map hi T.named hl))
          | im2col => cases hz
        | trap => cases hv
        | _ => cases hk
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.fine_of
