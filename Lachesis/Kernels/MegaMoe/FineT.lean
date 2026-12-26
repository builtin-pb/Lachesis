import Kernels.MegaMoe.RowT

/-! # No line fails, given the experts' totals

`Told'` holds of every thread in every run in which the totals that threads read are right (`Totals`), but for the column that the allocation gave. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

/-- The loads of the table of who gave a row. -/
def metaL : List Nat := [4958, 4965, 4972, 4979, 4986, 5103, 5110, 5117, 5124, 5131, 5249, 5256, 5263, 5270, 5277]
def metaOk (p : Nat) : Bool := match line p with
  | (none, .ld .weak (.sp .global) 4 [_] a) => Nat.ble 118 p && (rd (bankAt p) a).any fun t => (rngAt (allAt facts (ranges ++ owed) p) p [] t).any (·.le ⟨1, 0, 192314108, 4, 0⟩)
  | _ => false
theorem metas_ok : (metaL.all metaOk) = true := by decide +kernel
theorem loads_list : loads.map (·.1) = [2660, 2868, 5116, 5404, 9252] ++ metaL.map (fun p => 100 + 8 * p) ++ [43772, 23468, 23532, 11140, 105632, 110243, 105127] := by decide +kernel
theorem line627 : line 627 = (none, .spin (.strong .relaxed .sys) (.sp .global) 8 465 (.disp 464 64 0) [(.setp .lt 64 false, 466, [.reg 465, .imm 4294967296])] 466 true) := by decide +kernel

namespace World
/-- The blocks are 88 at most together. -/
theorem sums_given (TN : Totals W N) (t : Thread k) (i : Nat) (hi : i ≤ (W.runs t).length) (hp : W.Past t i) : Given W sumB t i := fun j hj x hx _ => by
  rw [sumB, List.mem_singleton] at hx; subst hx
  exact num_ok W ((sum_right TN.toLanes (j + 1) (by omega) (hp.mono (by omega))).trans (sum_blk TN.small))

/-- The word of an expert that the last part loads. -/
theorem last_word {t : Thread k} {m : Nat} (hml : m < (W.runs t).length) (hpm : W.Past t (m + 1)) (h : W.pc t m = 5459) : W.ρ t (m + 1) 43772 ≤ 4294967295 := by
  obtain ⟨a1, a2, -⟩ := lines_last
  obtain ⟨-, h64, h16⟩ := buf_room W
  have hrow := (row_out (i := m) hml.le (hpm.mono (Nat.le_succ m)) (by rw [h]; decide)).trans_le (out_room W).2.2.2
  have Nm := W.nx (List.getElem?_eq_getElem hml)
  have hva := rd_ok Nm.win Nm.lt32 Nm.on.2 (a := .disp 4972 64 192106752) (by rw [show (W.st t m).pc = 5459 from h]; exact a2)
  have hb := buf hml.le (hpm.mono (Nat.le_succ m)) (by rw [h]; decide) (by rw [h]; decide)
  have e : (Term.disp (.binary (.add 64) (.unary .mov (.var 1036)) (.binary (.mulWide 32 false) (.var 160416) (.lit 8))) 64 192106752).eval (W.ρ t m) = bufA k + 192106752 + 8 * W.ρ t m 160416 := by
    rw [show (192106752 : Int) = ((192106752 : Nat) : Int) from rfl, disp_eval]
    simp only [Term.eval, op_add, op_mov, op_wide32, hb]
    exact exp_num h64 hrow
  rw [e] at hva
  obtain ⟨ev, n, -, h2⟩ := ld_head hml hpm (by rw [h]; exact a1) hva (exp_room h16 hrow).1 (exp_room h16 hrow).2.1 (exp_room h16 hrow).2.2 (by decide)
  rw [ans_is W hml (by decide) (by rw [h]; decide), h, a1]
  change ((W.st t (m + 1)).regs 4970).getD 0 ≤ _
  rw [h2, Option.getD_some, show 8 * 4 = 32 by rfl]
  exact Nat.le_sub_one_of_lt (Nat.mod_lt _ (by decide))

/-- **Every number that memory tells a thread is in its range.** -/
theorem loads_told (TN : Totals W N) (t : Thread k) (j : Nat) (hj : j < (W.runs t).length) (hp : W.Past t (j + 1)) (hO : Owed W t j) : ∀ x ∈ loads, W.ρ t (j + 1) x.1 ≠ W.ρ t j x.1 → InIv (starts k t) (W.ρ t (j + 1) x.1) x.2 := by
  intro x hx hne
  have hpj := hp.mono (Nat.le_succ j)
  have hd : W.Done t j := hp j (Nat.lt_succ_self j)
  have hWp := (wide plainF_ok plainR_ok plainG_ok (show j + 1 ≤ _ from hj) hp (plain_given W (j + 1) hj hp)).1
  have B := sums_given TN
  have hmem : x.1 ∈ loads.map (·.1) := List.mem_map_of_mem hx
  have uniq : ∀ y ∈ loads, y.1 = x.1 → y = x := fun y hy he => (by decide +kernel : ∀ x ∈ loads, ∀ y ∈ loads, y.1 = x.1 → y = x) x hx y hy he
  by_cases hm : ∃ p ∈ metaL, x.1 = 100 + 8 * p
  · obtain ⟨p, h1, h2⟩ := hm
    have hw : x.2 = ⟨0, 0, 4294967295, 1, 0⟩ := (by decide +kernel : ∀ x ∈ loads, ∀ p ∈ metaL, x.1 = 100 + 8 * p → x.2 = ⟨0, 0, 4294967295, 1, 0⟩) x hx p h1 h2
    have hp5 : p < 5930 := (by decide : ∀ p ∈ metaL, p < 5930) p h1
    obtain ⟨c1, c2, c3⟩ := ans_change W hj (by omega) hne
    have hpc : W.pc t j = p := by unfold ans at c1 c2; omega
    have hok := List.all_eq_true.1 metas_ok p h1
    unfold metaOk at hok
    split at hok
    swap
    · cases hok
    rename_i y a hl
    rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at hok
    have K := known_at hj hpj hO (by rw [hpc]; exact hok.1)
    rw [hpc] at K
    obtain ⟨tm, g1, g2⟩ := (Option.any_eq_true _ _).1 hok.2
    obtain ⟨r, g3, g4⟩ := (Option.any_eq_true _ _).1 g2
    obtain ⟨z, z1, -, z3, z4⟩ := le_ok (K.at_ (starts_ok W t) (by simp) g3) g4
    have Nx := W.nx (List.getElem?_eq_getElem hj)
    have hva := rd_ok Nx.win Nx.lt32 Nx.on.2 (by rw [show (W.st t j).pc = p from hpc]; exact g1)
    rw [z1, starts_one] at hva
    have z3 : z ≤ 192314108 := z3
    have z4 : z % 4 = 0 := z4
    obtain ⟨-, -, h16⟩ := buf_room W
    obtain ⟨e, n, -, h5⟩ := ld_head hj hp (by rw [hpc]; exact hl) hva (Nat.le_add_right _ _) (by omega) (by omega) (by decide)
    rw [hw, c3, hpc, hl, h2, show 100 + 8 * p - ans p 0 = 0 by unfold ans; omega]
    change InIv _ (((W.st t (j + 1)).regs y).getD 0) _
    rw [h5]; exact num_ok W (Nat.le_sub_one_of_lt (Nat.mod_lt _ (by decide)))
  simp only [not_exists, not_and] at hm
  rw [loads_list, List.append_assoc, List.mem_append, List.mem_append] at hmem
  rcases hmem with h | h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h
    · rw [← uniq (2660, ⟨0, 0, 4294967295, 1, 0⟩) (by simp [loads]) h.symm]
      exact hWp _ (List.mem_append_right _ (by simp [plainG]))
    · rw [← uniq (2868, ⟨0, 0, 18446744073709551615, 1, 0⟩) (by simp [loads]) h.symm]
      exact hWp _ (List.mem_append_right _ (by simp [plainG]))
    · rw [← uniq (5116, ⟨0, 0, 18446744073709551615, 1, 0⟩) (by simp [loads]) h.symm]
      rw [h] at hne
      obtain ⟨c1, c2, c3⟩ := ans_change W hj (by decide) hne
      have hpc : W.pc t j = 627 := by unfold ans at c1 c2; omega
      have hl : line (W.pc t j) = _ := (congrArg line hpc).trans line627
      obtain ⟨v, g1, g2⟩ := gaddr hj hpj hO (by rw [hpc]; decide) (x := (.disp 464 64 0, 8)) (by rw [hl]; exact List.mem_singleton_self _)
      have hv := spin_valid hj hl (by omega) ⟨v, g1, g2⟩
      obtain ⟨e, n, c, -, -, g6⟩ := spin_head hj hp hl (by decide) g1 g2.1 g2.2.1 g2.2.2.1 g2.2.2.2 hv
      rw [c3, hpc, line627]
      change InIv _ (((W.st t (j + 1)).regs 465).getD 0) _
      rw [g6]; exact num_ok W (Nat.le_sub_one_of_lt (Nat.mod_lt _ (by decide)))
    · rw [← uniq (5404, ⟨0, 0, 4294967295, 1, 0⟩) (by simp [loads]) h.symm]
      rw [h] at hne
      obtain ⟨c1, c2, -⟩ := ans_change W hj (by decide) hne
      have hpc : W.pc t j = 663 := by unfold ans at c1 c2; omega
      exact num_ok W ((row_word TN t j hj hp hpc).2.trans (by decide))
    · rw [← uniq (9252, ⟨0, 0, 4294967295, 1, 0⟩) (by simp [loads]) h.symm]
      exact hWp _ (List.mem_append_right _ (by simp [plainG]))
  · obtain ⟨p, h1, h2⟩ := List.mem_map.1 h
    exact absurd h2.symm (hm p h1)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h
    · rw [← uniq (43772, ⟨0, 0, 4294967295, 1, 0⟩) (by simp [loads]) h.symm]
      rw [h] at hne
      obtain ⟨c1, c2, c3⟩ := ans_change W hj (by decide) hne
      have hpc : W.pc t j = 5459 := by unfold ans at c1 c2; omega
      exact num_ok W (last_word hj hp hpc)
    · rw [← uniq (23468, ⟨0, 0, 87, 1, 0⟩) (by simp [loads]) h.symm]
      rw [h] at hne
      obtain ⟨c1, c2, c3⟩ := ans_change W hj (by decide) hne
      have hpc : W.pc t j = 2921 := by unfold ans at c1 c2; omega
      obtain ⟨n, g1, g2, -⟩ := task_block B (p := 2921) (x := 4) (m := 1) (a := 140448) (by decide) hj hd hpj hpc (j := 0) (by decide) rfl
      rw [c3, hpc]
      change InIv _ (((W.st t (j + 1)).regs 2287).getD 0) _
      rw [g1]; exact num_ok W (g2 rfl)
    · rw [← uniq (23532, ⟨0, 0, 15, 1, 0⟩) (by simp [loads]) h.symm]
      exact num_ok W (slice_plain W (j + 1) hj hp)
    · rw [← uniq (11140, ⟨0, 0, 87, 1, 0⟩) (by simp [loads]) h.symm]
      rw [h] at hne
      obtain ⟨c1, c2, c3⟩ := ans_change W hj (by decide) hne
      have hpc : W.pc t j = 1380 := by unfold ans at c1 c2; omega
      obtain ⟨n, g1, g2, -⟩ := task_block B (p := 1380) (x := 4) (m := 4) (a := 121248) (by decide) hj hd hpj hpc (j := 0) (by decide) rfl
      rw [c3, hpc]
      change InIv _ (((W.st t (j + 1)).regs 1056).getD 0) _
      rw [g1]; exact num_ok W (g2 rfl)
    · rw [← uniq (105632, ⟨0, 0, 147, 1, 0⟩) (by simp [loads]) h.symm]
      rw [h] at hne
      have hq := head_change W hj (v := 105632) (q := 416) (by decide) (by decide +kernel) hne
      exact num_ok W ((exp_at hj hp hq).trans (by decide))
    · rw [← uniq (110243, ⟨0, 0, 17279, 1, 0⟩) (by simp [loads]) h.symm]
      rw [h] at hne
      exact row_given (row_word TN) (j + 1) hj hp j (Nat.lt_succ_self j) (110243, ⟨0, 0, 17279, 1, 0⟩) (by simp [rowG]) hne
    · rw [← uniq (105127, ⟨0, 0, 17279, 1, 0⟩) (by simp [loads]) h.symm]
      rw [h] at hne
      exact row_given (row_word TN) (j + 1) hj hp j (Nat.lt_succ_self j) (105127, ⟨0, 0, 17279, 1, 0⟩) (by simp [rowG]) hne

theorem owed_all (TN : Totals W N) (t : Thread k) (i : Nat) (hi : i ≤ (W.runs t).length) (hp : W.Past t i) : Owed W t i := owed_of (loads_told TN) _ t i le_rfl hi hp

/-- **What a thread is told is so**, given the totals and the allocation's column. -/
theorem told_all (TN : Totals W N) (H0 : ∀ (t : Thread k) (i : Nat), i < (W.runs t).length → W.Past t i → W.pc t i ≠ 2738) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) : Told' W t i where
  owed := owed_all TN t i hi.le hp
  named := named_ok TN.toLanes (sums_given TN) hi hp
  rows := rows_ok (owed_all TN) hi hp
  poll := fun h => by
    rcases h with h | h
    · intro x hx
      obtain ⟨e, he, s, hs, hadr⟩ := poll663 TN hi hp h
      have hNe := TN.each e (by omega)
      rw [h, line663.1, List.mem_singleton] at hx; subst hx
      have Nx := W.nx (List.getElem?_eq_getElem hi)
      have hva := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .disp 497 64 0) (by rw [show (W.st t i).pc = 663 from h]; exact line663.2.1)
      obtain ⟨-, -, h16⟩ := buf_room W
      refine ⟨_, hva, ?_⟩
      rw [hadr]
      refine ⟨by omega, ?_, ?_, by decide⟩
      · change _ + 4 ≤ _; omega
      · change _ % 4 = 0; omega
    · exact poll5473 hi hp h
  slice := slice_ok hi hp
  col0 := H0 t i hi hp
  height := height_ok TN.toLanes hi hp

/-- **No line of any thread fails, in any run in which the experts' totals are right**, but for the trap behind the allocation. -/
theorem fine_totals (TN : Totals W N) (H0 : ∀ (t : Thread k) (i : Nat), i < (W.runs t).length → W.Past t i → W.pc t i ≠ 2738) {t : Thread k} {i : Nat} {r : Rec} (hr : (W.runs t)[i]? = some r) (hd : W.Done t i) : r.fails = false :=
  W.fine_of (fun _ _ hi hp => told_all TN H0 hi hp) hr hd
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.fine_totals
