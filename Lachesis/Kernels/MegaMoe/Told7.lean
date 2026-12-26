import Kernels.MegaMoe.Told6

/-! # What a lane reads of its block's count -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem late280 : ∀ q < len, potOk (tab [(0, 281, 0), (281, 1170, 1), (5924, 5929, 1)]) [(280, 1)] q = true := tab_ok (by decide +kernel)
theorem cnt_le_cntL {L : List Nat} {K : Nat} {st : Nat → State} (hK : K ∈ L) : ∀ i, cnt st K i ≤ cntL L st i
  | 0 => Nat.le_refl 0
  | i + 1 => by
    have := cnt_le_cntL (st := st) hK i
    simp only [cnt, cntL]
    by_cases h : (st i).pc = K
    · rw [ite_eq_left h, ite_eq_left (by rw [h]; exact hK)]; omega
    · rw [ite_eq_right h]; omega
theorem mem_rowsAt {C : Call} {n c e r : Nat} : r ∈ cellRows C n c e ↔ r < n ∧ r / 128 = c ∧ C.expert r = e := by unfold cellRows; rw [Finset.mem_filter, Finset.mem_range]
theorem rowsAt_card {C : Call} {n c e : Nat} : (cellRows C n c e).card ≤ 128 := by
  have : cellRows C n c e ⊆ (Finset.range 128).image (128 * c + ·) := fun r hr => by
    obtain ⟨-, h, -⟩ := mem_rowsAt.1 hr
    exact Finset.mem_image.2 ⟨r % 128, Finset.mem_range.2 (Nat.mod_lt _ (by decide)), by omega⟩
  exact (Finset.card_le_card this).trans (Finset.card_image_le.trans (Finset.card_range _).le)
theorem add_one (n : Nat) : (Upd.atom (.alu (.add 32)) [1] 4).eval (.num n) = some (.num ((n + 1) % 2 ^ (8 * 4))) := by
  change some (Val.num ((n % 2 ^ 32 + 1) % 2 ^ 32 % 2 ^ 32)) = _
  congr 2; omega

namespace World
theorem wd_length {c e : Nat} : (cword c e).length = 4 := by simp [cword]
theorem wd_ne {c e : Nat} : cword c e ≠ [] := by intro h; have := wd_length (c := c) (e := e); rw [h] at this; cases this
theorem wd_bits (W : World k d C) {c e : Nat} : ∀ l ∈ cword c e, (W.H.space l).bits = 8 := fun l hl => by
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hl; rw [(home_sm W _ _).2.1]; rfl

/-- **Barrier 0**: what a lane of the count does before its first or its second meeting there is before what comes behind that. -/
theorem bar0_before {x y : W.E} {t u : Thread k} {i j i' j' : Nat} {a b : Ev Loc} (hx : W.H.ev x = .own t (t, i) i' a) (hy : W.H.ev y = .own u (u, j) j' b) (h1 : W.H.tcgen05 x = false) (h2 : W.H.tcgen05 y = false) (hc : t.1.val = u.1.val) (ht : wp t < 4) (hu : wp u < 4) (hl : W.pc u j < 365)
    (h : (W.pc t i < 280 ∧ 280 < W.pc u j) ∨ 280 < W.pc t i ∧ W.pc t i < 310 ∧ 310 < W.pc u j) : W.H.BasePath x y := by
  have mem : ∀ {v : Thread k}, wp v < 4 → wp v ∈ barW (0 : Fin 16).val := fun {v} h => by change wp v ∈ [0, 1, 2, 3]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have rng : ∀ {a b p : Nat}, (Nat.ble a p && Nat.blt p b) = decide (a ≤ p ∧ p < b) := fun {a b p} => by rw [ble_dec, blt_dec]; simp
  have val : ∀ {v : Thread k} {m : Nat}, m < (W.runs v).length → W.pc v m < 365 → (cntL (barLs 0) (W.st v) m : Int) = if W.pc v m < 281 then 0 else if W.pc v m < 311 then 1 else 2 := fun {v m} hm h3 => by
    refine lap_at ct0 (by decide) hm ?_
    simp only [tab, rng]
    by_cases h4 : W.pc v m < 281
    · simp [h4]
    · by_cases h5 : W.pc v m < 311
      · simp [h4, h5, show 281 ≤ W.pc v m by omega]
      · simp [h4, h5, h3, show 311 ≤ W.pc v m by omega]
  have v1 := val (ev_len hx) (by omega)
  have v2 := val (ev_len hy) hl
  refine bar_cross (b := 0) hx hy hc (mem ht) (mem hu) (fun hm => ?_) ?_ h1 h2
  · have := bar0_far _ hm; omega
  · change cntL (barLs 0) _ _ < cntL (barLs 0) _ _
    rcases h with h | h
    · rw [ite_eq_left (by omega)] at v1
      rw [ite_eq_right (by omega)] at v2
      split at v2 <;> omega
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)] at v1
      rw [ite_eq_right (by omega), ite_eq_right (by omega)] at v2
      omega

theorem CountAdd.facts {p c e : Nat} {a : W.E} (h : CountAdd W p c e a) : ¬W.H.IsInit a ∧ W.H.Reads a ∧ W.H.Writes a ∧ W.H.fp a = cword c e ∧ W.H.tcgen05 a = false ∧ W.H.proxy a = .generic ∧ W.H.ctaOf a = c ∧ (∀ n, W.H.rv a = .num n → W.H.wv a = .num ((n + 1) % 2 ^ (8 * (cword c e).length))) := by
  obtain ⟨u, j, v, -, h2, -, -, -, -, h⟩ := h
  refine ⟨not_init_own h, by simp [Exec.Reads, Exec.acc?, h, Op.reads], by simp [Exec.Writes, Exec.acc?, h, Op.writes], by simp only [Exec.fp, h, Ev.fp], by simp [Exec.tcgen05, h], proxy_own h (by simp), (cta_own h).trans h2, fun n hn => ?_⟩
  obtain rfl : v = .num n := by simpa [Exec.rv, Exec.acc?, h, Op.rv?, Op.mapR] using hn
  rw [wd_length, show W.H.wv a = ((Upd.atom (.alu (.add 32)) [1] 4).eval (.num n)).getD (.num n) by simp [Exec.wv, h, Exec.acc?], add_one]; rfl
theorem CountAdd.atomic {p c e : Nat} {a b : W.E} (h : CountAdd W p c e a) (h' : CountAdd W p c e b) : W.H.AtomicWith a b := by
  have c1 := h.facts.2.2.2.2.2.2.1
  have c2 := h'.facts.2.2.2.2.2.2.1
  obtain ⟨u, j, v, -, -, -, -, -, -, h⟩ := h
  obtain ⟨u', j', v', -, -, -, -, -, -, h'⟩ := h'
  exact .inl (.of_cta h h' (c1.trans c2.symm) rfl rfl)
open Classical in
/-- The updates of a count, all of them. -/
noncomputable def countAdds (W : World k d C) (p c e : Nat) : Finset W.E := W.he.finite_noninitial.toFinset.filter (CountAdd W p c e)
open Classical in
theorem mem_adds {p c e : Nat} {a : W.E} : a ∈ countAdds W p c e ↔ CountAdd W p c e a := by
  unfold countAdds
  rw [Finset.mem_filter, Set.Finite.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨h.facts.1, h⟩⟩

theorem thr_row {t u : Thread k} (h1 : t.1.val = u.1.val) (h2 : row t = row u) : t = u := by
  have : t.2.val = u.2.val := by unfold row at h2; omega
  exact Prod.ext (Fin.ext h1) (Fin.ext this)

/-- The row that an event's lane counts. -/
def rowOf (W : World k d C) (a : W.E) : Nat := match W.H.ev a with
  | .own t _ _ _ => row t
  | _ => 0
/-- **No row is own_count twice in a pass.** -/
theorem adds_row {p c e e' : Nat} (hp : p = 273 ∨ p = 326) {a b : W.E} (ha : CountAdd W p c e a) (hb : CountAdd W p c e' b) (h : rowOf W a = rowOf W b) : a = b := by
  obtain ⟨u, j, w, k1, k2, k3, k4, k5, k6, k7⟩ := ha
  obtain ⟨u', j', w', k1', k2', k3', k4', k5', k6', k7'⟩ := hb
  unfold rowOf at h
  rw [k7, k7'] at h
  obtain rfl := thr_row (k2.trans k2'.symm) h
  have hj := ev_len k7
  obtain ⟨-, -, -, -, -, -, -, -, h273, h326, -⟩ := count_tests
  obtain rfl : j = j' := by
    rcases hp with rfl | rfl
    · exact pass_once (.head _) hj (ev_len k7') (past_of k7) (past_of k7') k1 k1' h273 (by decide)
    · exact pass_once (.tail _ (.head _)) hj (ev_len k7') (past_of k7) (past_of k7') k1 k1' h326 (by decide)
  obtain ⟨-, -, -, v, hrc⟩ := count_at hj (past_of k7) (hp.imp k1.trans k1.trans)
  exact own_one (List.getElem?_eq_getElem hj) (by rw [hrc]; rfl) k7 k7'

/-- **A lane that waits at barrier 0 has own_count its row.** -/
theorem count_done {u : Thread k} {i : Nat} (hi : i < (W.runs u).length) (hp : W.Past u i) (hpc : W.pc u i = 280) (hw : wp u < 4) (hr : row u < rows k) (he : C.expert (row u) < 16) : ∃ a, CountAdd W 273 u.1 (C.expert (row u)) a ∧ rowOf W a = row u := by
  have T := W.way u
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := edges278
  obtain ⟨⟨t1, t1'⟩, -, ⟨t3, t3'⟩, -, -, -, h265, -, h262, -, h268, -⟩ := count_tests
  obtain ⟨l265, -, o265, -⟩ := count_lines
  have hR := (out_room W).2.2.2
  obtain ⟨m1, m2, m3, -⟩ := T.at_ (q := 278) hi.le hpc (by decide) a3.le (by decide)
  have hrow := row_def u
  have hln := ln_lt u
  -- where it came from
  have pred : ∀ {i q}, 0 < q → i ≤ (W.runs u).length → W.pc u i = q → ∃ m, i = m + 1 := fun {i q} h0 _ h => by
    cases i with
    | zero => exact absurd (T.pc0.symm.trans h) (by omega)
    | succ m => exact ⟨m, rfl⟩
  obtain ⟨m, hm⟩ := pred (by decide) (by omega) m2
  rw [hm] at m2
  have hml : m < (W.runs u).length := by omega
  have hpm : W.Past u m := hp.mono (by omega)
  have hpr := came_from W hml m2 (by decide) (by decide +kernel)
  rw [a1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with h | h
  · exfalso
    have hb := (took_br hml h a6 a7).1 (by rw [show W.pc u (m + 1) = 278 from m2]; decide)
    simp only [Term.eval, op_ge, op_add, op_mov, op_shl _ _ _ (show 5 ≤ 32 by decide) (show 5 < 2 ^ 32 by decide), op_shl _ _ _ (show 7 ≤ 32 by decide) (show 7 < 2 ^ 32 by decide), (wp_num hml.le hpm (by omega)).1, (tid_num hml.le).2, rows_at' hml.le hpm (by omega), base_num (W.wp_lt u) (W.set.cta u)] at hb
    rw [ite_eq_right (by have := W.set.cta u; omega)] at hb; exact hb rfl
  obtain ⟨n1, n2, n3, -⟩ := T.at_ (q := 274) hml.le h (by decide) a4.le (by decide)
  obtain ⟨n, hn⟩ := pred (by decide) (by omega) n2
  rw [hn] at n2
  have hnl : n < (W.runs u).length := by omega
  have hpn : W.Past u n := hp.mono (by omega)
  have hpr := came_from W hnl n2 (by decide) (by decide +kernel)
  rw [a2] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with h | h | h
  · exfalso
    have hbs := base_kept (.head _) hnl.le hpn h (by decide) h262 (by decide)
    have hb := (took_br hnl h t1 t1').1 (by rw [show W.pc u (n + 1) = 274 from n2]; decide)
    simp only [Term.eval, op_or, op_gt, op_ge, op_add, op_mov, hbs, ln_num hnl.le, rows_at' hnl.le hpn (by omega)] at hb
    rw [ite_eq_right (by omega), ite_eq_right (by have := W.set.cta u; omega)] at hb; exact hb rfl
  · exfalso
    obtain ⟨k1, k2, k3, k4⟩ := ans_seen W hnl h (q := 265) (by rw [h268]; decide) (by decide)
    have hx := load_expert (.head _) k1 (hpn.mono (by omega)) k3 l265 o265 (.inr rfl) h265 (by decide) hr
    have hv : W.ρ u n 2220 = C.expert (row u) := by
      rw [show (2220 : Nat) = ans 265 0 from rfl, k4 0 (by decide), l265]
      change ((W.st u _).regs 187).getD 0 = _
      rw [hx, Option.getD_some]; exact Nat.mod_eq_of_lt (by omega)
    have hb := (took_br hnl h t3 t3').1 (by rw [show W.pc u (n + 1) = 274 from n2]; decide)
    simp only [Term.eval, op_ne, op_and, hv] at hb
    generalize C.expert (row u) = E at he hb
    interval_cases E <;> exact hb rfl
  · obtain ⟨-, -, -, v, hrc⟩ := count_at hnl hpn (.inl h)
    have hr' := List.getElem?_eq_getElem hnl
    obtain ⟨a, ha⟩ := hp n (by omega) ((own_of hr').2 (by rw [hrc]; rfl) : ownAt W.runs u n 0 0 = some _)
    exact ⟨a, ⟨u, n, v, h, rfl, hw, hr, rfl, he, ha⟩, by unfold rowOf; rw [ha]⟩
end World
end Lachesis.MegaMoe
