import Kernels.MegaMoeEightGpus.Told6

/-! # A block's count of an expert, as its lane reads it -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

namespace World
theorem wd_length {c e : Nat} : (cword k c e).length = 4 := by simp [cword]
theorem wd_ne {c e : Nat} : cword k c e ≠ [] := by intro h; have := wd_length (k := k) (c := c) (e := e); rw [h] at this; cases this
theorem wd_bits (W : World k C) {c e : Nat} : ∀ l ∈ cword k c e, (W.H.space l).bits = 8 := fun l hl => by
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hl; rw [(home_sm W _ _).2]; rfl
theorem wd_in {c e : Nat} {x : W.E} {l : Loc} (hf : W.H.fp x = cword k c e) (hl : W.H.In x l) : ∃ o, o / 4 = e ∧ l = sm k c o := by
  unfold Exec.In at hl; rw [hf] at hl
  obtain ⟨j, h1, rfl⟩ := List.mem_map.1 hl
  exact ⟨4 * e + j, by have := List.mem_range.1 h1; omega, rfl⟩
theorem in_wd {c e o : Nat} {x : W.E} (hf : W.H.fp x = cword k c e) (ho : o / 4 = e) : W.H.In x (sm k c o) := by unfold Exec.In; rw [hf]; exact mem_wd.2 ⟨rfl, ho⟩

/-- The lanes of the first pass, one for each row and place of the block. -/
theorem lane_of (W : World k C) {x : Nat} (hx : x < 6 * k.rows) : ∃ u : Thread k, u.1.val = x / 120 ∧ wp u < 4 ∧ ln u < 30 ∧ item u = x := by
  have := W.set.rows_le
  obtain ⟨u, u1, u2, u3⟩ := thread W (x / 120) (x % 120 / 30) (x % 30) (by omega) (by omega) (by omega)
  exact ⟨u, u1, by omega, by omega, by unfold item; omega⟩

/-- **The lane of expert `e` reads how many rows and places of its block are the expert's.** -/
theorem own_count (Kn : Experts W) {x : Turn3} (hx : x ∈ turns3) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = x.ld) : (W.st t (i + 1)).regs x.rl = some (cell k C t.1 (x.of t)).card := by
  obtain ⟨hw, ht2, hln, hlo, hhi⟩ := lane_low hi (hp.mono (Nat.le_succ i)) hx (by rw [hpc]; simp)
  obtain ⟨v, pk, hrc, hreg⟩ := at_ld hx hi (hp.mono (Nat.le_succ i)) hpc
  obtain ⟨-, -, -, -, -, -, hd1, -, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11, hd12, -⟩ := turn_heads x hx
  obtain ⟨r, hrv⟩ := there hi (hp i (Nat.lt_succ_self i)) hrc
  have hct := W.set.cta t
  generalize he : x.of t = e at *
  generalize hc : t.1.val = c at *
  have tr : W.H.tcgen05 r = false := by simp [Exec.tcgen05, hrv]
  have rr : W.H.Reads r := by simp [Exec.Reads, Exec.acc?, hrv, Op.reads, Op.mapR]
  have rf_ : W.H.fp r = cword k c e := fp_cword hrv
  have pr : W.H.proxy r = .generic := proxy_own hrv (by simp)
  have nr : ¬W.H.Writes r := by simp [Exec.Writes, Exec.acc?, hrv, Op.writes, Op.mapR]
  obtain ⟨z, u0, iz, z1, z2, z3, z4, z5, z6⟩ := zeroed hrv tr (by omega) hln
  rw [hc] at z1 z5
  have zw : W.H.Writes z := by simp [Exec.Writes, Exec.acc?, z5, Op.writes, Op.mapR]
  have zf : W.H.fp z = cword k c e := fp_cword z5
  have zl : 153 + 3 * (e / 32) < 187 := by omega
  have ze : ∀ {x : W.E} {u : Thread k} {j : Nat} {b : Access Loc Empty .thread}, W.pc u j = 153 + 3 * (e / 32) → u.1.val = c → wp u = 0 → ln u = e % 32 → W.H.ev x = .own u (u, j) 0 (.acc b) → x = z := fun {x u j b} h1 h2 h3 h4 h5 => by
    obtain rfl := thr_ext (h2.trans z1.symm) (h3.trans z2.symm) (h4.trans z3.symm)
    obtain rfl := once_before z277 (by decide) (zero_once (e / 32) (by omega)) (by omega) (ev_len h5) (ev_len z5) h1 z4
    have hj := ev_len h5
    exact own_one (List.getElem?_eq_getElem hj) (by rw [(at_zero (by omega) hj (past_of h5) h1).2]; rfl) h5 z5
  have h319 : 319 < W.pc t i := by have := (by decide : ∀ x ∈ turns3, 319 < x.ld) x hx; omega
  -- an update of the first pass, and what stands around it
  have before : ∀ {a : W.E}, CountAdd W 312 c e a → W.H.Cause z a ∧ W.H.Cause a r ∧ a ≠ r ∧ a ≠ z := fun {a} ha => by
    obtain ⟨-, -, aw, -, ta, pa, -, -⟩ := ha.facts
    obtain ⟨u, j, w, k1, k2, k3, -, -, -, -, k7⟩ := ha
    obtain ⟨z', u', iz', y1, y2, y3, y4, y5, y6⟩ := zeroed k7 ta (by omega) hln
    obtain rfl := ze y4 (y1.trans k2) y2 y3 y5
    refine ⟨W.ha.base_cause y6 (proxy_own z5 (by simp)) pa (same_addr z5 k7), W.ha.base_cause (bar0_before k7 hrv ta tr (k2.trans hc.symm) k3 hw (by omega) (.inl ⟨by omega, h319⟩)) pa pr (same_addr k7 hrv), fun h => nr (h ▸ aw), fun h => ?_⟩
    rw [← h, k7] at z5
    cases z5
  -- whose write either reads
  have src : ∀ {y : W.E} {tx : Thread k} {ix jx : Nat} {op : Op Empty .thread}, W.H.ev y = .own tx (tx, ix) jx (.acc ⟨cword k c e, op⟩) → W.H.tcgen05 y = false → W.H.proxy y = .generic → W.H.fp y = cword k c e → wp tx < 4 → tx.1.val = c → W.H.Cause z y → z ≠ y →
      ((W.pc tx ix = 312) ∨ tx = t ∧ ix = i) → ∀ w l, W.H.rf w l y → w = z ∨ w ∈ countAdds W 312 c e := fun {y tx ix jx op} hy tx' px fx wx cx zx nzx hpx w l hrf => by
    obtain ⟨ww, -, wl, xl⟩ := W.ha.wf.rf_wf _ _ _ hrf
    obtain ⟨o, ho, rfl⟩ := wd_in fx xl
    have hzl : W.H.In z (sm k c o) := in_wd zf ho
    by_cases hiw : W.H.IsInit w
    · exact (W.ha.no_read_init hrf hiw zw hzl (not_init_own z5) nzx zx).elim
    have hpx' : W.pc tx ix < 437 ∧ (W.pc tx ix < 319 ∨ 319 < W.pc tx ix) := by
      rcases hpx with h | ⟨rfl, rfl⟩
      · rw [h]; decide
      · have : x.ld ≠ 319 := (by decide : ∀ x ∈ turns3, x.ld ≠ 319) x hx
        omega
    have no : W.H.Cause y w → False := W.ha.not_cause_rf hrf
    rcases count_write Kn wl hiw ww (by omega) with h | h | h | h | h <;> rw [ho] at *
    · obtain ⟨u, j, h1, h2, h3, h4, h5⟩ := h
      exact .inl (ze h1 h2 h3 h4 h5)
    · exact .inr (mem_adds.2 h)
    · exfalso
      obtain ⟨y', hy', u, j, n, h1, h2, h3, h5⟩ := h
      have tw : W.H.tcgen05 w = false := by simp [Exec.tcgen05, h5]
      have hj := ev_len h5
      obtain ⟨g1, g2, -, g3, g4⟩ := lane_low hj (past_of h5) hy' (by rw [h1]; simp)
      refine no (W.ha.base_cause ?_ px (proxy_own h5 (by simp)) (same_addr hy h5))
      rcases hpx with h | ⟨rfl, rfl⟩
      · have : 319 < y'.st := (by decide : ∀ x ∈ turns3, 319 < x.st) y' hy'
        exact bar0_before hy h5 tx' tw (cx.trans h2.symm) wx g1 (by omega) (.inl (by omega))
      · obtain ⟨rfl, h6⟩ := turn_ext hy' hx g2 ht2 (h3.trans he.symm)
        obtain rfl : u = tx := Prod.ext (Fin.ext (h2.trans hc.symm)) (Fin.ext h6)
        obtain ⟨m1, m2, m3, -⟩ := (W.way u).at_ (q := y'.ld) hj.le h1 (by unfold len; omega) (by rw [(turn_heads y' hy').2.2.2.2.1]; omega) (by omega)
        have := only_once (turn_once y' hy').1 (by omega) m3 hi m2 hpc
        exact path hy h5 (.inl (by omega)) tx' tw
    · exfalso
      have f := h.facts
      obtain ⟨u, j, n, h1, h2, h3, -, -, -, -, h7⟩ := h
      refine no (W.ha.base_cause (bar0_before hy h7 tx' f.2.2.2.2.1 (cx.trans h2.symm) wx h3 (by omega) ?_) px f.2.2.2.2.2.1 (same_addr hy h7))
      rcases hpx'.2 with h | h
      · exact .inl ⟨h, by omega⟩
      · exact .inr ⟨h, by omega, by omega⟩
    · exact (no (h hy tx' px wx (by omega) cx)).elim
  have T : W.H.Summed (cword k c e) (fun _ w => w = z) (countAdds W 312 c e) 0 fun _ => 1 :=
    { ne := wd_ne
      bits := wd_bits W
      base := fun _ _ w hw a ha hco => by
        subst hw
        have ha := mem_adds.1 ha
        obtain ⟨-, -, aw, af, -⟩ := ha.facts
        obtain ⟨b1, -, -, b4⟩ := before ha
        exact W.ha.co_cycle hco (W.ha.co_of_cause zw aw ⟨sm k c (4 * e), in_wd zf (by omega), in_wd af (by omega)⟩ (Ne.symm b4) b1)
      start := fun x hx hf hs => by
        have hz : W.H.wv z = .num 0 := by simp [Exec.wv, z5, Exec.acc?, Op.mapR]
        rw [W.ha.rv_eq hx (w := z) (fun l hl => by obtain ⟨w, hw⟩ := W.ha.wf.rf_total x l hx hl; rw [← hs w l hw]; exact hw) (zf.trans hf.symm) (.inr ⟨0, 8, hz, by rw [hf]; exact wd_bits W, Nat.two_pow_pos _⟩), hz, Nat.zero_mod]
      rmw := fun a ha => ⟨(mem_adds.1 ha).facts.2.1, (mem_adds.1 ha).facts.2.2.1, (mem_adds.1 ha).facts.2.2.2.1⟩
      step := fun a ha => (mem_adds.1 ha).facts.2.2.2.2.2.2.2
      atomic := fun a ha b hb => (mem_adds.1 ha).atomic (mem_adds.1 hb)
      src := fun a ha => by
        have ha := mem_adds.1 ha
        obtain ⟨-, -, -, af, ta, pa, -, -⟩ := ha.facts
        obtain ⟨b1, -, -, b4⟩ := before ha
        obtain ⟨u, j, w, k1, k2, k3, -, -, -, -, k7⟩ := ha
        exact src k7 ta pa af k3 k2 b1 (Ne.symm b4) (.inl k1) }
  have hzr : z ≠ r := fun h => nr (h ▸ zw)
  have R := T.after W.ha rr rf_ (src hrv tr pr rf_ hw hc (W.ha.base_cause z6 (proxy_own z5 (by simp)) pr (same_addr z5 hrv)) hzr (.inr ⟨rfl, rfl⟩)) fun a ha w l hrf hco => by
    have ha := mem_adds.1 ha
    obtain ⟨-, -, aw, af, -⟩ := ha.facts
    obtain ⟨-, b2, b3, -⟩ := before ha
    have hl := (W.ha.wf.rf_wf _ _ _ hrf).2.2.2
    by_cases haw : a = w
    · subst haw; exact W.ha.wf.co_irrefl _ hco
    · exact W.ha.co_cycle hco (W.ha.co_of_cause_rf hrf aw (by unfold Exec.In at hl ⊢; rw [af, ← rf_]; exact hl) haw b3 b2)
  -- as many updates as rows and places
  have hcard : (countAdds W 312 c e).card = (cell k C c e).card := by
    refine Finset.card_nbij (itemOf W) (fun a ha => adds_cell (mem_adds.1 ha)) (fun a ha b hb h => adds_item Kn (.inl rfl) (mem_adds.1 (Finset.mem_coe.1 ha)) (mem_adds.1 (Finset.mem_coe.1 hb)) h) fun y hy => ?_
    obtain ⟨x1, x2, x3⟩ := mem_cell.1 (Finset.mem_coe.1 hy)
    obtain ⟨u, u1, u2, u3, u4⟩ := lane_of W x1
    rw [x2] at u1
    have mem : ∀ {v : Thread k}, wp v < 4 → wp v ∈ barW (0 : Fin 16).val := fun {v} h => by change wp v ∈ [0, 1, 2, 3]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    have c1 := bar0_num hi (by omega)
    rw [ite_eq_right (by omega), ite_eq_left (by omega)] at c1
    obtain ⟨iu, f1, f2, f3, f4⟩ := bar_all (b := 0) (n := 0) hrv (u1.trans hc.symm) (mem u2) (mem hw) (by change 0 < cntL (barLs 0) _ _; omega)
    have g319 : W.pc u iu = 319 := bar0_first f1 f3 f4
    obtain ⟨a, a1, a2⟩ := count_done Kn f1 f2 g319 u2 u3 (by rw [u4]; exact x1) (by rw [u4, x3]; exact hln)
    rw [u1, u4, x3] at a1
    exact ⟨a, Finset.mem_coe.2 (mem_adds.2 a1), a2.trans u4⟩
  rw [Finset.sum_const, smul_eq_mul, Nat.mul_one, Nat.zero_add, hcard, wd_length] at R
  have hv : v = .num ((cell k C c e).card % 2 ^ (8 * 4)) := by rw [← R]; simp [Exec.rv, Exec.acc?, hrv, Op.rv?, Op.mapR]
  have hle := cell_card (k := k) (C := C) (c := c) (e := e)
  rw [hreg, hv]
  refine congrArg some ?_
  simp only [Val.loaded]
  omega
end World
end Lachesis.MegaMoeEightGpus
