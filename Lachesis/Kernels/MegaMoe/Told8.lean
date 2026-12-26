import Kernels.MegaMoe.Told7

/-! # A block's count, as its lane reads it -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
theorem wd_in {c e : Nat} {x : W.E} {l : Loc} (hf : W.H.fp x = cword c e) (hl : W.H.In x l) : ∃ o, o / 4 = e ∧ l = sm c o := by
  unfold Exec.In at hl; rw [hf] at hl
  obtain ⟨j, h1, rfl⟩ := List.mem_map.1 hl
  exact ⟨4 * e + j, by have := List.mem_range.1 h1; omega, rfl⟩

/-- **The lane of expert `e` reads how many rows of its block are the expert's.** -/
theorem own_count {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = 287) : wp t = 0 ∧ ln t < 16 ∧ (W.st t (i + 1)).regs 203 = some (cellRows C (rows k) t.1 (ln t)).card := by
  obtain ⟨hw, hln, v, pk, hrc, hreg⟩ := at287 hi (hp.mono (Nat.le_succ i)) hpc
  refine ⟨hw, hln, ?_⟩
  have hr := List.getElem?_eq_getElem hi
  obtain ⟨r, hrv⟩ := hp i (Nat.lt_succ_self i) ((own_of hr).2 (by rw [hrc]; rfl) : ownAt W.runs t i 0 0 = some _)
  have hct := W.set.cta t
  generalize he : ln t = e at *
  generalize hc : t.1.val = c at *
  have tr : W.H.tcgen05 r = false := by simp [Exec.tcgen05, hrv]
  have rr : W.H.Reads r := by simp [Exec.Reads, Exec.acc?, hrv, Op.reads, Op.mapR]
  have rf_ : W.H.fp r = cword c e := by simp only [Exec.fp, hrv, Ev.fp]
  have pr : W.H.proxy r = .generic := proxy_own hrv (by simp)
  have nr : ¬W.H.Writes r := by simp [Exec.Writes, Exec.acc?, hrv, Op.writes, Op.mapR]
  obtain ⟨z, u0, iz, z1, z2, z3, z4, z5, z6⟩ := zeroed hrv tr (by omega) hln
  rw [hc] at z1 z5
  have zw : W.H.Writes z := by simp [Exec.Writes, Exec.acc?, z5, Op.writes, Op.mapR]
  have zf : W.H.fp z = cword c e := by simp only [Exec.fp, z5, Ev.fp]
  have ze : ∀ {x : W.E} {u : Thread k} {j : Nat} {b : Access Loc Empty .thread}, W.pc u j = 153 → u.1.val = c → wp u = 0 → ln u = e → W.H.ev x = .own u (u, j) 0 (.acc b) → x = z := fun {x u j b} h1 h2 h3 h4 h5 => by
    obtain rfl := thr_ext (h2.trans z1.symm) (h3.trans z2.symm) (h4.trans z3.symm)
    obtain rfl := only_once once287.2 (ev_len h5) (ev_len z5) h1 z4
    have hj := ev_len h5
    exact own_one (List.getElem?_eq_getElem hj) (by rw [(at153 hj (past_of h5) h1).2.2]; rfl) h5 z5
  -- an update of the first pass, and what stands around it
  have before : ∀ {a : W.E}, CountAdd W 273 c e a → W.H.Cause z a ∧ W.H.Cause a r ∧ a ≠ r ∧ a ≠ z := fun {a} ha => by
    obtain ⟨-, -, aw, -, ta, pa, -, -⟩ := ha.facts
    obtain ⟨u, j, w, k1, k2, k3, k4, k5, k6, k7⟩ := ha
    obtain ⟨z', u', iz', y1, y2, y3, y4, y5, y6⟩ := zeroed k7 ta (by omega) hln
    obtain rfl := ze y4 (y1.trans k2) y2 y3 y5
    refine ⟨W.ha.base_cause y6 (proxy_own z5 (by simp)) pa, W.ha.base_cause (bar0_before k7 hrv ta tr (k2.trans hc.symm) k3 (by omega) (by omega) (.inl (by omega))) pa pr, fun h => nr (h ▸ aw), fun h => ?_⟩
    rw [← h, k7] at z5
    have := (Event.own.inj z5).2.1
    have h9 : j = iz := congrArg Prod.snd this
    have h8 : u = u0 := (Event.own.inj z5).1
    subst h8 h9
    omega
  -- whose write either reads
  have src : ∀ {x : W.E} {tx : Thread k} {ix jx : Nat} {yx : Ev Loc}, W.H.ev x = .own tx (tx, ix) jx yx → W.H.tcgen05 x = false → W.H.proxy x = .generic → W.H.fp x = cword c e → wp tx < 4 → tx.1.val = c → W.H.Cause z x → z ≠ x →
      ((W.pc tx ix = 273) ∨ tx = t ∧ ix = i) → ∀ w l, W.H.rf w l x → w = z ∨ w ∈ countAdds W 273 c e := fun {x tx ix jx yx} hx tx' px fx wx cx zx nzx hpx w l hrf => by
    obtain ⟨ww, -, wl, xl⟩ := W.ha.wf.rf_wf _ _ _ hrf
    obtain ⟨o, ho, rfl⟩ := wd_in fx xl
    have hzl : W.H.In z (sm c o) := by unfold Exec.In; rw [zf]; exact mem_wd.2 ⟨rfl, ho⟩
    by_cases hiw : W.H.IsInit w
    · exact (W.ha.no_read_init hrf hiw zw hzl (not_init_own z5) nzx zx).elim
    have hpx' : W.pc tx ix < 293 ∧ W.pc tx ix ∉ [280] ∧ (W.pc tx ix < 280 ∨ 280 < W.pc tx ix) := by
      rcases hpx with h | ⟨rfl, rfl⟩
      · rw [h]; decide
      · rw [hpc]; decide
    have no : W.H.Cause x w → False := W.ha.not_cause_rf hrf
    rcases count_write wl hiw ww (by omega) with h | h | h | h | h <;> rw [ho] at *
    · obtain ⟨u, j, h1, h2, h3, h4, h5⟩ := h
      exact .inl (ze h1 h2 h3 h4 h5)
    · exact .inr (mem_adds.2 h)
    · exfalso
      obtain ⟨u, j, n, h1, h2, h3, h4, h5⟩ := h
      have tw : W.H.tcgen05 w = false := by simp [Exec.tcgen05, h5]
      refine no (W.ha.base_cause ?_ px (proxy_own h5 (by simp)))
      rcases hpx with h | ⟨rfl, rfl⟩
      · exact bar0_before hx h5 tx' tw (cx.trans h2.symm) wx (by omega) (by omega) (.inl (by omega))
      · obtain rfl := thr_ext (h2.trans hc.symm) (h3.trans hw.symm) (h4.trans he.symm)
        have hj := ev_len h5
        obtain ⟨m1, m2, m3, -⟩ := (W.way u).at_ (q := 287) hj.le h1 (by decide) (by decide +kernel) (by decide)
        have := only_once once287.1 m3 hi m2 hpc
        exact path hx h5 (.inl (by omega)) tx' tw
    · exfalso
      have f := h.facts
      obtain ⟨u, j, n, h1, h2, h3, h4, h5, h6, h7⟩ := h
      refine no (W.ha.base_cause (bar0_before hx h7 tx' f.2.2.2.2.1 (cx.trans h2.symm) wx h3 (by omega) ?_) px f.2.2.2.2.2.1)
      rcases hpx'.2.2 with h | h
      · exact .inl ⟨h, by omega⟩
      · exact .inr ⟨h, by omega, by omega⟩
    · exact (no (h hx tx' px wx (by omega) cx)).elim
  have T : W.H.Tally (cword c e) (· = z) (countAdds W 273 c e) 0 fun _ => 1 :=
    { ne := wd_ne
      bits := wd_bits W
      base := fun w hw a ha hco => by
        subst hw
        have ha := mem_adds.1 ha
        obtain ⟨-, -, aw, af, -⟩ := ha.facts
        obtain ⟨b1, -, -, b4⟩ := before ha
        exact W.ha.co_cycle hco (W.ha.co_of_cause zw aw ⟨sm c (4 * e), by unfold Exec.In; rw [zf]; exact mem_wd.2 ⟨rfl, by omega⟩, by unfold Exec.In; rw [af]; exact mem_wd.2 ⟨rfl, by omega⟩⟩ (Ne.symm b4) b1)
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
        obtain ⟨u, j, w, k1, k2, k3, k4, k5, k6, k7⟩ := ha
        exact src k7 ta pa af k3 k2 b1 (Ne.symm b4) (.inl k1) }
  have hzr : z ≠ r := fun h => nr (h ▸ zw)
  have R := T.after W.ha rr rf_ (src hrv tr pr rf_ (by omega) hc (W.ha.base_cause z6 (proxy_own z5 (by simp)) pr) hzr (.inr ⟨rfl, rfl⟩)) fun a ha w l hrf hco => by
    have ha := mem_adds.1 ha
    obtain ⟨-, -, aw, af, -⟩ := ha.facts
    obtain ⟨-, b2, b3, -⟩ := before ha
    have hl := (W.ha.wf.rf_wf _ _ _ hrf).2.2.2
    by_cases haw : a = w
    · subst haw; exact W.ha.wf.co_irrefl _ hco
    · exact W.ha.co_cycle hco (W.ha.co_of_cause_rf hrf aw (by unfold Exec.In at hl ⊢; rw [af, ← rf_]; exact hl) haw b3 b2)
  -- as many updates as rows
  have hcard : (countAdds W 273 c e).card = (cellRows C (rows k) c e).card := by
    refine Finset.card_nbij (rowOf W) (fun a ha => ?_) (fun a ha b hb h => adds_row (.inl rfl) (mem_adds.1 (Finset.mem_coe.1 ha)) (mem_adds.1 (Finset.mem_coe.1 hb)) h) fun x hx => ?_
    · obtain ⟨u, j, w, k1, k2, k3, k4, k5, k6, k7⟩ := mem_adds.1 ha
      unfold rowOf; rw [k7]
      refine mem_rowsAt.2 ⟨k4, ?_, k5⟩
      change row u / 128 = c
      have := row_def u; have := ln_lt u; omega
    · obtain ⟨x1, x2, x3⟩ := mem_rowsAt.1 (Finset.mem_coe.1 hx)
      obtain ⟨u, u1, u2, u3⟩ := thread W c (x % 128 / 32) (x % 32) hct (by omega) (by omega)
      have hrow : row u = x := by rw [row_def]; omega
      have h0 : (0 : Fin 16).val = 0 := rfl
      have mem : ∀ {v : Thread k}, wp v < 4 → wp v ∈ barW (0 : Fin 16).val := fun {v} h => by change wp v ∈ [0, 1, 2, 3]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      have c1 : (cntL (barLs 0) (W.st t) i : Int) = 1 := lap_at ct0 (by decide) hi (by rw [hpc]; rfl)
      obtain ⟨i', g1, w0, v0, a0, q, g2, g3, g4⟩ := bar_back (b := 0) (n := 0) hrv (mem (by omega)) (by change cntL (barLs 0) _ _ = _; omega)
      obtain ⟨iu, v', a, f1, f2, f3, f4, -⟩ := bar_heard g4 (j := 0) (by decide) (u := u) (by rw [u1, hc]) (mem (by omega))
      have f3 : W.pc u iu ∈ barLs 0 := f3
      have f4 : cntL (barLs 0) (W.st u) iu = 0 := f4
      have h280 : W.pc u iu = 280 := by
        rcases bar0_far _ f3 with h | h | h
        · exact h
        · have c2 : (cntL (barLs 0) (W.st u) iu : Int) = 1 := lap_at ct0 (by decide) f1 (by rw [h]; rfl)
          omega
        · exfalso
          have c2 : (cnt (W.st u) 280 iu : Int) = 1 := by
            have := (W.way u).pot late280 f1.le (a := 1) ((W.way u).pc_lt f1) (by
              have f3 : W.pc u iu ∈ [280, 310, 867, 1127, 1141, 1159, 1168] := f3
              simp only [List.mem_cons, List.not_mem_nil, or_false] at f3
              rcases f3 with h | h | h | h | h | h | h <;> rw [show (W.st u iu).pc = _ from h] <;> first | rfl | omega)
            simpa [weigh] using this
          have := cnt_le_cntL (L := barLs 0) (K := 280) (st := W.st u) (by decide) iu
          omega
      obtain ⟨a, a1, a2⟩ := count_done f1 f2 h280 (by omega) (by rw [hrow]; exact x1) (by rw [hrow, x3]; exact hln)
      rw [u1, hrow, x3] at a1
      exact ⟨a, Finset.mem_coe.2 (mem_adds.2 a1), a2.trans hrow⟩
  rw [Finset.sum_const, smul_eq_mul, Nat.mul_one, Nat.zero_add, hcard, wd_length] at R
  have hv : v = .num ((cellRows C (rows k) c e).card % 2 ^ (8 * 4)) := by rw [← R]; simp [Exec.rv, Exec.acc?, hrv, Op.rv?, Op.mapR]
  have hle := rowsAt_card (C := C) (n := rows k) (c := c) (e := e)
  rw [hreg, hv]
  refine congrArg some ?_
  simp only [Val.loaded]
  omega
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.own_count
