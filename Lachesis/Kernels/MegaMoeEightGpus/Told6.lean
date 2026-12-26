import Kernels.MegaMoeEightGpus.Told5
import Kernels.MegaMoeEightGpus.ToldLow

/-! # The uses of a block's counts, event by event -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- The rows and places that block `c` counts for expert `e`. -/
def cell (k : Job) (C : Calls) (c e : Nat) : Finset Nat := (Finset.range (6 * k.rows)).filter fun x => x / 120 = c ∧ expertAt k C x = e
theorem mem_cell {c e x : Nat} : x ∈ cell k C c e ↔ x < 6 * k.rows ∧ x / 120 = c ∧ expertAt k C x = e := by unfold cell; rw [Finset.mem_filter, Finset.mem_range]
theorem cell_card {c e : Nat} : (cell k C c e).card ≤ 120 := by
  have : cell k C c e ⊆ (Finset.range 120).image (120 * c + ·) := fun r hr => by
    obtain ⟨-, h, -⟩ := mem_cell.1 hr
    exact Finset.mem_image.2 ⟨r % 120, Finset.mem_range.2 (Nat.mod_lt _ (by decide)), by omega⟩
  exact (Finset.card_le_card this).trans (Finset.card_image_le.trans (Finset.card_range _).le)
theorem add_one (n : Nat) : (Upd.atom (.alu (.add 32)) [1] 4).eval (.num n) = some (.num ((n + 1) % 2 ^ (8 * 4))) := by
  change some (Val.num ((n % 2 ^ 32 + 1) % 2 ^ 32 % 2 ^ 32)) = _
  congr 2; omega
/-- The round in which a block speaks for expert `e`, and the thread that does. -/
theorem turn_for {e : Nat} (he : e < 384) : ∃ x ∈ turns3, x.K = e / 128 := by
  have : e / 128 = 0 ∨ e / 128 = 1 ∨ e / 128 = 2 := by omega
  rcases this with h | h | h <;> rw [h]
  exacts [⟨_, .head _, rfl⟩, ⟨_, .tail _ (.head _), rfl⟩, ⟨_, .tail _ (.tail _ (.head _)), rfl⟩]
theorem turn_inj {x y : Turn3} (hx : x ∈ turns3) (hy : y ∈ turns3) (h : x.K = y.K) : x = y := by
  simp only [turns3, List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> first | rfl | cases h
theorem turn_ext {x y : Turn3} (hx : x ∈ turns3) (hy : y ∈ turns3) {t u : Thread k} (ht : t.2.val < 128) (hu : u.2.val < 128) (h : x.of t = y.of u) : x = y ∧ t.2.val = u.2.val := by
  unfold Turn3.of at h
  exact ⟨turn_inj hx hy (by omega), by omega⟩

namespace World
theorem cnt_le_cntL {L : List Nat} {K : Nat} {st : Nat → State} (hK : K ∈ L) : ∀ i, cnt st K i ≤ cntL L st i
  | 0 => Nat.le_refl 0
  | i + 1 => by
    have := cnt_le_cntL (st := st) hK i
    simp only [cnt, cntL]
    by_cases h : (st i).pc = K
    · rw [ite_eq_left h, ite_eq_left (by rw [h]; exact hK)]; omega
    · rw [ite_eq_right h]; omega
/-- How often a lane of the count has been at barrier 0. -/
theorem bar0_num {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (h : W.pc t i < 531) : cntL (barLs 0) (W.st t) i = if W.pc t i < 320 then 0 else if W.pc t i < 441 then 1 else 2 := by
  have h1 : (cntL (barLs 0) (W.st t) i : Int) = if W.pc t i < 320 then 0 else if W.pc t i < 441 then 1 else 2 := by
    rw [lap_weigh (by decide)]
    refine (W.way t).pot ct0 hi.le (by change W.pc t i < _; unfold tlen; omega) ?_
    change tab _ (W.pc t i) = _
    have rng : ∀ {a b p : Nat}, (Nat.ble a p && Nat.blt p b) = decide (a ≤ p ∧ p < b) := fun {a b p} => by rw [ble_dec, blt_dec]; simp
    simp only [tab, rng]
    by_cases h4 : W.pc t i < 320
    · simp [h4]
    · by_cases h5 : W.pc t i < 441
      · simp [h4, h5, show 320 ≤ W.pc t i by omega]
      · simp [h4, h5, h, show 441 ≤ W.pc t i by omega]
  exact_mod_cast h1
/-- **Barrier 0**: what a lane of the count does before its first or its second meeting there is before what comes behind that. -/
theorem bar0_before {x y : W.E} {t u : Thread k} {i j i' j' : Nat} {a b : Ev Loc} (hx : W.H.ev x = .own t (t, i) i' a) (hy : W.H.ev y = .own u (u, j) j' b) (h1 : W.H.tcgen05 x = false) (h2 : W.H.tcgen05 y = false) (hc : t.1.val = u.1.val) (ht : wp t < 4) (hu : wp u < 4) (hl : W.pc u j < 531)
    (h : (W.pc t i < 319 ∧ 319 < W.pc u j) ∨ 319 < W.pc t i ∧ W.pc t i < 440 ∧ 440 < W.pc u j) : W.H.BasePath x y := by
  have mem : ∀ {v : Thread k}, wp v < 4 → wp v ∈ barW (0 : Fin 16).val := fun {v} h => by change wp v ∈ [0, 1, 2, 3]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have v1 := bar0_num (ev_len hx) (by omega)
  have v2 := bar0_num (ev_len hy) hl
  refine bar_cross (b := 0) hx hy hc (mem ht) (mem hu) (fun hm => ?_) ?_ h1 h2
  · have := bar0_far _ hm; omega
  · change cntL (barLs 0) _ _ < cntL (barLs 0) _ _
    rw [v1, v2]
    rcases h with h | h
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]; split <;> omega
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega

/-- A thread's first meeting at barrier 0 is at line 319, if it is of the count's. -/
theorem bar0_first {u : Thread k} {i : Nat} (hi : i < (W.runs u).length) (h : W.pc u i ∈ barLs 0) (h0 : cntL (barLs 0) (W.st u) i = 0) : W.pc u i = 319 := by
  rcases bar0_far _ h with h1 | h1 | h1
  · exact h1
  · have := bar0_num hi (by omega)
    rw [h1, h0] at this; exact absurd this (by decide)
  · exfalso
    have := (W.way u).dom late0 hi.le (i := i) (by
      change within _ (W.pc u i) = true
      have h : W.pc u i ∈ [319, 440, 851, 1044, 1054, 1076, 1086] := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h | h | h <;> rw [h] <;> first | rfl | omega) (by
      change W.pc u i < _
      have h : W.pc u i ∈ [319, 440, 851, 1044, 1054, 1076, 1086] := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h; unfold tlen; omega)
    have h2 := cnt_le_cntL (L := barLs 0) (K := 319) (st := W.st u) (by decide) i
    omega

/-- **A count is 0 before any lane is past the opening**, by its one store there. -/
theorem zeroed {x : W.E} {t : Thread k} {i j e : Nat} {y : Ev Loc} (hx : W.H.ev x = .own t (t, i) j y) (htc : W.H.tcgen05 x = false) (h : 279 ≤ W.pc t i ∧ W.pc t i < 6503) (he : e < 384) :
    ∃ (z : W.E) (u : Thread k) (iz : Nat), u.1.val = t.1.val ∧ wp u = 0 ∧ ln u = e % 32 ∧ W.pc u iz = 153 + 3 * (e / 32) ∧ W.H.ev z = .own u (u, iz) 0 (.acc ⟨cword k t.1 e, .write .weak 0⟩) ∧ W.H.BasePath z x := by
  obtain ⟨u, h1, h2, h3⟩ := thread W t.1 0 (e % 32) (W.set.cta t) (by decide) (by omega)
  obtain ⟨a, b, iu, it, v, v', h4, h5, h6, h7, h8, -, h9⟩ := dawned hx h (u := u) (by rw [h1])
  have hpa := past_of h7
  have hiu := ev_len h7
  obtain ⟨m, rfl⟩ : ∃ m, iu = m + 1 := by
    cases iu with
    | zero =>
      have := (W.way u).pc0.symm.trans h5
      rcases (W.set.text u).cases with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at this <;> exact absurd this (by decide)
    | succ m => exact ⟨m, rfl⟩
  have hm : m < (W.runs u).length := by omega
  obtain ⟨a1, a2, a3, a4, a5⟩ := edges277
  have hpr := came_from W hm h5 (by decide) (by decide) a4
  have hbd : ∀ p ∈ predT 277, 24 ≤ p ∧ p < 6503 := by rw [a1]; decide
  have h187 : W.pc u m = 187 := by
    by_contra hc
    have hb := hbd _ hpr
    have hrole := role hm (hpa.mono (Nat.le_succ m)) hb
    have hr : (roleAt (W.pc u m) % 4).testBit (2 * wp u + rk u) = true := by
      have := rk_lt u
      rw [show (4 : Nat) = 2 ^ 2 by rfl, Nat.testBit_mod_two_pow, hrole]; simp; omega
    have h10 := hpr
    rw [a1] at h10
    have h11 : W.pc u m ∈ [126, 137, 142, 147, 276] ∨ W.pc u m ∈ [149, 155, 158, 161, 164, 167, 170, 173, 176, 179, 182, 185] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h10 ⊢; tauto
    rcases h11 with h11 | h11
    · rw [a2 _ hpr h11, Nat.zero_testBit] at hr; cases hr
    · have h12 := a3 _ h11
      split at h12
      swap
      · cases h12
      rename_i r hl
      obtain ⟨tm, h13, h14⟩ := (Option.any_eq_true _ _).1 h12
      obtain ⟨σ, h15, -⟩ := tried hm (hpa.mono (Nat.le_succ m)) hb h14
      rw [Nat.beq_eq] at h15
      refine (took_br hm rfl hl h13).1 ?_ h15
      rw [h5]; simp only [List.mem_cons, List.not_mem_nil, or_false] at h11; omega
  have hq : 153 + 3 * (e / 32) < 187 := by omega
  obtain ⟨m1, m2, m3, -⟩ := (W.way u).at_ (q := 153 + 3 * (e / 32)) hm.le h187 (by decide) (by rw [a5]; omega) hq
  have hlt : m - (187 - (153 + 3 * (e / 32))) < m + 1 := by omega
  have hrc := (at_zero (by omega) m3 (hpa.mono hlt.le) m2).2
  rw [h1, h3, show e % 32 + 32 * (e / 32) = e by omega] at hrc
  obtain ⟨z, hz⟩ := there m3 (hpa _ hlt) hrc
  have cz : W.H.tcgen05 z = false := by simp [Exec.tcgen05, hz]
  have ca : W.H.tcgen05 a = false := by simp [Exec.tcgen05, h7]
  have cb : W.H.tcgen05 b = false := by simp [Exec.tcgen05, h8]
  exact ⟨z, u, _, h1, h2, h3, m2, hz, ((path hz h7 (.inl hlt) cz ca).trans h9).trans (path h8 hx (.inl h4) cb htc)⟩

/-- An update of the first pass (`p = 312`) or the second (460), of expert `e`'s count in block `c`. -/
def CountAdd (W : World k C) (p c e : Nat) (a : W.E) : Prop := ∃ (u : Thread k) (j : Nat) (v : Val), W.pc u j = p ∧ u.1.val = c ∧ wp u < 4 ∧ ln u < 30 ∧ item u < 6 * k.rows ∧ expertAt k C (item u) = e ∧ e < 384 ∧
  W.H.ev a = .own u (u, j) 0 (.acc ⟨cword k c e, .rmw (.strong (.relaxed, .relaxed) .cta) (.atom (.alu (.add 32)) [1] 4) (some .ret) v⟩)

theorem in_cword {w : W.E} {t : Thread k} {r : k.Th × Nat} {j c c' e o : Nat} {op : Op Empty .thread} (h : W.H.ev w = .own t r j (.acc ⟨cword k c' e, op⟩)) (hl : W.H.In w (sm k c o)) : c = c' ∧ e = o / 4 := by
  unfold Exec.In at hl
  rw [fp_cword h] at hl
  obtain ⟨h1, h2⟩ := mem_wd.1 hl
  exact ⟨h1, h2.symm⟩

/-- A block's counts have one address. -/
theorem cword_address {w : W.E} {t : Thread k} {r : k.Th × Nat} {j c e : Nat} {op : Op Empty .thread} (h : W.H.ev w = .own t r j (.acc ⟨cword k c e, op⟩)) : W.H.address w = some 0 := by
  unfold Exec.address; rw [h]
  change k.S.host.address (cword k c e) = some 0
  unfold cword
  rw [List.range_succ_eq_map, List.map_cons, sm_def]; exact Launches.address_own (by intro _ _ h; cases h) _
/-- **Who writes a count**, event by event. -/
theorem count_write (Kn : Experts W) {w : W.E} {c o : Nat} (hl : W.H.In w (sm k c o)) (hi : ¬W.H.IsInit w) (hw : W.H.Writes w) (h2 : o < 1536) :
    (∃ (u : Thread k) (j : Nat), W.pc u j = 153 + 3 * (o / 4 / 32) ∧ u.1.val = c ∧ wp u = 0 ∧ ln u = o / 4 % 32 ∧ W.H.ev w = .own u (u, j) 0 (.acc ⟨cword k c (o / 4), .write .weak 0⟩)) ∨
    CountAdd W 312 c (o / 4) w ∨
    (∃ x ∈ turns3, ∃ (u : Thread k) (j n : Nat), W.pc u j = x.st ∧ u.1.val = c ∧ x.of u = o / 4 ∧ W.H.ev w = .own u (u, j) 0 (.acc ⟨cword k c (o / 4), .write .weak n⟩)) ∨
    CountAdd W 460 c (o / 4) w ∨
    ∀ {x : W.E} {t : Thread k} {i j : Nat} {op : Op Empty .thread}, W.H.ev x = .own t (t, i) j (.acc ⟨cword k c (o / 4), op⟩) → W.H.tcgen05 x = false → W.H.proxy x = .generic → wp t < 4 → W.pc t i < 530 → t.1.val = c → W.H.Cause x w := by
  obtain ⟨u, j, hj, hp, h1, hof⟩ := low_write hl hi hw h2
  rcases h1 with h1 | h1
  swap
  · refine .inr (.inr (.inr (.inr fun {x t i j' op} hx htc hpx hw4 hpc hc => ?_)))
    exact (late_after hx htc hpx hw4 hpc hl h2 hw hj hp hof h1 (cword_address hx)).2 hc
  have h1 : (∃ m < 12, W.pc u j = 153 + 3 * m) ∨ W.pc u j = 312 ∨ (∃ x ∈ turns3, W.pc u j = x.st) ∨ W.pc u j = 460 := by
    simp only [cntUse, List.mem_cons, List.not_mem_nil, or_false] at h1
    by_cases h3 : W.pc u j < 187
    · exact .inl ⟨(W.pc u j - 153) / 3, by omega, by omega⟩
    · have : W.pc u j = 312 ∨ W.pc u j = 333 ∨ W.pc u j = 369 ∨ W.pc u j = 406 ∨ W.pc u j = 460 ∨ W.pc u j = 327 ∨ W.pc u j = 365 ∨ W.pc u j = 402 := by omega
      rcases this with h | h | h | h | h | h
      exacts [.inr (.inl h), .inr (.inr (.inl ⟨_, .head _, h⟩)), .inr (.inr (.inl ⟨_, .tail _ (.head _), h⟩)), .inr (.inr (.inl ⟨_, .tail _ (.tail _ (.head _)), h⟩)), .inr (.inr (.inr h)), (by
        exfalso
        obtain ⟨x, hx, h⟩ : ∃ x ∈ turns3, W.pc u j = x.ld := by
          rcases h with h | h | h
          exacts [⟨_, .head _, h⟩, ⟨_, .tail _ (.head _), h⟩, ⟨_, .tail _ (.tail _ (.head _)), h⟩]
        obtain ⟨v, pk, h5, -⟩ := at_ld hx hj hp h
        have h6 := own_event hj hof h5
        simp [Exec.Writes, Exec.acc?, h6, Op.writes, Op.mapR] at hw)]
  rcases h1 with ⟨m, hm, h⟩ | h | ⟨x, hx, h⟩ | h
  · obtain ⟨a1, a3⟩ := at_zero hm hj hp h
    have a4 := own_event hj hof a3
    obtain ⟨rfl, a5⟩ := in_cword a4 hl
    have := ln_lt u
    exact .inl ⟨u, j, by rw [h]; omega, rfl, a1, by omega, by rw [← a5]; exact a4⟩
  · obtain ⟨a1, a2, a3, a6, v, a4⟩ := count_at Kn hj hp (.inl h)
    have a4 := own_event hj hof a4
    obtain ⟨rfl, a5⟩ := in_cword a4 hl
    exact .inr (.inl ⟨u, j, v, h, rfl, a1, a2, a3, a5, by rw [← a5]; exact a6, by rw [← a5]; exact a4⟩)
  · have a4 := own_event hj hof (at_st hx hj hp h)
    obtain ⟨rfl, a5⟩ := in_cword a4 hl
    exact .inr (.inr (.inl ⟨x, hx, u, j, _, h, rfl, a5, by rw [← a5]; exact a4⟩))
  · obtain ⟨a1, a2, a3, a6, v, a4⟩ := count_at Kn hj hp (.inr h)
    have a4 := own_event hj hof a4
    obtain ⟨rfl, a5⟩ := in_cword a4 hl
    exact .inr (.inr (.inr (.inl ⟨u, j, v, h, rfl, a1, a2, a3, a5, by rw [← a5]; exact a6, by rw [← a5]; exact a4⟩)))

theorem CountAdd.facts {p c e : Nat} {a : W.E} (h : CountAdd W p c e a) : ¬W.H.IsInit a ∧ W.H.Reads a ∧ W.H.Writes a ∧ W.H.fp a = cword k c e ∧ W.H.tcgen05 a = false ∧ W.H.proxy a = .generic ∧ W.H.ctaOf a = (k.κ.val, c) ∧ (∀ n, W.H.rv a = .num n → W.H.wv a = .num ((n + 1) % 2 ^ (8 * (cword k c e).length))) := by
  obtain ⟨u, j, v, -, h2, -, -, -, -, -, h⟩ := h
  refine ⟨not_init_own h, by simp [Exec.Reads, Exec.acc?, h, Op.reads], by simp [Exec.Writes, Exec.acc?, h, Op.writes], fp_cword h, by simp [Exec.tcgen05, h], proxy_own h (by simp), (cta_own h).trans (by rw [h2]), fun n hn => ?_⟩
  obtain rfl : v = .num n := by simpa [Exec.rv, Exec.acc?, h, Op.rv?, Op.mapR] using hn
  rw [show (cword k c e).length = 4 by simp [cword], show W.H.wv a = ((Upd.atom (.alu (.add 32)) [1] 4).eval (.num n)).getD (.num n) by simp [Exec.wv, h, Exec.acc?], add_one]; rfl
theorem CountAdd.atomic {p p' c e : Nat} {a b : W.E} (h : CountAdd W p c e a) (h' : CountAdd W p' c e b) : W.H.AtomicWith a b := by
  have c1 := h.facts.2.2.2.2.2.2.1
  have c2 := h'.facts.2.2.2.2.2.2.1
  obtain ⟨u, j, v, -, -, -, -, -, -, -, h⟩ := h
  obtain ⟨u', j', v', -, -, -, -, -, -, -, h'⟩ := h'
  exact .inl (.of_cta h h' (c1.trans c2.symm) rfl rfl)
open Classical in
/-- The updates of a count, all of them. -/
noncomputable def countAdds (W : World k C) (p c e : Nat) : Finset W.E := W.X.fin.toFinset.filter (CountAdd W p c e)
open Classical in
theorem mem_adds {p c e : Nat} {a : W.E} : a ∈ countAdds W p c e ↔ CountAdd W p c e a := by
  unfold countAdds
  rw [Finset.mem_filter, Set.Finite.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨h.facts.1, h⟩⟩

theorem item_div {t : Thread k} (h1 : wp t < 4) (h2 : ln t < 30) : item t / 120 = t.1.val := by unfold item; omega
theorem thr_item {t u : Thread k} (h1 : t.1.val = u.1.val) (ht : ln t < 30) (hu : ln u < 30) (h2 : item t = item u) : t = u := by
  unfold item at h2
  exact thr_ext h1 (by omega) (by omega)
/-- The row and place that an event's lane counts. -/
def itemOf (W : World k C) (a : W.E) : Nat := match W.H.ev a with
  | .own t _ _ _ => 120 * t.2.1.val + 30 * (t.2.2.val / 32) + t.2.2.val % 32
  | _ => 0
theorem itemOf_own {a : W.E} {t : Thread k} {r : k.Th × Nat} {j : Nat} {y : Ev Loc} (h : W.H.ev a = .own t r j y) : itemOf W a = item t := by unfold itemOf; rw [h]; rfl
/-- **No row and place is counted twice in a pass.** -/
theorem adds_item (Kn : Experts W) {p c e e' : Nat} (hp : p = 312 ∨ p = 460) {a b : W.E} (ha : CountAdd W p c e a) (hb : CountAdd W p c e' b) (h : itemOf W a = itemOf W b) : a = b := by
  obtain ⟨u, j, w, k1, k2, k3, k4, k5, k6, k8, k7⟩ := ha
  obtain ⟨u', j', w', k1', k2', k3', k4', k5', k6', k8', k7'⟩ := hb
  rw [itemOf_own k7, itemOf_own k7'] at h
  obtain rfl := thr_item (k2.trans k2'.symm) k4 k4' h
  have hj := ev_len k7
  obtain ⟨-, -, -, -, h312, h460, -⟩ := count_tests
  obtain rfl : j = j' := by
    rcases hp with rfl | rfl
    · exact pass_once (.head _) hj (ev_len k7') (past_of k7) (past_of k7') k1 k1' h312 (by decide)
    · exact pass_once (.tail _ (.head _)) hj (ev_len k7') (past_of k7) (past_of k7') k1 k1' h460 (by decide)
  obtain ⟨-, -, -, -, v, hrc⟩ := count_at Kn hj (past_of k7) (hp.imp k1.trans k1.trans)
  exact own_one (List.getElem?_eq_getElem hj) (by rw [hrc]; rfl) k7 k7'
theorem adds_cell {p c e : Nat} {a : W.E} (ha : CountAdd W p c e a) : itemOf W a ∈ cell k C c e := by
  obtain ⟨u, j, w, k1, k2, k3, k4, k5, k6, k8, k7⟩ := ha
  rw [itemOf_own k7]
  exact mem_cell.2 ⟨k5, (item_div k3 k4).trans k2, k6⟩

theorem has_pred {u : Thread k} {i q : Nat} (h : W.pc u i = q) (h0 : q ≠ 0) (h1 : q ≠ 6503) : ∃ m, i = m + 1 := by
  cases i with
  | zero =>
    have := (W.way u).pc0.symm.trans h
    rcases (W.set.text u).cases with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at this <;> [exact absurd this.symm h0; exact absurd this.symm h1]
  | succ m => exact ⟨m, rfl⟩
/-- The first row of a warp: a lane with a row does not go round the passes (294, 441). -/
theorem not_skipped {p z r : Nat} (hl : line p = (some (r, true), .bra z)) (hb : (look (bankAt p) r).any (fun t => sameT (strip t) (.binary (.setp .ge 32 false) baseT (.var 2388))) = true) (hpz : z ≠ p + 1) (hpr : 287 ≤ p ∧ p < 493) {u : Thread k} {n : Nat} (hn : n < (W.runs u).length) (hp : W.Past u n) (hz : W.pc u (n + 1) = z) (hr : item u < 6 * k.rows) : W.pc u n ≠ p := fun h => by
  obtain ⟨t, h1, h2⟩ := (Option.any_eq_true _ _).1 hb
  have hc := (took_br hn h hl h1).1 (by rw [hz]; exact hpz)
  have h3 := W.set.cta u
  have h4 := W.wp_lt u
  have h5 := ln_lt u
  have h6 := W.set.rows_le
  rw [← strip_eval, sameT_eq h2] at hc
  simp only [Term.eval, baseT, op_ge, op_add, op_mul, op_shl _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide), (wp_num hn.le hp (by omega)).1, (tid_num hn.le).2, rows_at' hn.le hp (by omega), base_num h4 h3] at hc
  unfold item at hr
  rw [ite_eq_right (by omega)] at hc
  exact hc rfl

/-- **A lane that waits at barrier 0 has counted its row and place.** -/
theorem count_done (Kn : Experts W) {u : Thread k} {i : Nat} (hi : i < (W.runs u).length) (hp : W.Past u i) (hpc : W.pc u i = 319) (hw : wp u < 4) (hln : ln u < 30) (hr : item u < 6 * k.rows) (he : expertAt k C (item u) < 384) : ∃ a, CountAdd W 312 u.1 (expertAt k C (item u)) a ∧ itemOf W a = item u := by
  have T := W.way u
  obtain ⟨a1, a2, -, -, a5, a6, a7, -⟩ := edges_pass
  obtain ⟨⟨t1, t1'⟩, -, ⟨t3, t3'⟩, -, h312, -, h306, -, h302, -, h308, -⟩ := count_tests
  obtain ⟨l306, -, o306, -⟩ := count_lines
  obtain ⟨m1, m2, m3, -⟩ := T.at_ (q := 317) hi.le hpc (by decide) a6.le (by decide)
  obtain ⟨m, hm⟩ := has_pred m2 (by decide) (by decide)
  rw [hm] at m2
  have hml : m < (W.runs u).length := by omega
  have hpm : W.Past u m := hp.mono (by omega)
  have hpr := came_from W hml m2 (by decide) (by decide) (a5 317 (by decide))
  rw [a1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have h := hpr.resolve_left (not_skipped skip_tests.1.1 skip_tests.1.2 (by decide) (by decide) hml hpm m2 hr)
  obtain ⟨n1, n2, n3, -⟩ := T.at_ (q := 313) hml.le h (by decide) a7.le (by decide)
  obtain ⟨n, hn⟩ := has_pred n2 (by decide) (by decide)
  rw [hn] at n2
  have hnl : n < (W.runs u).length := by omega
  have hpn : W.Past u n := hp.mono (by omega)
  have hpr := came_from W hnl n2 (by decide) (by decide) (a5 313 (by decide))
  rw [a2] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with h | h | h
  · exfalso
    exact (took_br hnl h t1 t1').1 (by rw [show W.pc u (n + 1) = 313 from n2]; decide) ((none_at (.head _) hnl.le hpn h (by decide) h302 (by decide)).2 ⟨hln, hr⟩)
  · exfalso
    obtain ⟨k1, k2, k3, k4⟩ := ans_seen W hnl h (q := 306) (by rw [h308]; decide) (by decide)
    have hx := load_expert Kn (.head _) k1 (hpn.mono (by omega)) k3 l306 o306 (.inl rfl) h306 (by decide) (by decide) hr
    have hv : W.ρ u n 2548 = expertAt k C (item u) := by
      rw [show (2548 : Nat) = ans 306 0 from rfl, k4 0 (by decide), l306]
      change ((W.st u _).regs 203).getD 0 = _
      rw [hx, Option.getD_some]; exact Nat.mod_eq_of_lt (by omega)
    have hb := (took_br hnl h t3 t3').1 (by rw [show W.pc u (n + 1) = 313 from n2]; decide)
    simp only [Term.eval, op_gt, hv] at hb
    rw [ite_eq_right (by omega)] at hb; exact hb rfl
  · obtain ⟨-, -, -, -, v, hrc⟩ := count_at Kn hnl hpn (.inl h)
    obtain ⟨a, ha⟩ := there hnl (hp n (by omega)) hrc
    exact ⟨a, ⟨u, n, v, h, rfl, hw, hln, hr, rfl, he, ha⟩, itemOf_own ha⟩
end World
end Lachesis.MegaMoeEightGpus
