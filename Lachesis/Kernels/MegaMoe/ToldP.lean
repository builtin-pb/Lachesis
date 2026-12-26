import Kernels.MegaMoe.ToldR

/-! # Each word of the table of rows is written once -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem cuts340 : (cutOf 340).isSome = true ∧ (cutOf 336).isSome = true := by decide +kernel
theorem d340 : domOk 340 [(341, 395)] = true := by decide +kernel

namespace World
theorem Placed.count {t : Thread k} {s : Nat} {a b : W.E} (P : Placed W t s a b) : ∃ (n : Nat) (F : Finset W.E), W.H.rv b = .num n ∧ (∀ x, x ∈ F ↔ CountAdd W 326 t.1 (C.expert (row t)) x ∧ W.H.co x a) ∧ s = n % 2 ^ 32 + F.card ∧ F.card < (cellRows C (rows k) t.1 (C.expert (row t))).card := by
  classical
  obtain ⟨n, F, h1, h2, h3⟩ := P.num
  refine ⟨n, F, h1, h2, h3, ?_⟩
  have hna : a ∉ F := fun h => W.ha.wf.co_irrefl a ((h2 a).1 h).2
  have h4 : (insert a F).card ≤ (cellRows C (rows k) t.1 (C.expert (row t))).card := by
    have all : ∀ x ∈ insert a F, CountAdd W 326 t.1 (C.expert (row t)) x := fun x hx => by
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact P.add
      · exact ((h2 x).1 hx).1
    refine Finset.card_le_card_of_injOn (rowOf W) (fun x hx => ?_) fun x hx y hy h => adds_row (.inr rfl) (all x (Finset.mem_coe.1 hx)) (all y (Finset.mem_coe.1 hy)) h
    obtain ⟨u', j', w', k1, k2, k3, k4, k5, k6, k7⟩ := all x (Finset.mem_coe.1 hx)
    refine Finset.mem_coe.2 (mem_rowsAt.2 ?_)
    unfold rowOf; rw [k7]
    have := row_def u'; have := ln_lt u'
    exact ⟨k4, by change row u' / 128 = _; omega, k5⟩
  rw [Finset.card_insert_of_notMem hna] at h4; omega
/-- The place is one of the expert's. -/
theorem Placed.low {t : Thread k} {s : Nat} {a b : W.E} (P : Placed W t s a b) : s < rowsOf C (rows k) (C.expert (row t)) := by
  obtain ⟨n, F, h1, -, h3, h4⟩ := P.count
  obtain ⟨-, -, -, h5⟩ := told_base P.tell.lt P.tell h1
  rw [P.cta] at h5; omega

/-- Two rows of one expert are not put at one place. -/
theorem Placed.one {t u : Thread k} {s : Nat} {a b a' b' : W.E} (P : Placed W t s a b) (Q : Placed W u s a' b') (he : C.expert (row t) = C.expert (row u)) : t = u := by
  classical
  obtain ⟨n, F, h1, h2, h3, h4⟩ := P.count
  obtain ⟨n', F', g1, g2, g3, g4⟩ := Q.count
  have hT := P.tell
  have hT' := Q.tell
  rw [← he] at hT' g2 g4
  by_cases hb : b = b'
  · subst hb
    have hc : t.1.val = u.1.val := P.cta.symm.trans Q.cta
    obtain rfl : n = n' := Val.num.inj (h1.symm.trans g1)
    have hA := P.add
    have hA' := Q.add
    rw [← he] at hA'
    rw [← hc] at hA' g2
    have hlt : ∀ {x y : W.E} {G H : Finset W.E}, CountAdd W 326 t.1 (C.expert (row t)) x → CountAdd W 326 t.1 (C.expert (row t)) y → (∀ z, z ∈ G ↔ CountAdd W 326 t.1 (C.expert (row t)) z ∧ W.H.co z x) → (∀ z, z ∈ H ↔ CountAdd W 326 t.1 (C.expert (row t)) z ∧ W.H.co z y) → W.H.co x y → G.card < H.card := fun {x y G H} hx hy hG hH hco => by
      have hin : ∀ {z}, CountAdd W 326 t.1 (C.expert (row t)) z → W.H.In z (sm t.1 (4 * C.expert (row t))) := fun hz => by
        unfold Exec.In; rw [hz.facts.2.2.2.1]; exact mem_wd.2 ⟨rfl, by omega⟩
      refine Finset.card_lt_card ⟨fun z hz => ?_, fun h => W.ha.wf.co_irrefl x ((hG x).1 (h ((hH x).2 ⟨hx, hco⟩))).2⟩
      obtain ⟨z1, z2⟩ := (hG z).1 hz
      exact (hH z).2 ⟨z1, W.ha.wf.co_trans _ _ _ z2 hco ⟨_, hin z1, hin hy⟩⟩
    have haa : a = a' := by
      by_contra hne
      have hin : ∀ {z}, CountAdd W 326 t.1 (C.expert (row t)) z → W.H.In z (sm t.1 (4 * C.expert (row t))) := fun hz => by
        unfold Exec.In; rw [hz.facts.2.2.2.1]; exact mem_wd.2 ⟨rfl, by omega⟩
      rcases W.ha.wf.co_total a a' hA.facts.2.2.1 hA'.facts.2.2.1 ⟨_, hin hA, hin hA'⟩ hne with h | h
      · have := hlt hA hA' h2 g2 h; omega
      · have := hlt hA' hA g2 h2 h; omega
    subst haa
    exact thr_row hc (P.row_.symm.trans Q.row_)
  · exfalso
    have far : ∀ {x y : W.E} {p q : Nat}, Tells W (C.expert (row t)) x → Tells W (C.expert (row t)) y → W.H.rv x = .num p → W.H.rv y = .num q → W.H.co x y → p % 2 ^ 32 + (cellRows C (rows k) (W.H.ctaOf x) (C.expert (row t))).card ≤ q % 2 ^ 32 := fun {x y p q} hx hy hp hq hco => by
      obtain ⟨F, k1, k2, -⟩ := told_base hx.lt hx hp
      obtain ⟨G, l1, l2, -⟩ := told_base hy.lt hy hq
      have hxF : x ∉ F := fun h => W.ha.wf.co_irrefl x ((k1 x).1 h).2
      obtain ⟨o, o1, -⟩ := (exw_at W (o := 768) (e := C.expert (row t)) (by have := hx.lt; omega)).2 0 (by decide)
      have hin : ∀ {z}, Tells W (C.expert (row t)) z → W.H.In z o := fun hz => by unfold Exec.In; rw [hz.facts.2.2.2.1]; exact List.mem_of_getElem? o1
      rw [k2, l2, Nat.add_comm, ← Finset.sum_insert (f := fun b => (cellRows C (rows k) (W.H.ctaOf b) (C.expert (row t))).card) hxF]
      refine Finset.sum_le_sum_of_subset fun z hz => ?_
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact (l1 z).2 ⟨hx, hco⟩
      · obtain ⟨z1, z2⟩ := (k1 z).1 hz
        exact (l1 z).2 ⟨z1, W.ha.wf.co_trans _ _ _ z2 hco ⟨o, hin z1, hin hy⟩⟩
    obtain ⟨o, o1, -⟩ := (exw_at W (o := 768) (e := C.expert (row t)) (by have := hT.lt; omega)).2 0 (by decide)
    rcases W.ha.wf.co_total b b' hT.facts.2.2.1 hT'.facts.2.2.1 ⟨o, by unfold Exec.In; rw [hT.facts.2.2.2.1]; exact List.mem_of_getElem? o1, by unfold Exec.In; rw [hT'.facts.2.2.2.1]; exact List.mem_of_getElem? o1⟩ hb with h | h
    · have := far hT hT' h1 g1 h; rw [P.cta] at this; omega
    · have := far hT' hT g1 h1 h; rw [Q.cta] at this; omega
end World

theorem place_inj {B A A' e s q e' s' q' : Nat} (hA : A = B + 21140224 + 4 * (17280 * e + s)) (hA' : A' = B + 21140224 + 4 * (17280 * e' + s')) (h : A + q = A' + q') (h1 : q < 4) (h2 : q' < 4) (h3 : s < 17280) (h4 : s' < 17280) : e = e' ∧ s = s' := by omega
/-- Two words of the table of rows that share a byte are one. -/
theorem places_meet {e s e' s' : Nat} {l : Loc} (h : l ∈ gl k (bufA k + 21140224 + 4 * (17280 * e + s)) 4) (h' : l ∈ gl k (bufA k + 21140224 + 4 * (17280 * e' + s')) 4) (h3 : s < 17280) (h4 : s' < 17280) : e = e' ∧ s = s' := by
  generalize hA : bufA k + 21140224 + 4 * (17280 * e + s) = A at h
  generalize hA' : bufA k + 21140224 + 4 * (17280 * e' + s') = A' at h'
  obtain ⟨q, q1, q2⟩ := mem_gl h
  obtain ⟨q', q3, q4⟩ := mem_gl h'
  exact place_inj hA.symm hA'.symm (KLaunch.allocLoc_inj q2 q4) q1 q3 h3 h4
theorem place_num {B e s : Nat} (hB : B + 371311872 ≤ 2 ^ 64) (he : e < 16) (hs : s < 17280) : (((B + (((0 + e) % 2 ^ 32 * 17280 + s) % 2 ^ 32) % 2 ^ 32 * (4 % 2 ^ 32)) % 2 ^ 64 + 21140224) % 2 ^ 64 + 0) % 2 ^ 64 = B + 21140224 + 4 * (17280 * e + s) := by
  rw [show (((0 + e) % 2 ^ 32 * 17280 + s) % 2 ^ 32) % 2 ^ 32 * (4 % 2 ^ 32) = 4 * (17280 * e + s) by omega]
  omega

namespace World
/-- **A row's store, line 335**: the row and one, at the row's place among its expert's. -/
theorem at335 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 335) :
    wp t < 4 ∧ row t < rows k ∧ C.expert (row t) < 16 ∧ W.ρ t i 2708 < rowsOf C (rows k) (C.expert (row t)) ∧
      (W.runs t)[i] = ⟨[[.acc ⟨gl k (bufA k + 21140224 + 4 * (17280 * C.expert (row t) + W.ρ t i 2708)) 4, .write (.strong .relaxed .sys) (row t + 1)⟩]], []⟩ := by
  obtain ⟨a, b, P⟩ := placed_at hi hp (.inr hpc)
  have hs := P.low
  obtain ⟨u, j, v, -, k2, k3, k4, -, k6, k7⟩ := P.add
  have hrow := P.row_
  unfold rowOf at hrow; rw [k7] at hrow
  obtain rfl := thr_row k2 hrow
  have hle := rows_le W (e := C.expert (row u))
  have hR := (out_room W).2.2.2
  obtain ⟨hB, h64, h16⟩ := buf_room W
  have N := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨-, -, -, -, -, h335, -⟩ := edges340
  have h320 : W.ρ u i 2660 = C.expert (row u) := by
    obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi hpc (q := 320) (by rw [h335]; decide) (by decide)
    obtain ⟨-, l320, -, o320, -⟩ := count_lines
    have hx := load_expert (.tail _ (.head _)) m1 (hp.mono (by omega)) m3 l320 o320 (.inl rfl) (by decide +kernel) (by decide) k4
    rw [show (2660 : Nat) = ans 320 0 from rfl, m4 0 (by decide), l320]
    change ((W.st u _).regs 229).getD 0 = _
    rw [hx, Option.getD_some]; exact Nat.mod_eq_of_lt (by omega)
  have h0 : W.ρ u i 2596 = 0 := by
    obtain ⟨z, e, -, g, -⟩ := (wide plainF_ok plainR_ok plainG_ok hi.le hp (plain_given W i hi.le hp)).1 (2596, ⟨0, 0, 0, 4294967296, 0⟩) (List.mem_append_right _ (by simp [plainG]))
    have e : W.ρ u i 2596 = 0 + z := e
    have g : z ≤ 0 := g
    omega
  have hva := rd_ok N.win N.lt32 N.on.2 (a := .disp 240 64 0) (by rw [show (W.st u i).pc = 335 from hpc]; exact line335.2.1)
  rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval] at hva
  simp only [Term.eval, op_add, op_mad, op_wide32, buf hi.le hp (by rw [hpc]; decide) N.lt, h0, h320] at hva
  rw [place_num h64 k6 (by omega)] at hva
  have hvx := rd_ok N.win N.lt32 N.on.2 (a := .reg 241) (by rw [show (W.st u i).pc = 335 from hpc]; exact store_lines.2)
  simp only [Term.eval, op_add, op_mov, base_kept (.tail _ (.head _)) hi.le hp hpc (by decide) h335 (by decide), ln_num hi.le] at hvx
  have hrd := row_def u
  refine ⟨k3, k4, k6, hs, ?_⟩
  rw [N.rec_st1 ((congrArg line hpc).trans store_lines.1) hva (W.set.glBytes u hB (by omega) (by omega) (by decide) (by omega)) hvx]
  congr 6
  omega

/-- **Of two stores of rows to one word both are one**, in whatever blocks. -/
theorem row_slot {t u : Thread k} {i j : Nat} (hi : i < (W.runs t).length) (hj : j < (W.runs u).length) (hp : W.Past t i) (hq : W.Past u j) (h1 : W.pc t i = 335) (h2 : W.pc u j = 335) (he : C.expert (row t) = C.expert (row u)) (hs : W.ρ t i 2708 = W.ρ u j 2708) : t = u ∧ i = j := by
  obtain ⟨a, b, P⟩ := placed_at hi hp (.inr h1)
  obtain ⟨a', b', Q⟩ := placed_at hj hq (.inr h2)
  rw [← hs] at Q
  obtain rfl := P.one Q he
  obtain ⟨-, -, -, -, -, h335, -⟩ := edges340
  exact ⟨rfl, pass_once (.tail _ (.head _)) hi hj hp hq h1 h2 h335 (by decide)⟩
theorem in_own {a : W.E} {t : Thread k} {r : Thread k × Nat} {j : Nat} {fp : List Loc} {op : Op Empty .thread} {l : Loc} (h : W.H.ev a = .own t r j (.acc ⟨fp, op⟩)) (hl : l ∈ fp) : W.H.In a l := by
  simp only [Exec.In, Exec.fp, h, Ev.fp]; exact hl
theorem of_in {a : W.E} {t : Thread k} {r : Thread k × Nat} {j : Nat} {fp : List Loc} {op : Op Empty .thread} {l : Loc} (h : W.H.ev a = .own t r j (.acc ⟨fp, op⟩)) (hl : W.H.In a l) : l ∈ fp := by
  simp only [Exec.In, Exec.fp, h, Ev.fp] at hl; exact hl
theorem low_place {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h1 : W.pc t i = 335) : W.ρ t i 2708 < 17280 := by
  obtain ⟨-, -, -, h, -⟩ := at335 hi hp h1
  exact Nat.lt_of_lt_of_le h (rows_le W)
/-- The word that a store of a row is in. -/
theorem in_place {a : W.E} {t : Thread k} {i j : Nat} {y : Ev Loc} {l : Loc} (ha : W.H.ev a = .own t (t, i) j y) (h1 : W.pc t i = 335) (hl : W.H.In a l) :
    j = 0 ∧ (∃ z, (W.runs t)[i]?.bind (·.own[0]?) = some [z]) ∧ l ∈ gl k (bufA k + 21140224 + 4 * (17280 * C.expert (row t) + W.ρ t i 2708)) 4 := by
  have hi := ev_len ha
  obtain ⟨-, -, -, -, a3⟩ := at335 hi (past_of ha) h1
  generalize gl k (bufA k + 21140224 + 4 * (17280 * C.expert (row t) + W.ρ t i 2708)) 4 = fp at a3 ⊢
  obtain ⟨rfl, rfl⟩ := rec_one ha (List.getElem?_eq_getElem hi) (by rw [a3])
  refine ⟨rfl, ⟨_, by rw [List.getElem?_eq_getElem hi, a3]; rfl⟩, ?_⟩
  exact of_in ha hl
/-- The same, of events. -/
theorem row_slot_ev {a b : W.E} {t u : Thread k} {i j ja jb : Nat} {x y : Ev Loc} {l : Loc} (ha : W.H.ev a = .own t (t, i) ja x) (hb : W.H.ev b = .own u (u, j) jb y) (h1 : W.pc t i = 335) (h2 : W.pc u j = 335) (hla : W.H.In a l) (hlb : W.H.In b l) : a = b := by
  have hi := ev_len ha
  have hj := ev_len hb
  obtain ⟨rfl, ⟨z, hz⟩, a4⟩ := in_place ha h1 hla
  obtain ⟨rfl, -, b4⟩ := in_place hb h2 hlb
  have k0 := places_meet a4 b4 (low_place hi (past_of ha) h1) (low_place hj (past_of hb) h2)
  clear a4 b4
  obtain ⟨rfl, rfl⟩ := row_slot hi hj (past_of ha) (past_of hb) h1 h2 k0.1 k0.2
  obtain ⟨rc, h3, h4⟩ := Option.bind_eq_some_iff.1 hz
  exact own_one h3 h4 ha hb

theorem no317 {u : Thread k} {n : Nat} (hnl : n < (W.runs u).length) (hpn : W.Past u n) (n2 : W.pc u (n + 1) = 336) (hr : row u < rows k) : W.pc u n ≠ 317 := fun h => by
  obtain ⟨-, ⟨t2, t2'⟩, -, -, -, -, -, -, -, h317, -, -⟩ := count_tests
  have hrow := row_def u
  have hln := ln_lt u
  have hR := (out_room W).2.2.2
  have hbs := base_kept (.tail _ (.head _)) hnl.le hpn h (by decide) h317 (by decide)
  have hb := (took_br hnl h t2 t2').1 (by rw [n2]; decide)
  simp only [Term.eval, op_or, op_gt, op_ge, op_add, op_mov, hbs, ln_num hnl.le, rows_at' hnl.le hpn (by omega)] at hb
  have hc := W.set.cta u
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hb; exact hb rfl
theorem no322 {u : Thread k} {n : Nat} (hnl : n < (W.runs u).length) (hpn : W.Past u n) (n2 : W.pc u (n + 1) = 336) (hr : row u < rows k) (he : C.expert (row u) < 16) : W.pc u n ≠ 322 := fun h => by
  obtain ⟨-, -, -, ⟨t4, t4'⟩, -, -, -, h320, -, -, -, h322⟩ := count_tests
  obtain ⟨-, l320, -, o320, -⟩ := count_lines
  obtain ⟨k1, k2, k3, k4⟩ := ans_seen W hnl h (q := 320) (by rw [h322]; decide) (by decide)
  have hx := load_expert (.tail _ (.head _)) k1 (hpn.mono (by omega)) k3 l320 o320 (.inl rfl) h320 (by decide) hr
  have hv : W.ρ u n 2660 = C.expert (row u) := by
    rw [show (2660 : Nat) = ans 320 0 from rfl, k4 0 (by decide), l320]
    change ((W.st u _).regs 229).getD 0 = _
    rw [hx, Option.getD_some]; exact Nat.mod_eq_of_lt (by omega)
  have hb := (took_br hnl h t4 t4').1 (by rw [n2]; decide)
  simp only [Term.eval, op_gt, hv] at hb
  rw [ite_eq_right (by omega)] at hb; exact hb rfl
theorem no328 {u : Thread k} {n : Nat} (hnl : n < (W.runs u).length) (hpn : W.Past u n) (n2 : W.pc u (n + 1) = 336) : W.pc u n ≠ 328 := fun h => by
  obtain ⟨-, -, -, -, -, -, -, ⟨b3, b4⟩⟩ := edges340
  obtain ⟨a, b, P⟩ := placed_at hnl hpn (.inl h)
  have h1 := P.low
  have h2 := rows_le W (e := C.expert (row u))
  have hb := (took_br hnl h b3 b4).1 (by rw [n2]; decide)
  simp only [Term.eval, op_gt] at hb
  generalize W.ρ u n 2708 = s at h1 hb
  rw [ite_eq_right (by omega)] at hb; exact hb rfl
theorem no311 {u : Thread k} {m : Nat} (hml : m < (W.runs u).length) (hpm : W.Past u m) (hpc : W.pc u (m + 1) = 340) (hr : row u < rows k) : W.pc u m ≠ 311 := fun h => by
  obtain ⟨-, -, -, -, -, -, ⟨b1, b2⟩, -⟩ := edges340
  have hrow := row_def u
  have hR := (out_room W).2.2.2
  have hc := W.set.cta u
  have hb := (took_br hml h b1 b2).1 (by rw [hpc]; decide)
  simp only [Term.eval, op_ge, op_add, op_mov, op_shl _ _ _ (show 5 ≤ 32 by decide) (show 5 < 2 ^ 32 by decide), op_shl _ _ _ (show 7 ≤ 32 by decide) (show 7 < 2 ^ 32 by decide), (wp_num hml.le hpm (by omega)).1, (tid_num hml.le).2, rows_at' hml.le hpm (by omega), base_num (W.wp_lt u) hc] at hb
  rw [ite_eq_right (by omega)] at hb; exact hb rfl
theorem has_pred {u : Thread k} {i q : Nat} (h : W.pc u i = q) (h0 : 0 < q) : ∃ m, i = m + 1 := by
  cases i with
  | zero => exact absurd ((W.way u).pc0.symm.trans h) (by omega)
  | succ m => exact ⟨m, rfl⟩
/-- **A lane that is past the second pass has stored its row**, if the row is an expert's. -/
theorem row_stored {u : Thread k} {i : Nat} (hi : i ≤ (W.runs u).length) (hp : W.Past u i) (hpc : W.pc u i = 340) (hr : row u < rows k) (he : C.expert (row u) < 16) : ∃ j < i, W.pc u j = 335 := by
  obtain ⟨a1, a2, a3, -⟩ := edges340
  obtain ⟨m, rfl⟩ := has_pred hpc (by decide)
  have hml : m < (W.runs u).length := by omega
  have hpm : W.Past u m := hp.mono (by omega)
  have hpr := came_from W hml (q := 340) hpc (by decide) cuts340.1
  rw [a1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have h := hpr.resolve_left (no311 hml hpm hpc hr)
  obtain ⟨n1, n2, n3, -⟩ := (W.way u).at_ (q := 336) hml.le h (by decide) a3.le (by decide)
  have n2 : W.pc u (m - (339 - 336)) = 336 := n2
  obtain ⟨n, hn⟩ := has_pred n2 (by decide)
  rw [hn] at n2
  have hnl : n < (W.runs u).length := by omega
  have hpn : W.Past u n := hp.mono (by omega)
  have hpr := came_from W hnl (q := 336) n2 (by decide) cuts340.2
  rw [a2] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have h := ((hpr.resolve_left (no317 hnl hpn n2 hr)).resolve_left (no322 hnl hpn n2 hr he)).resolve_left (no328 hnl hpn n2)
  exact ⟨n, by omega, h⟩

/-- A lane that is past the second pass has the event of its store. -/
theorem row_event {u : Thread k} {i : Nat} (hi : i ≤ (W.runs u).length) (hp : W.Past u i) (hpc : W.pc u i = 340) (hr : row u < rows k) (he : C.expert (row u) < 16) :
    ∃ j a, W.pc u j = 335 ∧ j < (W.runs u).length ∧ W.Past u j ∧ W.H.ev a = .own u (u, j) 0 (.acc ⟨gl k (bufA k + 21140224 + 4 * (17280 * C.expert (row u) + W.ρ u j 2708)) 4, .write (.strong .relaxed .sys) (row u + 1)⟩) := by
  obtain ⟨j, h4, h5⟩ := row_stored hi hp hpc hr he
  have hj : j < (W.runs u).length := by omega
  obtain ⟨-, -, -, -, h6⟩ := at335 hj (hp.mono h4.le) h5
  obtain ⟨a, ha⟩ := hp j h4 ((own_of (List.getElem?_eq_getElem hj)).2 (by rw [h6]; rfl) : ownAt W.runs u _ 0 0 = some _)
  exact ⟨j, a, h5, hj, hp.mono h4.le, ha⟩

/-- `f` puts each of `S` at a place of its own below `|S|`: every place is taken. -/
theorem _root_.Lachesis.MegaMoe.all_taken {S : Finset Nat} {N : Nat} (hN : S.card = N) (P : Nat → Nat → Prop) (h1 : ∀ r ∈ S, ∃ s, P r s ∧ s < N) (h2 : ∀ r r' s, P r s → P r' s → r = r') : ∀ s < N, ∃ r ∈ S, P r s := by
  classical
  choose! f h3 h4 using h1
  have hinj : Set.InjOn f (S : Set Nat) := fun r hr r' hr' h => h2 r r' (f r) (h3 r (Finset.mem_coe.1 hr)) (h ▸ h3 r' (Finset.mem_coe.1 hr'))
  have himg : S.image f = Finset.range N := Finset.eq_of_subset_of_card_le (fun x hx => by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hx; exact Finset.mem_range.2 (h4 r hr)) (by rw [Finset.card_image_of_injOn hinj, Finset.card_range, hN])
  intro s hs
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 (himg ▸ Finset.mem_range.2 hs)
  exact ⟨r, hr, h3 r hr⟩
theorem _root_.Lachesis.MegaMoe.rowsOf_card {C : Call} {n e : Nat} : ((Finset.range n).filter fun r => C.expert r = e).card = rowsOf C n e := by
  unfold rowsOf
  rw [List.countP_eq_length_filter, Finset.card_def]
  change Multiset.card (Multiset.filter _ (Multiset.range n)) = _
  rw [Multiset.range, Multiset.filter_coe, Multiset.coe_card]
  congr 1

/-- A store of row `r` at its expert's place `s`. -/
def Puts (W : World k d C) (r s : Nat) : Prop := ∃ (t : Thread k) (i : Nat) (a : W.E), W.pc t i = 335 ∧ row t = r ∧ i < (W.runs t).length ∧ W.Past t i ∧ W.ρ t i 2708 = s ∧
  W.H.ev a = .own t (t, i) 0 (.acc ⟨gl k (bufA k + 21140224 + 4 * (17280 * C.expert (row t) + W.ρ t i 2708)) 4, .write (.strong .relaxed .sys) (row t + 1)⟩)
theorem lane_of (W : World k d C) {r : Nat} (hr : r < rows k) : ∃ u : Thread k, wp u < 4 ∧ row u = r := by
  have hR := (out_room W).2.2.2
  obtain ⟨u, u1, u2, u3⟩ := thread W (r / 128) (r % 128 / 32) (r % 32) (by omega) (by omega) (by omega)
  exact ⟨u, by omega, by rw [row_def]; omega⟩
theorem puts_one {r r' s : Nat} (he : C.expert r = C.expert r') (h : Puts W r s) (h' : Puts W r' s) : r = r' := by
  obtain ⟨t, i, a, h1, h2, h3, h4, h5, -⟩ := h
  obtain ⟨t', i', a', g1, g2, g3, g4, g5, -⟩ := h'
  rw [← h2, ← g2, (row_slot h3 g3 h4 g4 h1 g1 (by rw [h2, g2, he]) (h5.trans g5.symm)).1]
theorem come340 {u : Thread k} (h : ∃ i < (W.runs u).length, W.Past u i ∧ 340 ≤ W.pc u i ∧ W.pc u i < 395) : ∃ i ≤ (W.runs u).length, W.Past u i ∧ W.pc u i = 340 := by
  obtain ⟨i, h1, h2, h3, h4⟩ := h
  by_cases h5 : W.pc u i = 340
  · exact ⟨i, h1.le, h2, h5⟩
  · obtain ⟨j, h6, h7, -⟩ := (W.way u).since_dom d340 h1.le (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; change 341 ≤ W.pc u i ∧ _; exact ⟨by omega, h4⟩) ((W.way u).pc_lt h1)
    exact ⟨j, by omega, h2.mono h6.le, h7⟩
theorem puts_there (H : ∀ u : Thread k, wp u < 4 → ∃ i < (W.runs u).length, W.Past u i ∧ 340 ≤ W.pc u i ∧ W.pc u i < 395) {r : Nat} (hr : r < rows k) (he : C.expert r < 16) : ∃ s, Puts W r s ∧ s < rowsOf C (rows k) (C.expert r) := by
  obtain ⟨u, u1, rfl⟩ := lane_of W hr
  obtain ⟨i, h1, h2, h3⟩ := come340 (H u u1)
  obtain ⟨j, a, k1, k2, k3, k4⟩ := row_event h1 h2 h3 hr he
  exact ⟨_, ⟨u, j, a, k1, rfl, k2, k3, rfl, k4⟩, (at335 k2 k3 k1).2.2.2.1⟩
theorem puts_all (H : ∀ u : Thread k, wp u < 4 → ∃ i < (W.runs u).length, W.Past u i ∧ 340 ≤ W.pc u i ∧ W.pc u i < 395) {e s : Nat} (he : e < 16) (hs : s < rowsOf C (rows k) e) : ∃ r, r < rows k ∧ C.expert r = e ∧ Puts W r s := by
  obtain ⟨r, hr, h1, h2⟩ := all_taken rowsOf_card (fun r s => C.expert r = e ∧ Puts W r s) (fun r hr => by
    obtain ⟨g1, g2⟩ := Finset.mem_filter.1 hr
    obtain ⟨s, h1, h2⟩ := puts_there H (Finset.mem_range.1 g1) (by rw [g2]; exact he)
    exact ⟨s, ⟨g2, h1⟩, by rw [g2] at h2; exact h2⟩) (fun r r' s h h' => puts_one (h.1.trans h'.1.symm) h.2 h'.2) s hs
  exact ⟨r, Finset.mem_range.1 (Finset.mem_filter.1 hr).1, h1, h2⟩
/-- **When all blocks have been through the second pass, each of an expert's places holds a row of it**, stored by one lane. -/
theorem row_slot_all (H : ∀ u : Thread k, wp u < 4 → ∃ i < (W.runs u).length, W.Past u i ∧ 340 ≤ W.pc u i ∧ W.pc u i < 395) {e s : Nat} (he : e < 16) (hs : s < rowsOf C (rows k) e) :
    ∃ (t : Thread k) (i : Nat) (a : W.E), W.pc t i = 335 ∧ row t < rows k ∧ C.expert (row t) = e ∧ W.ρ t i 2708 = s ∧
      W.H.ev a = .own t (t, i) 0 (.acc ⟨gl k (bufA k + 21140224 + 4 * (17280 * e + s)) 4, .write (.strong .relaxed .sys) (row t + 1)⟩) := by
  obtain ⟨r, g1, g2, t, i, a, h1, h2, h3, h4, h5, h6⟩ := puts_all H he hs
  rw [show C.expert (row t) = e by rw [h2, g2], h5] at h6
  exact ⟨t, i, a, h1, by rw [h2]; exact g1, by rw [h2]; exact g2, h5, h6⟩
theorem written_of {a : W.E} {t : Thread k} {i : Nat} {fp : List Loc} (h3 : W.H.ev a = .own t (t, i) 0 (.acc ⟨fp, .write (.strong .relaxed .sys) (row t + 1)⟩)) (h1 : W.pc t i = 335) (hm : row t < 17280) :
    ∃ (a : W.E) (t : Thread k) (i j m : Nat), W.H.ev a = .own t (t, i) j (.acc ⟨fp, .write (.strong .relaxed .sys) (m + 1)⟩) ∧ W.pc t i = 335 ∧ m < 17280 ∧
      ∀ {b : W.E} {u : Thread k} {i' j' : Nat} {y : Ev Loc} {l : Loc}, W.H.ev b = .own u (u, i') j' y → W.pc u i' = 335 → W.H.In b l → l ∈ fp → b = a :=
  ⟨a, t, i, 0, row t, h3, h1, hm, fun hb h4 h5 h6 => row_slot_ev hb h3 h4 h1 h5 (in_own h3 h6)⟩
/-- **So each word of the table of rows below an expert's total is written, once**, by a row and one. -/
theorem row_written (H : ∀ u : Thread k, wp u < 4 → ∃ i < (W.runs u).length, W.Past u i ∧ 340 ≤ W.pc u i ∧ W.pc u i < 395) {e s : Nat} (he : e < 16) (hs : s < rowsOf C (rows k) e) :
    ∃ (a : W.E) (t : Thread k) (i j m : Nat), W.H.ev a = .own t (t, i) j (.acc ⟨gl k (bufA k + 21140224 + 4 * (17280 * e + s)) 4, .write (.strong .relaxed .sys) (m + 1)⟩) ∧ W.pc t i = 335 ∧ m < 17280 ∧
      ∀ {b : W.E} {u : Thread k} {i' j' : Nat} {y : Ev Loc} {l : Loc}, W.H.ev b = .own u (u, i') j' y → W.pc u i' = 335 → W.H.In b l → l ∈ gl k (bufA k + 21140224 + 4 * (17280 * e + s)) 4 → b = a := by
  obtain ⟨t, i, a, h1, h2, -, -, h3⟩ := row_slot_all H he hs
  exact written_of h3 h1 (Nat.lt_of_lt_of_le h2 (out_room W).2.2.2)
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.row_slot
#print axioms Lachesis.MegaMoe.World.row_slot_ev
#print axioms Lachesis.MegaMoe.World.row_slot_all
#print axioms Lachesis.MegaMoe.World.row_written
