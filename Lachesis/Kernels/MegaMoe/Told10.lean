import Kernels.MegaMoe.Told9

/-! # The last block to tell an expert's count knows the total -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem high_half {x : Nat} (h : (x &&& 18446744069414584320) % 2 ^ 64 % 2 ^ 64 = 631360192512 % 2 ^ 64) (hx : x < 2 ^ 64) : x / 2 ^ 32 = 147 := by
  have h0 : x &&& 18446744069414584320 ≤ x := Nat.and_le_left
  have h1 : x &&& 18446744069414584320 = 631360192512 := by omega
  have h2 : (x &&& 18446744069414584320) / 2 ^ 32 = x / 2 ^ 32 &&& (2 ^ 32 - 1) := by rw [Nat.and_div_two_pow]; exact congrArg (x / 2 ^ 32 &&& ·) (by norm_num)
  rw [h1, Nat.and_two_pow_sub_one_eq_mod] at h2
  omega
theorem add64 (n y : Nat) : (Upd.atom (.alu (.add 64)) [y] 8).eval (.num n) = some (.num ((n + y) % 2 ^ (8 * 8))) := by
  change some (Val.num ((n % 2 ^ 64 + y) % 2 ^ 64 % 2 ^ 64)) = _
  congr 2; omega
/-- An expert's rows are those that the blocks count. -/
theorem rowsOf_blocks {C : Call} {n e : Nat} (hn : n ≤ 17280) : ∑ c ∈ Finset.range 148, (cellRows C n c e).card = rowsOf C n e := by
  have h1 : rowsOf C n e = ((Finset.range n).filter fun r => C.expert r = e).card := by
    unfold rowsOf
    rw [List.countP_eq_length_filter, Finset.card_def]
    change _ = Multiset.card (Multiset.filter _ (Multiset.range n))
    rw [Multiset.range, Multiset.filter_coe, Multiset.coe_card]
    congr 1
  rw [h1, Finset.card_eq_sum_card_fiberwise (f := fun r => r / 128) (t := Finset.range 148) fun r hr => ?_]
  · refine Finset.sum_congr rfl fun c _ => congrArg _ ?_
    ext r; rw [mem_rowsAt]; simp only [Finset.mem_filter, Finset.mem_range]; tauto
  · have : r < n := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hr)).1
    exact Finset.mem_coe.2 (Finset.mem_range.2 (by change r / 128 < 148; omega))
theorem once292 : onceOk len [292] [(293, len)] = true ∧ onceOk len [306] [(307, len)] = true := by decide +kernel
theorem last_test : line 296 = (some (210, true), .bra 307) ∧ look (bankAt 296) 210 = some (.binary (.setp .ne 64 false) (.binary (.and 64) (.var 2436) (.lit 18446744069414584320)) (.lit 631360192512)) := by decide +kernel

namespace World
/-- The word of expert `e` in the table that begins at byte `o`. -/
abbrev exw (k : KLaunch) (o e : Nat) : List Loc := gl k (bufA k + o + 8 * e) 8
theorem exw_at (W : World k d C) {o e : Nat} (h : o + 8 * e + 8 ≤ 371311872) : (exw k o e).length = 8 ∧ ∀ i < 8, ∃ l, (exw k o e)[i]? = some l ∧ k.allocLoc 1 (bufA k + (o + 8 * e + i)) = some l := by
  obtain ⟨h1, h2⟩ := gl_at W (v := bufA k + o + 8 * e) (w := 8) (by omega) (by omega)
  refine ⟨h1, fun i hi => ?_⟩
  obtain ⟨l, h3, h4⟩ := h2 i hi
  exact ⟨l, h3, by rw [show bufA k + (o + 8 * e + i) = bufA k + o + 8 * e + i by omega]; exact h4⟩
theorem exw_mem {o e : Nat} {l : Loc} (h : l ∈ exw k o e) : ∃ i < 8, k.allocLoc 1 (bufA k + (o + 8 * e + i)) = some l := by
  obtain ⟨i, h1, h2⟩ := mem_gl h
  exact ⟨i, h1, by rw [show bufA k + (o + 8 * e + i) = bufA k + o + 8 * e + i by omega]; exact h2⟩
theorem exw_bits (W : World k d C) {o e : Nat} : ∀ l ∈ exw k o e, (W.H.space l).bits = 8 := fun l hl => by
  obtain ⟨i, -, h⟩ := exw_mem hl
  obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he
  obtain ⟨_, A, _, _, _, rfl⟩ := allocLoc_byte h
  rw [hsp]; rfl

/-- A read that finds none but the launch's first bytes there finds 0. -/
theorem fresh_word (W : World k d C) {r : W.E} {o e : Nat} (ho : 28 ≤ o ∧ o + 8 * e + 8 ≤ 155357952) (hr : W.H.Reads r) (hf : W.H.fp r = exw k o e) (hi : ∀ w l, W.H.rf w l r → W.H.IsInit w) : W.H.rv r = .num 0 := by
  obtain ⟨n, hn⟩ := head_read W hr fun l hl => by
    unfold Exec.In at hl; rw [hf] at hl
    obtain ⟨i, h1, h2⟩ := exw_mem hl
    exact ⟨o + 8 * e + i, by omega, h2⟩
  have hlt := W.ha.rv_num_lt hr hn
  rw [hf, width_sum (exw_bits W), (exw_at W (by omega)).1] at hlt
  have : n ≤ 0 := byte_le (w := 8) (by rw [show (256 : Nat) ^ 8 = 2 ^ (8 * 8) by norm_num]; exact hlt) fun i hi' => by
    left
    obtain ⟨e', l, hrf, hal, h1 | ⟨t, j, j', b, rc, h1, -⟩⟩ := byte_from W hf hr hn (by omega) (by omega) hi'
    · have hz := KLaunch.Holds.init W.set.admits (W.set.host.words.2 (o + 8 * e + i) (by omega) (by omega)) (j := 0) (l := l) (by decide) (by
        rw [show inBuffer k (o + 8 * e + i) + 0 = bufA k + o + 8 * e + i by unfold inBuffer; change bufA k + _ + 0 = _; omega]; exact hal)
      rw [h1.2 _ hz]; simp
    · exact absurd (hi e' l hrf) (not_init_own h1)
  rw [hn, Nat.le_zero.1 this]

/-- Block `W.H.ctaOf a` tells its count of expert `e`, line 292. -/
def Tells (W : World k d C) (e : Nat) (a : W.E) : Prop := ∃ (t : Thread k) (i : Nat) (u : Val), W.pc t i = 292 ∧ wp t = 0 ∧ ln t = e ∧ e < 16 ∧ t.1.val = W.H.ctaOf a ∧
  W.H.ev a = .own t (t, i) 0 (.acc ⟨exw k 768 e, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 64)) [(cellRows C (rows k) (W.H.ctaOf a) e).card + 4294967296] 8) (some .ret) u⟩)
/-- What it adds. -/
noncomputable def tellAdd (W : World k d C) (e : Nat) (a : W.E) : Nat := (cellRows C (rows k) (W.H.ctaOf a) e).card + 4294967296

theorem tells_at {t : Thread k} {i j : Nat} {y : Ev Loc} {a : W.E} (h : W.H.ev a = .own t (t, i) j y) (hpc : W.pc t i = 292) : Tells W (ln t) a := by
  have hi := ev_len h
  have hp := past_of h
  obtain ⟨h1, h2, -⟩ := few_at hi hp (by rw [hpc]; decide)
  obtain ⟨u, pk, h3, -⟩ := at292 hi hp hpc
  obtain ⟨rfl, rfl⟩ := rec_one h (List.getElem?_eq_getElem hi) (by rw [h3])
  have hc := cta_own h
  exact ⟨t, i, u, hpc, h1, rfl, h2, hc.symm, by rw [hc]; exact h⟩
theorem Tells.facts {e : Nat} {a : W.E} (h : Tells W e a) : ¬W.H.IsInit a ∧ W.H.Reads a ∧ W.H.Writes a ∧ W.H.fp a = exw k 768 e ∧ W.H.ctaOf a < 148 ∧ ∀ n, W.H.rv a = .num n → W.H.wv a = .num ((n + tellAdd W e a) % 2 ^ (8 * (exw k 768 e).length)) := by
  obtain ⟨t, i, u, -, -, -, h4, h5, h⟩ := h
  refine ⟨not_init_own h, by simp [Exec.Reads, Exec.acc?, h, Op.reads], by simp [Exec.Writes, Exec.acc?, h, Op.writes], by simp only [Exec.fp, h, Ev.fp], h5 ▸ W.set.cta t, fun n hn => ?_⟩
  obtain rfl : u = .num n := by simpa [Exec.rv, Exec.acc?, h, Op.rv?, Op.mapR] using hn
  rw [(exw_at W (by omega)).1, show W.H.wv a = ((Upd.atom (.alu (.add 64)) [tellAdd W e a] 8).eval (.num n)).getD (.num n) by simp only [Exec.wv, h, Exec.acc?, Op.rmw_mapR]; rfl, add64]; rfl
/-- What a lane of the count does before its line 348 is before what clears. -/
theorem fore_aft {x w : W.E} {t u : Thread k} {i j i' j' : Nat} {y y' : Ev Loc} (hx : W.H.ev x = .own t (t, i) j y) (hw : W.H.ev w = .own u (u, i') j' y') (hf : Fore W t i) (ha : Aft W u i') (c1 : W.H.tcgen05 x = false) (c2 : W.H.tcgen05 w = false) (p1 : W.H.proxy x = .generic) (p2 : W.H.proxy w = .generic) : W.H.Cause x w :=
  W.ha.base_cause (grid_cross hx hw hf ha c1 c2) p1 p2
theorem fore_low {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hw : wp t < 4) (h : W.pc t i < 364) : Fore W t i := by
  unfold Fore
  rw [ite_eq_left hw]
  have := lap_at ct1 (by decide) hi (a := 0) (by simp only [tab]; rw [show (Nat.ble 0 (W.pc t i) && Nat.blt (W.pc t i) 365) = true by rw [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, decide_eq_true_eq]; omega]; rfl)
  refine ⟨by omega, fun hm => ?_⟩
  change W.pc t i ∈ [364, 577, 2758, 5430] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega
theorem tells_src {e : Nat} {a w : W.E} {l : Loc} (ha : Tells W e a) (hrf : W.H.rf w l a) : W.H.IsInit w ∨ Tells W e w := by
  obtain ⟨hw, -, hwl, hal⟩ := W.ha.wf.rf_wf _ _ _ hrf
  by_cases hi : W.H.IsInit w
  · exact .inl hi
  right
  obtain ⟨t, i, u, h1, h2, h3, h4, h5, h6⟩ := ha
  simp only [Exec.In, Exec.fp, h6, Ev.fp] at hal
  obtain ⟨q, hq, hl⟩ := exw_mem hal
  obtain ⟨t', i', j', b, g1, g2, g3, ⟨g4, g5, g6⟩ | ⟨g4, g5, g6⟩ | g4⟩ := tell_write hwl hi hw hl (by omega)
  · rw [show e = ln t' by omega]; exact tells_at g1 g4
  · omega
  · exact (W.ha.not_cause_rf hrf (fore_aft h6 g1 (fore_low (ev_len h6) (by omega) (by omega)) g4 (by simp [Exec.tcgen05, h6]) g2 (proxy_own h6 (by simp)) g3)).elim

open Classical in
noncomputable def tellers (W : World k d C) (e : Nat) : Finset W.E := W.he.finite_noninitial.toFinset.filter (Tells W e)
open Classical in
theorem mem_tellers {e : Nat} {a : W.E} : a ∈ tellers W e ↔ Tells W e a := by
  unfold tellers
  rw [Finset.mem_filter, Set.Finite.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨h.facts.1, h⟩⟩
/-- A block tells an expert's count once. -/
theorem tells_inj {e : Nat} {a b : W.E} (ha : Tells W e a) (hb : Tells W e b) (h : W.H.ctaOf a = W.H.ctaOf b) : a = b := by
  obtain ⟨t, i, u, h1, h2, h3, h4, h5, h6⟩ := ha
  obtain ⟨t', i', u', g1, g2, g3, g4, g5, g6⟩ := hb
  obtain rfl := thr_ext (h5.trans (h.trans g5.symm)) (h2.trans g2.symm) (h3.trans g3.symm)
  obtain rfl := only_once once292.1 (ev_len h6) (ev_len g6) h1 g1
  have hi := ev_len h6
  obtain ⟨u, pk, h7, -⟩ := at292 hi (past_of h6) h1
  exact own_one (List.getElem?_eq_getElem hi) (by rw [h7]; rfl) h6 g6
theorem gpu_atomic {a b : W.E} {t u : Thread k} {r r' : Thread k × Nat} {j j' : Nat} {fp : List Loc} {x y : Op Empty .thread} (ha : W.H.ev a = .own t r j (.acc ⟨fp, x⟩)) (hb : W.H.ev b = .own u r' j' (.acc ⟨fp, y⟩)) (hx : x.scope? = some .gpu ∨ x.scope? = some .sys) (hy : y.scope? = some .gpu ∨ y.scope? = some .sys) : W.H.AtomicWith a b := by
  have s : ∀ {e : W.E} {t r j z}, W.H.ev e = .own t r j (.acc ⟨fp, z⟩) → (z.scope? = some .gpu ∨ z.scope? = some .sys) → ∀ f, W.H.ScopeIncludes e f := fun h hz f => by
    rcases hz with hz | hz <;> simp [ScopeIncludes, Exec.scope?, Exec.acc?, h, hz]
  exact .inl (MorallyStrong.of_acc ha hb (.inr ⟨s ha hx _, s hb hy _⟩) (by rintro v rfl; rcases hx with h | h <;> cases h) (by rintro v rfl; rcases hy with h | h <;> cases h))

theorem tell_tally (W : World k d C) {e : Nat} (he : e < 16) : W.H.Tally (exw k 768 e) W.H.IsInit (tellers W e) 0 (tellAdd W e) where
  ne h := by have := (exw_at W (o := 768) (e := e) (by omega)).1; rw [h] at this; cases this
  bits := exw_bits W
  base w hw a ha hco := by
    have f := (mem_tellers.1 ha).facts
    exact W.ha.co_cycle hco (W.ha.wf.co_init _ _ hw f.2.2.1 (let ⟨l, h1, h2⟩ := (W.ha.wf.co_wf _ _ hco).2.2; ⟨l, h2, h1⟩) fun h => f.1 (h ▸ hw))
  start r hr hf hs := by rw [fresh_word W (by omega) hr hf hs, Nat.zero_mod]
  rmw a ha := let f := (mem_tellers.1 ha).facts; ⟨f.2.1, f.2.2.1, f.2.2.2.1⟩
  step a ha := (mem_tellers.1 ha).facts.2.2.2.2.2
  atomic a ha b hb := by
    obtain ⟨t, i, u, -, -, -, -, -, h⟩ := mem_tellers.1 ha
    obtain ⟨t', i', u', -, -, -, -, -, h'⟩ := mem_tellers.1 hb
    exact gpu_atomic h h' (.inl rfl) (.inl rfl)
  src a ha w l hrf := (tells_src (mem_tellers.1 ha) hrf).imp_right mem_tellers.2

open Classical in
/-- **Who reads 147 in the upper half is the last**, and has with its own count all of them. -/
theorem last_told {e n : Nat} (he : e < 16) {a : W.E} (ha : Tells W e a) (hn : W.H.rv a = .num n) (h : n / 2 ^ 32 = 147) :
    (n + (cellRows C (rows k) (W.H.ctaOf a) e).card) % 2 ^ 32 = rowsOf C (rows k) e ∧ ∀ b, Tells W e b → b = a ∨ W.H.co b a := by
  have hA := mem_tellers.2 ha
  have hb := (tell_tally W he).before W.ha a hA
  rw [hn, (exw_at W (by omega)).1, Nat.zero_add] at hb
  have hb := Val.num.inj hb
  have hinj : Set.InjOn W.H.ctaOf (tellers W e : Set W.E) := fun x hx y hy h => tells_inj (mem_tellers.1 (Finset.mem_coe.1 hx)) (mem_tellers.1 (Finset.mem_coe.1 hy)) h
  have hsub : (tellers W e).image W.H.ctaOf ⊆ Finset.range 148 := fun c hc => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
    exact Finset.mem_range.2 (mem_tellers.1 hx).facts.2.2.2.2.1
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hle
  obtain ⟨F, hF⟩ : ∃ F, F = (tellers W e).filter (W.H.co · a) := ⟨_, rfl⟩
  have hFs : F ⊆ tellers W e := hF ▸ Finset.filter_subset _ _
  have hFa : a ∉ F := fun h => by rw [hF] at h; exact W.ha.wf.co_irrefl a (Finset.mem_filter.1 h).2
  have hins : insert a F ⊆ tellers W e := Finset.insert_subset hA hFs
  have hc1 := Finset.card_le_card hins
  rw [Finset.card_insert_of_notMem hFa] at hc1
  have hsum : ∑ b ∈ F, tellAdd W e b = ∑ b ∈ F, (cellRows C (rows k) (W.H.ctaOf b) e).card + F.card * 4294967296 := by
    unfold tellAdd; rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hS : ∑ b ∈ F, (cellRows C (rows k) (W.H.ctaOf b) e).card ≤ F.card * 128 := by
    have := Finset.sum_le_card_nsmul F (fun b => (cellRows C (rows k) (W.H.ctaOf b) e).card) 128 fun _ _ => rowsAt_card
    simpa using this
  have hb : n = (∑ b ∈ F, tellAdd W e b) % 2 ^ (8 * 8) := by rw [hF]; convert hb
  rw [hsum] at hb
  generalize hS' : ∑ b ∈ F, (cellRows C (rows k) (W.H.ctaOf b) e).card = S at hb hS
  have hF147 : F.card = 147 ∧ n % 2 ^ 32 = S := by omega
  have hall : insert a F = tellers W e := Finset.eq_of_subset_of_card_le hins (by rw [Finset.card_insert_of_notMem hFa]; omega)
  have himg : (tellers W e).image W.H.ctaOf = Finset.range 148 := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj, Finset.card_range, ← hall, Finset.card_insert_of_notMem hFa]; omega)
  have hR := (out_room W).2.2.2
  have htot : S + (cellRows C (rows k) (W.H.ctaOf a) e).card = rowsOf C (rows k) e := by
    rw [← rowsOf_blocks hR, ← himg, Finset.sum_image hinj, ← hall, Finset.sum_insert hFa, hS', Nat.add_comm]
  have := (rowsAt_card (C := C) (n := rows k) (c := W.H.ctaOf a) (e := e))
  refine ⟨by omega, fun b hb => ?_⟩
  have hb := mem_tellers.2 hb
  rw [← hall] at hb
  rcases Finset.mem_insert.1 hb with h | h
  · exact .inl h
  · rw [hF] at h; exact .inr (Finset.mem_filter.1 h).2

/-- **A lane past line 296 is of the last block to tell**, and holds its expert's total. -/
theorem total_held (W : World k d C) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 304 ∨ W.pc t i = 306) :
    (W.ρ t i 2436 + W.ρ t i 2396) % 2 ^ 32 = rowsOf C (rows k) (ln t) ∧ ∃ a, Tells W (ln t) a ∧ W.H.ctaOf a = t.1 ∧ ∀ b, Tells W (ln t) b → b = a ∨ W.H.co b a := by
  obtain ⟨l292, -, -, h292, h304, h306⟩ := tell_lines
  have hh : headOf (W.pc t i) = 278 ∧ 292 < W.pc t i ∧ 296 < W.pc t i ∧ W.pc t i ≤ 306 := by rcases hpc with h | h <;> rw [h] <;> omega
  obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi rfl (q := 292) (by omega) hh.2.1
  have hlt := (W.way t).pc_lt hi
  obtain ⟨h1, h2, -⟩ := few_at hi hp (by rcases hpc with h | h <;> rw [h] <;> decide)
  obtain ⟨u, pk, h3, h4⟩ := at292 m1 (hp.mono m2.le) m3
  obtain ⟨a, ha⟩ := hp _ m2 ((own_of (List.getElem?_eq_getElem m1)).2 (by rw [h3]; rfl) : ownAt W.runs t _ 0 0 = some _)
  have hT := tells_at ha m3
  have hca := cta_own ha
  obtain ⟨n, hn⟩ : ∃ n, W.H.rv a = .num n := ⟨_, (tell_tally W h2).before W.ha a (mem_tellers.2 hT)⟩
  have hlt64 := W.ha.rv_num_lt hT.facts.2.1 hn
  rw [hT.facts.2.2.2.1, width_sum (exw_bits W), (exw_at W (by omega)).1] at hlt64
  have hu : u = .num n := by simpa [Exec.rv, Exec.acc?, ha, Op.rv?, Op.mapR] using hn
  have hv : W.ρ t i 2436 = n := by
    rw [show (2436 : Nat) = ans 292 0 from rfl, m4 0 (by decide), l292]
    change ((W.st t _).regs 208).getD 0 = _
    rw [h4, hu, Option.getD_some]; exact Nat.mod_eq_of_lt hlt64
  have hc := (W.way t).passed1 (i := i) (p := W.pc t i) (q := 296) (r := 210) (u := 307) hi.le rfl hlt (by change headOf (W.pc t i) ≤ _; omega) hh.2.2.1 last_test.1 last_test.2 (by rcases hpc with h | h <;> rw [h] <;> decide)
  simp only [Term.eval, op_ne, op_and, hv] at hc
  have h147 := high_half (by by_contra h; rw [ite_eq_left h] at hc; cases hc) hlt64
  obtain ⟨g1, g2⟩ := last_told h2 hT hn h147
  rw [hca] at g1
  refine ⟨?_, a, hT, hca, g2⟩
  rw [hv, count_held hi hp (by rcases hpc with h | h <;> rw [h] <;> decide)]; exact g1
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.total_held
