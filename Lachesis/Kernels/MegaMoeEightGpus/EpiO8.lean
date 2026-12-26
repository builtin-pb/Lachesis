import Kernels.MegaMoeEightGpus.EpiO7
import Kernels.MegaMoeEightGpus.OwnBar

/-! # The epilogue's own shared memory is safe -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t : Thread k}

theorem of_one {e : W.E} {t t' : Thread k} {i i' : Nat} (h : W.Of e t i) (h' : W.Of e t' i') : t = t' ∧ i = i' := by
  obtain ⟨i0, j, y, h1, h2⟩ := h
  obtain ⟨i0', j', y', h1', h2'⟩ := h'
  have key : i0 = i0' := by
    rcases h2 with rfl | h2 <;> rcases h2' with rfl | h2'
    · rfl
    · unfold Exec.issueOf at h2'; rw [h1] at h2'; cases h2'
    · unfold Exec.issueOf at h2; rw [h1'] at h2; cases h2
    · rw [h2] at h2'; exact Option.some.inj h2'
  subst key
  rw [h1] at h1'; cases h1'; exact ⟨rfl, rfl⟩
theorem of_not_init {e : W.E} {i : Nat} (h : W.Of e t i) : ¬W.H.IsInit e := by
  rintro ⟨l, v, he⟩
  obtain ⟨i0, j, y, h1, h2⟩ := h
  rcases h2 with rfl | h2
  · rw [he] at h1; cases h1
  · unfold Exec.issueOf at h2; rw [he] at h2; cases h2

/-- A lane behind the block's last barrier but one has come to two of that kind. -/
theorem two_past {i : Nat} (hi : i ≤ (W.runs t).length) (hn : cnt (W.st t) 5803 i = 1) : 2 ≤ cntL (barLs 1) (W.st t) i := by
  obtain ⟨j, g1, g2, g3, -⟩ := (W.way t).last_visit hn
  have g2 : W.pc t j = 5803 := g2
  have h2 := (W.way t).pot lastT1 (i := j) (by omega) (a := 1) (by change W.pc t j < tlen; rw [g2]; decide) (by change tab _ (W.pc t j) = _; rw [g2]; decide)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h2
  have h3 : cntL (barLs 1) (W.st t) j = 1 := by
    change cntL [530, 784, 3278, 5803] _ _ = 1
    rw [Epi.cntL_cons (by decide), Epi.cntL_cons (by decide), Epi.cntL_cons (by decide), Epi.cntL_cons (by decide), Epi.cntL_nil]; omega
  have h4 := cntL_mono (L := barLs 1) (st := W.st t) (show j + 1 ≤ i from g1)
  rw [cntL_step, h3, ite_eq_left (show (W.st t j).pc ∈ barLs 1 by rw [show (W.st t j).pc = 5803 from g2]; decide)] at h4; omega

/-- A thread that has passed one more of a barrier's lines has been there. -/
theorem came_bar {b : Fin 16} {n : Nat} : ∀ {i : Nat}, n < cntL (barLs b) (W.st t) i → ∃ j < i, W.pc t j ∈ barLs b ∧ cntL (barLs b) (W.st t) j = n
  | 0, h => by cases h
  | i + 1, h => by
    by_cases h1 : n < cntL (barLs b) (W.st t) i
    · obtain ⟨j, h2, h3⟩ := came_bar h1; exact ⟨j, by omega, h3⟩
    · rw [cntL_step] at h
      by_cases h2 : (W.st t i).pc ∈ barLs b
      · rw [ite_eq_left h2] at h; exact ⟨i, by omega, h2, by omega⟩
      · rw [ite_eq_right h2] at h; omega

namespace Use
variable {c o : Nat} {e e' : W.E} {t t' : Thread k} {i i' p p' kd kd' r r' : Nat} {a a' : Int}

theorem kind7 (U : Use W c o e t i p kd r a) (h : ¬kd < 7) : kd = 7 := by have := U.kind.1; omega
/-- A use is of its record. -/
theorem of (U : Use W c o e t i p kd r a) : W.Of e t i := by
  by_cases h : kd < 7
  · obtain ⟨j, y, h1, -⟩ := U.ordinary h; exact ⟨e, j, y, h1, .inl rfl⟩
  · obtain ⟨-, i0, ls, v, h1, h2, -⟩ := U.cp (U.kind7 h)
    exact ⟨i0, _, _, h1, .inr (by simp [Exec.issueOf, h2])⟩
theorem old (U : Use W c o e t i p kd r a) : cnt (W.st t) 5803 i = 0 ∧ cntL (barLs 1) (W.st t) i = 1 := not_last U.lt.le (by rw [U.pc]; exact U.seg)
theorem no_store (U : Use W c o e t i p 7 r a) : ¬W.H.Writes e := by
  obtain ⟨-, i0, ls, v, -, h2, -⟩ := U.cp rfl
  simp [Exec.Writes, Exec.acc?, h2, Op.mapR, Op.writes]
theorem writes (U : Use W c o e t i p kd r a) : W.H.Writes e ↔ puts kd = true := by
  by_cases h : kd < 7
  · obtain ⟨-, n, -, -, -, y, h1, h2⟩ := U.own h
    rcases h2 with ⟨h2, z, rfl⟩ | ⟨h2, v, rfl⟩ <;> rw [h2] <;> simp [Exec.Writes, Exec.acc?, h1, Op.mapR, Op.writes]
  · obtain rfl := U.kind7 h
    exact ⟨fun h => (U.no_store h).elim, fun h => by cases h⟩
/-- What it writes is a number, and it is no barrier's. -/
theorem data (U : Use W c o e t i p kd r a) : W.H.Data e ∧ (W.H.Writes e → ∃ n, W.H.wv e = .num n) ∧ W.H.originCta e = (k.κ.val, c) := by
  by_cases h : kd < 7
  · obtain ⟨-, n, -, -, -, y, h1, h2⟩ := U.own h
    have hc : W.H.originCta e = (k.κ.val, c) := by unfold Exec.originCta; rw [h1]; dsimp only; rw [cta_own h1, U.cta]
    rcases h2 with ⟨-, z, rfl⟩ | ⟨-, v, rfl⟩
    · exact ⟨by simp [Data, Exec.obj, Exec.strong, Exec.acc?, Exec.scope?, h1, Op.mapR, Op.obj, Op.scope?, Op.defined], fun _ => ⟨z, by simp [Exec.wv, Exec.acc?, h1, Op.mapR]⟩, hc⟩
    · exact ⟨Data.read h1, fun hw => by simp [Exec.Writes, Exec.acc?, h1, Op.mapR, Op.writes] at hw, hc⟩
  · obtain rfl := U.kind7 h
    obtain ⟨-, i0, ls, v, h1, h2, -⟩ := U.cp rfl
    refine ⟨?_, fun hw => (U.no_store hw).elim, ?_⟩
    · simp [Data, Exec.obj, Exec.strong, Exec.acc?, Exec.scope?, h2, Op.mapR, Op.obj, Op.scope?, Exec.Reads, Exec.rv, Op.rv?, Op.reads, Op.defined]
      rintro n rfl; rfl
    · unfold Exec.originCta; rw [h2]; dsimp only; rw [cta_own h1, U.cta]

/-- **A store and another use are ordered.** -/
theorem ordered (U : Use W c o e t i p kd r a) (U' : Use W c o e' t' i' p' kd' r' a') (hw : W.H.Writes e) (hne : e ≠ e') : W.H.Cause e e' ∨ W.H.Cause e' e := by
  have hw := U.writes.1 hw
  have pk : ∀ kd < 8, puts kd = true → kd < 7 := by decide
  have hk := pk _ U.kind.1 hw
  by_cases h : kd' < 7
  · obtain ⟨-, -, -, -, g1⟩ := U.ordinary hk
    obtain ⟨-, -, -, -, g2⟩ := U'.ordinary h
    exact (U.own_order U' hw h hne).imp (fun h => W.ha.base_cause h g1 g2 (U.address.trans U'.address.symm)) fun h => W.ha.base_cause h g2 g1 (U'.address.trans U.address.symm)
  · obtain rfl := U'.kind7 h
    rcases Nat.lt_trichotomy (tk W t i) (tk W t' i') with h1 | h1 | h1
    · exact .inl (U.into_copy U' hw (.inl h1))
    · obtain ⟨g1, g2⟩ := U.one_kind U' h1
      rcases lt_trichotomy a a' with h2 | h2 | h2
      · exact .inl (U.into_copy U' hw (.inr ⟨h1, g2.symm, h2⟩))
      · exfalso
        obtain ⟨h3, -⟩ := who_low (g := (wp t' - 8) / 4) (by have := U'.warp; omega) U'.kind.2 (U'.cp rfl).1
        obtain ⟨n, h4⟩ := (U.tells hk).1 hw
        rw [show two kd = false from g1] at h4
        rw [h4] at h3
        obtain rfl : kd = 5 := h3
        have p1 : a % 2 = 1 := U.facts.2.2.2.1
        have p2 : a' % 2 = 0 := U'.facts.2.2.2.1
        omega
      · exact .inr (U.out_of_copy U' hw (.inr ⟨h1.symm, g2.symm, h2⟩))
    · exact .inr (U.out_of_copy U' hw (.inl h1))

/-- **A read has a store before it.** -/
theorem covered (TN : ToldAll W) (U : Use W c o e t i p kd r a) (hr : W.H.Reads e) : ∃ (x : W.E) (u : Thread k) (j p' kd' r' : Nat), Use W c o x u j p' kd' r' (a - 1) ∧ W.H.Writes x ∧ x ≠ e ∧ W.H.Cause x e := by
  have hw : puts kd = false := by
    cases h : puts kd with
    | false => rfl
    | true =>
      exfalso
      have pk : ∀ kd < 8, puts kd = true → kd < 7 := by decide
      obtain ⟨-, n, -, -, -, y, h1, h2⟩ := U.own (pk _ U.kind.1 h)
      rcases h2 with ⟨-, z, rfl⟩ | ⟨h2, -⟩
      · simp [Exec.Reads, Exec.acc?, h1, Op.mapR, Op.reads] at hr
      · rw [h] at h2; cases h2
  obtain ⟨x, u, j, p', kd', r', V, h1, h2⟩ := U.fed TN hw
  have hwx := V.writes.2 h1
  have hne : x ≠ e := by rintro rfl; have := U.writes.1 hwx; rw [hw] at this; cases this
  refine ⟨x, u, j, p', kd', r', V, hwx, hne, ?_⟩
  have hh := (V.one_kind U h2).2
  by_cases h : kd < 7
  · have pk : ∀ kd < 8, puts kd = true → kd < 7 := by decide
    obtain ⟨_, _, g1, g2, g3⟩ := V.ordinary (pk _ V.kind.1 h1)
    obtain ⟨_, _, g1', g2', g3'⟩ := U.ordinary h
    exact W.ha.base_cause (later_in g1 g1' (V.cta.trans U.cta.symm) U.warp V.warp (by rw [V.pc]; exact V.seg) (by rw [U.pc]; exact U.seg) (by rw [V.pc]; exact V.facts.2.2.2.2.1) (by rw [V.pc]; exact V.facts.2.2.2.2.2.1) g2 g2' (.inr ⟨h2, hh.symm, by omega⟩)) g3 g3' (V.address.trans U.address.symm)
  · obtain rfl := U.kind7 h
    exact V.into_copy U h1 (.inr ⟨h2, hh.symm, by omega⟩)

/-- What a copy has started is done for whoever is behind the last barrier but one. -/
theorem copy_over {i0 : W.E} {t t' : Thread k} {i i' j' p : Nat} {y' : Ev Loc} (h0 : W.H.ev i0 = .own t (t, i) 0 (.issue .bulkGroup)) (hpc : W.pc t i = p) (hm : p ∈ rowCp) (hw : 8 ≤ wp t ∧ wp t < 16) (hs : (tab segT p).isSome) (he : W.H.ev e' = .own t' (t', i') j' y') (hc : t.1.val = t'.1.val) (hw' : 8 ≤ wp t') (hn : cnt (W.st t') 5803 i' = 1) (ht : W.H.tcgen05 e' = false) {x : W.E} (hx : W.H.issueOf x = some i0) (hob : W.H.obj x = false) : W.H.BaseCause x e' := by
  have hil' : i' < (W.runs t').length := by obtain ⟨_, n, rc, g1, g2, -⟩ := own_pos he; cases g1; exact (List.getElem?_eq_some_iff.1 g2).1
  have hil : i < (W.runs t).length := by obtain ⟨_, n, rc, g1, g2, -⟩ := own_pos h0; cases g1; exact (List.getElem?_eq_some_iff.1 g2).1
  have h2 := two_past hil'.le hn
  have wb : ∀ {w : Nat}, 8 ≤ w ∧ w < 16 → w ∈ barW (1 : Fin 16).val := fun h => by
    change _ ∈ [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hwt' : 8 ≤ wp t' ∧ wp t' < 16 := ⟨hw', W.wp_lt t'⟩
  obtain ⟨iu, l1, l2, l3, l4⟩ := bar_all (b := 1) (n := 1) he hc (wb hw) (wb hwt') (by change 1 < cntL (barLs 1) _ _; omega)
  change W.pc t iu ∈ barLs 1 at l3
  change cntL (barLs 1) _ _ = 1 at l4
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨-, k1⟩ := not_last hil.le (by rw [hpc]; exact ha)
  have hlt : i < iu := by
    by_contra hx
    rcases Nat.lt_or_eq_of_le (Nat.not_lt.1 hx) with h | h
    · have h3 := cntL_mono (L := barLs 1) (st := W.st t) (show iu + 1 ≤ i from h)
      rw [cntL_step, ite_eq_left (show (W.st t iu).pc ∈ barLs 1 from l3)] at h3; omega
    · rw [h, hpc] at l3
      have : ∀ p ∈ rowCp, p ∉ barLs 1 := by decide
      exact this _ hm l3
  have hT : tk W t i < tk W t iu := by
    refine Nat.lt_of_le_of_ne (cntL_mono hlt.le) fun h => ?_
    have h5 := first_until l1 (by rw [hpc]; exact (cp_lines p hm).1) hlt.le h.symm iu hlt.le le_rfl
    have : ∀ q ∈ barLs 1, within firstL q = false := by decide
    rw [this _ l3] at h5; cases h5
  obtain ⟨im, m1, m2, m3⟩ := came_bar (b := 2) hT
  obtain ⟨iw, n1, n2, w, n3, -, n5, n6⟩ := drained h0 hpc hm (by omega) (l2.mono m1.le) m2 m3
  have k2 : cntL (barLs 1) (W.st t) iw = 1 := by
    have h5 := cntL_mono (L := barLs 1) (st := W.st t) n5.le
    have h6 := cntL_mono (L := barLs 1) (st := W.st t) (show iw ≤ iu by omega)
    omega
  exact (n6 x hx hob).reach.path (bar_cross (b := 1) n3 he hc (wb hw) (wb hwt') (by rw [n2]; decide) (by change cntL (barLs 1) _ _ < cntL (barLs 1) _ _; omega) (by simp [Exec.tcgen05, n3]) ht)

theorem over (U : Use W c o e t i p kd r a) {j' : Nat} {y' : Ev Loc} (he : W.H.ev e' = .own t' (t', i') j' y') (hc : t'.1.val = c) (hw' : 8 ≤ wp t') (hn : cnt (W.st t') 5803 i' = 1) (ht : W.H.tcgen05 e' = false) : W.H.BaseCause e e' := by
  by_cases h : kd < 7
  · obtain ⟨_, _, g1, g2, -⟩ := U.ordinary h
    exact (all_over g1 he (U.cta.trans hc.symm) ⟨hw', W.wp_lt t'⟩ U.warp (by rw [U.pc]; exact U.seg) hn g2 ht).reach
  · obtain rfl := U.kind7 h
    obtain ⟨-, i0, ls, v, h1, h2, -⟩ := U.cp rfl
    exact copy_over h1 U.pc (inB_iff.1 (by simpa using List.all_eq_true.1 cp_mem _ U.mem)) U.warp (by rw [U.seg]; rfl) he (U.cta.trans hc.symm) hw' hn ht (by simp [Exec.issueOf, h2]) (by simp [Exec.obj, Exec.acc?, h2, Op.mapR, Op.obj])
end Use

/-- **The rows' buffer and the scales, in the first use of these bytes.** -/
theorem safe_old (TN : ToldAll W) {c o : Nat} (h1 : 30720 ≤ o) (h2 : o < 47104) : SafeOld W c o := by
  have ho : Ours o := .inl ⟨h1, h2⟩
  have get : ∀ {e : W.E}, Old W e → W.H.IsMemOp e → W.H.In e (sm k c o) → ∃ t i p kd r a, Use W c o e t i p kd r a := fun {e} h hm hl => by
    obtain ⟨t, i, h3, h4⟩ := h
    exact use_of TN hl (of_not_init h3) hm ho (.inl fun t' i' h5 => by obtain ⟨rfl, rfl⟩ := of_one h3 h5; exact h4)
  refine ⟨fun {e} h hm hl => ?_, fun {a b} ha hb hne hw hm hl hl' _ => ?_, fun {e} h hr hl => ?_, fun _ {e} h hrem => ?_, fun {a e t i j y} h hm hl hc hw hn he ht => ?_⟩
  · obtain ⟨t, i, p, kd, r, a, U⟩ := get h hm hl
    exact ⟨U.data.1.1, U.data.1.2.2, fun hw _ => U.data.2.1 hw⟩
  · obtain ⟨_, _, _, _, _, _, U⟩ := get ha (.inr hw) hl
    obtain ⟨_, _, _, _, _, _, V⟩ := get hb hm hl'
    exact (U.ordered V hw hne).elim (fun h => .inr (.inl h)) fun h => .inr (.inr (.inl h))
  · obtain ⟨_, _, _, _, _, _, U⟩ := get h (.inl hr) hl
    obtain ⟨x, u, j, _, _, _, V, g1, g2, g3⟩ := U.covered TN hr
    exact ⟨x, ⟨u, j, V.of, V.old.1⟩, g1, of_not_init V.of, V.on, g2, g3⟩
  · exfalso
    obtain ⟨hm, hl, -, hne⟩ := hrem
    obtain ⟨_, _, _, _, _, _, U⟩ := get h hm hl
    exact hne (U.data.2.2.trans (home_sm W c o).1.symm)
  · obtain ⟨_, _, _, _, _, _, U⟩ := get h hm hl
    exact U.over he hc hw hn ht

/-- **The epilogue's largest magnitudes.** -/
theorem safe_amp (TN : ToldAll W) : SafeSm W 228352 229376 := by
  intro c o h1 h2
  have ho : Ours o := .inr ⟨h1, h2⟩
  refine Protected.of_data (T := fun e => ∃ t i p kd r a, Use W c o e t i p kd r a) W.ha (fun hi hm hl => use_of TN hl hi hm ho (.inr (by omega))) ?_ (fun ⟨_, _, _, _, _, _, U⟩ => U.data.1) (fun ⟨_, _, _, _, _, _, U⟩ _ => U.data.2.2.trans (home_sm W c o).1.symm) (fun ⟨_, _, _, _, _, _, U⟩ hw => U.data.2.1 hw) ?_ ?_
  · intro w e _ _ hi hl
    exact init_sm hi hl
  · rintro e x ⟨_, _, _, _, _, _, U⟩ ⟨_, _, _, _, _, _, V⟩ - - hw hne -
    exact U.ordered V hw hne
  · rintro e ⟨_, _, _, _, _, _, U⟩ - hr
    obtain ⟨x, _, _, _, _, _, V, g1, g2, g3⟩ := U.covered TN hr
    exact ⟨x, ⟨_, _, _, _, _, _, V⟩, g1, V.on, g2, g3⟩
end Lachesis.MegaMoeEightGpus.Epi
