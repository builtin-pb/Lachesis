import Kernels.MegaMhc.Fed

/-! # What Norm reads of `y` is what the split copied there

A ticket is the only one to write its rows of `y` after their copy, and it loads every line before it stores it (`reads_first`), so a load's bytes come from the copy (`Ways.y_copied`). -/

namespace Lachesis.MegaMhc
open Front Flow Exec

/-- In a ticket's leg the store of a line of `y` comes after every load of it. -/
noncomputable def Tag.readsFirst (t : Tag) : Bool :=
  match t with
  | .tick p c => t.log.items.all fun it' => match it'.place with
    | some (.gl true _ a') => t.log.items.all fun it => Nat.blt it.o it'.o || match it.place with
      | some (.gl false _ a) => (List.range (partLen p)).all fun m' => [false, true].all fun z' => decide ((Glo.out (partAt p) m' z').term ≠ a') ||
          ((List.range (m' + 1)).all fun m => Nat.blt 2 (m' - m) || [false, true].all fun z => (!(z == z') && Nat.beq (c % 2) 0) || decide ((Glo.y (partAt p) m (512 * (m' - m)) z).term ≠ a))
      | _ => true
    | _ => true
  | _ => true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem reads_first : (Tag.all.all Tag.readsFirst) = true := by decide +kernel

/-- The load and the store of a byte of `y` in one leg are of one line. -/
theorem same_line {u : Who} (f : u.Fits) {j o v v' n n' : Nat} {x : Tag × Spot} (a : u.At j x) {g g' : Glo} (hg : (true, n, g) ∈ x.1.heap) (hg' : (false, n', g') ∈ x.1.heap) (hb : g.buf u = .y) (hb' : g'.buf u = .y)
    (hv : v < n) (hv' : v' < n') (ho : o = g.off u x.2 + v) (ho' : o = g'.off u x.2 + v') :
    ∃ p c m m' z z', x.1 = .tick p c ∧ g = .out (partAt p) m' z' ∧ g' = .y (partAt p) m (512 * (m' - m)) z ∧ m ≤ m' ∧ m' - m ≤ 2 ∧ m' < partLen p ∧ (z = z' ∨ c % 2 ≠ 0) := by
  have hl := f.l
  obtain ⟨t, a0⟩ := x
  rcases heap_stores hg (by rw [hb]; nofun) with ⟨_, _, _, rfl, -, i, -, rfl⟩ | ⟨_, _, _, _, rfl, -, rfl⟩ | ⟨_, _, _, _, _, rfl, -, _, -, _, -, rfl⟩ | ⟨_, rfl, -, rfl⟩ | ⟨p, c, rfl, rfl, m', hm', z', rfl⟩
  · simp [Glo.buf] at hb
  · simp [Glo.buf] at hb
  · simp [Glo.buf] at hb
  · simp only [Glo.buf] at hb; split_ifs at hb
  obtain ⟨-, m0, -, hgood, hp', hc, rfl⟩ := a
  have hpar : c % 2 = 0 ↔ 2 * pairOf u { u.done with tk := u.tk m0 } + 1 < u.rows := by
    rw [hc]; unfold Who.pair; dsimp only [pairOf]; split_ifs <;> simp_all
  have hp3 : p < 3 := by rw [hp']; exact Nat.mod_lt _ (by omega)
  have h1 : ∀ r < 3, ∀ m < partLen r, partAt r + 256 * m + 256 ≤ 5120 := by decide
  have h2 := h1 p hp3 m' hm'
  simp only [Tag.heap, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_filter, Nat.blt_eq] at hg'
  rcases hg' with (h | h) | ⟨m, hm, ⟨e', ⟨he, hme⟩, h⟩ | h⟩
  · simp only [Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h; simp [Glo.buf] at hb'
  · split at h
    · obtain ⟨i, -, h⟩ := List.mem_map.1 h; simp only [Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h; simp [Glo.buf] at hb'
    · cases h
  · have h3 := h1 p hp3 (m + e') hme
    have he2 : e' ≤ 2 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at he; omega
    have hA : 256 ∣ partAt p := by unfold partAt; split_ifs <;> decide
    have key : ∀ z, o = 10240 * (2 * pairOf u { u.done with tk := u.tk m0 } + if z = true ∧ 2 * pairOf u { u.done with tk := u.tk m0 } + 1 < u.rows then 1 else 0) + 2 * (partAt p + 256 * m + 8 * u.l) + 512 * e' + v' → v' < 16 →
        m' = m + e' ∧ (z = z' ∨ c % 2 ≠ 0) := by
      intro z h hv'
      simp only [Glo.off] at ho
      generalize pairOf u { u.done with tk := u.tk m0 } = P at h ho hpar
      have : m' = m + e' ∧ (if z' = true then 1 else 0) = if z = true ∧ 2 * P + 1 < u.rows then 1 else 0 := by split_ifs at h ho ⊢ <;> omega
      refine ⟨this.1, ?_⟩
      by_cases hc2 : c % 2 = 0
      · have h9 := hpar.1 hc2
        have := this.2
        left; cases z <;> cases z' <;> simp_all
      · exact .inr hc2
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, -, rfl⟩
    · obtain ⟨rfl, h5⟩ := key false (by simpa [Glo.off] using ho') hv'
      exact ⟨p, c, m, _, _, z', rfl, rfl, by rw [Nat.add_sub_cancel_left], by omega, by omega, hm', h5⟩
    · obtain ⟨rfl, h5⟩ := key true (by simpa [Glo.off] using ho') hv'
      exact ⟨p, c, m, _, _, z', rfl, rfl, by rw [Nat.add_sub_cancel_left], by omega, by omega, hm', h5⟩
    · simp [Glo.buf] at hb'
  · rcases h with h | h
    · simp at h
    · split at h <;> simp at h

section
variable {S : Launches} {X : Run S} {W : Ways X} {e f : X.E} {κ : Fin S.launches.length} {o : Nat}

/-- **What a ticket reads of `y` is what a split copied there, before.** -/
theorem Ways.y_copied (W : Ways X) (h : X.H.rf e (hp ⟨S, κ⟩ .y o) f) : (∃ i a s, X.H.ev e = .unit i a ∧ a.op = .copy s) ∧ ¬X.H.IsInit e ∧ X.H.Cause e f := by
  have ie := W.y_source h
  obtain ⟨we, rf, le, lf⟩ := X.ha.wf.rf_wf _ _ _ h
  obtain ⟨nw, u, j, x, it, n, g, k1, U, H, -⟩ := W.reader rf rf.not_init (by simp) lf
  obtain ⟨u', j', x', it', p', wr', k2, U', H'⟩ := W.heap ie (.inr we) le
  have k2 := k2.resolve_left nofun
  obtain rfl := U'.writes.2 we
  cases p' with
  | gl st n' a =>
    exfalso
    rcases H' with @⟨n1, g', v', hg', hp', hv', hb', ho'⟩ | ⟨-, -, hp, -, -, -, -⟩ | ⟨-, hp, -, -, -⟩ | ⟨-, hp, -, -, -⟩ <;> [skip; cases hp; cases hp; cases hp]
    cases hp'
    have hb' := hb'.symm
    have ht : x'.1.ticks = true := by
      rcases heap_stores hg' (by rw [hb']; nofun) with ⟨_, _, _, -, -, i, -, rfl⟩ | ⟨_, _, _, _, -, -, rfl⟩ | ⟨_, _, _, _, _, -, -, _, -, _, -, rfl⟩ | ⟨_, -, -, rfl⟩ | ⟨p, c, h9, -⟩
      · simp [Glo.buf] at hb'
      · simp [Glo.buf] at hb'
      · simp [Glo.buf] at hb'
      · simp only [Glo.buf] at hb'; split_ifs at hb'
      · rw [h9]; rfl
    obtain ⟨rfl, rfl, rfl⟩ := U'.sole U k2 k1 (.line hg' rfl hv' hb'.symm ho') H (.inr ht) (.inl rfl) le lf
    rcases H with @⟨n2, g2, v2, hg2, hp2, hv2, hb2, ho2⟩ | ⟨-, -, hp, -, -, -, -⟩ | ⟨-, hp, -, -, -⟩ | ⟨-, hp, -, -, -⟩ <;> [skip; cases hp; cases hp; cases hp]
    have hpl := U.place
    rw [hp2] at hpl U
    obtain ⟨p, c, m, m', z, z', h1, rfl, rfl, h2, h3, h4, h5⟩ := same_line (W.fits u') U.who hg' hg2 hb' hb2.symm hv' hv2 ho' ho2
    have key := List.all_eq_true.1 reads_first _ (Tag.mem_all _ (W.tag_ok u' U.tag))
    unfold Tag.readsFirst at key
    rw [h1] at key
    have key := List.all_eq_true.1 key it' (h1 ▸ U'.item)
    rw [U'.place] at key
    have key := List.all_eq_true.1 key it (h1 ▸ U.item)
    rw [hpl] at key
    have hlt : it.o < it'.o := by
      rcases Bool.or_eq_true_iff.1 key with key | key
      · simpa using key
      exfalso
      have key := List.all_eq_true.1 (List.all_eq_true.1 key m' (List.mem_range.2 h4)) z' (by cases z' <;> simp)
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_or] at key
      have key := List.all_eq_true.1 key m (List.mem_range.2 (by omega))
      rcases Bool.or_eq_true_iff.1 key with key | key
      · simp only [Nat.blt_eq] at key; omega
      have key := List.all_eq_true.1 key z (by cases z <;> simp)
      rcases h5 with rfl | h5
      · simp at key
      · simp [h5] at key
    have hc1 : (Glo.out (partAt p) m' z').buf (W.who u') ≠ .counters := hb' ▸ nofun
    have hc2 : (Glo.y (partAt p) m (512 * (m' - m)) z).buf (W.who u') ≠ .counters := hb2 ▸ nofun
    obtain ⟨⟨z1, e1⟩, pe, ce, -, a, ha, hae⟩ := U'.direct hg' hc1 le
    obtain ⟨⟨z2, e2⟩, pf, cf, -, a', ha', haf⟩ := U.direct hg2 hc2 lf
    have ad : X.H.address e = X.H.address f := by rw [hae, haf, ← ha 0 [gl ⟨S, u'.1⟩ .y 0] rfl, ← ha' 0 [gl ⟨S, u'.1⟩ .y 0] rfl]
    exact X.ha.not_cause_rf h (X.ha.base_cause (Run.path e2 e1 (.inl (by omega)) (.inl cf) (.inl ce)) pf pe ad.symm)
  | save b0 o0 y =>
    obtain ⟨⟨i0, b', s, h1, h2, -⟩, -⟩ := U'.taken (.inr we) le
    refine ⟨⟨_, _, _, h1, h2⟩, ie, U'.fed U (k1.trans k2.symm) H' H nofun ?_ (.inl rfl) (.inr we) le lf⟩
    rcases H' with ⟨-, hp, -, -, -⟩ | ⟨-, -, hp, -, -, -, -⟩ | ⟨-, hp, -, -, -⟩ | ⟨ht, -, -, -, -⟩
    · cases hp
    · cases hp
    · cases hp
    · generalize x'.1 = t at ht; cases ht <;> rfl
  | _ => rcases H' with ⟨-, hp, -, -, -⟩ | ⟨-, -, hp, hw, -, -, -⟩ | ⟨-, hp, hw, -, -⟩ | ⟨-, hp, -, -, -⟩ <;> first | (cases hp; done) | (cases hw; done)
end
end Lachesis.MegaMhc
