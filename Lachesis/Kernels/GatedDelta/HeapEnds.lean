import Kernels.GatedDelta.HeapMap
import Kernels.GatedDelta.ExistsMaps

/-! # The map that a copy would find now is one of the kernel's

A thread that has come to a copy has the seeds of its map behind it, so
the bytes that the map holds last are all of its last edit, or all of
the parameter. -/

namespace Lachesis.GatedDelta
open Front Flow Warp Exec

set_option maxRecDepth 100000
set_option exponentiation.threshold 1100

variable {k : KLaunch} {d : KDecoded}

namespace History
variable {H : History k d} {t L : Thread k} {q : Fin 4} {i n : Nat} {l : Loc}

/-- Before a copy of warp 11 its leader has seeded the output's map. -/
theorem copy_seeded (hp : (H.st t i).pc ∈ copyLines) (past : H.Past t i) (hi : i ≤ (H.runs t).length) (hc : L.1 = t.1) (hw : wp L = wp t) (hL : leads k L) :
    ∃ b ≤ (H.runs L).length, ∀ e < 16, ∃ j < b, H.Seeds L 3 j ∧ seedOff (H.st L j).pc ≤ e ∧ e < seedOff (H.st L j).pc + 4 := by
  have w11 : wp t = 11 := at_out hi past le_rfl (by rcases copy_lines hp with h | h <;> rw [h] <;> rfl)
  have hlt : (H.st t i).pc < Site.length := by rcases copy_lines hp with h | h <;> rw [h] <;> decide
  obtain ⟨s, h1, h2, -⟩ := since (H := H) (t := t) (I := [(6533, 7494)]) (X := [(6532, 6533)]) (by decide +kernel) (by decide) hi hlt (by rcases copy_lines hp with h | h <;> rw [h] <;> rfl)
  simp only [List.mem_singleton, Prod.mk.injEq] at h2
  have hr := List.getElem?_eq_getElem (l := H.runs t) (i := s) (by omega)
  have bar := bar_line (.inr h2.1)
  obtain ⟨b, sb, hsb, hm, hpb, ⟨_, _, _, meet⟩, -⟩ := H.crosses hr bar (H.out_well w11 past s h1 _ hr (by rw [bar]; rfl)) (past s h1) hc hw
  have hb := (List.getElem?_eq_some_iff.1 hsb).1
  have gt := (H.out_agree w11 hc hw (I := s) (I' := b) (by omega) hb (past.mono h1.le) hpb (by rw [bar]; rfl) (by rw [(H.offer hsb meet).2.2.1]; rfl) hm.symm).1
  have hpc := gt.2.symm.trans h2.1
  exact ⟨b, hb.le, out_all hL hb.le hpb ((H.st_tape L).lt H.setup hsb) (by rw [hpc]; rfl)⟩

/-- **What a seeded map holds in the end** is its parameter with one of the lengths of the launch. -/
theorem map_ends (all : ∀ n, H.Past L n) (hL : leads k L) (hw : wp L = if q = 3 then 11 else 9) (hn : n ≤ (H.runs L).length)
    (seeded : ∀ e < 16, ∃ j < n, H.Seeds L q j ∧ seedOff (H.st L j).pc ≤ e ∧ e < seedOff (H.st L j).pc + 4)
    {b : Nat} (hb : Ends H.X (gl k (work k L.1 q) 128) b) : ∃ m, k.mapOf b = some (view k q m) := by
  classical
  have s := H.setup
  have wf := H.ok.wf
  have wb := s.work_bounds L.1.isLt q.isLt
  obtain ⟨-, len, gget⟩ := s.gl_get (s.buffer .work) wb.1 wb.2.1
  have g8 : ∀ l ∈ gl k (work k L.1 q) 128, (H.X.space l).bits = 8 := by
    intro l hl
    obtain ⟨j, hj, hl⟩ := mem_gl hl
    obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte hl
    rw [H.graph.space]; rfl
  -- the last seed or edit of each byte
  have last {l : Loc} (hl : l ∈ gl k (work k L.1 q) 128) : ∃ j e, H.Edited L q j e ∧ H.X.In e l ∧ (∀ j' e', H.Edited L q j' e' → H.X.In e' l → j' ≤ j) ∧
      ∀ e', H.X.Writes e' → H.X.In e' l → ¬H.X.co e e' := by
    obtain ⟨j0, h0, -, e0, he0, hl0⟩ := seeded_byte (all n) seeded hl
    let F := fun j => ∃ e, H.Edited L q j e ∧ H.X.In e l
    have top {j e} (h : H.Edited L q j e) : j ≤ (H.runs L).length := by rcases h.1 with h | h <;> exact h.2.2.le
    obtain ⟨e, he, hel⟩ : F (Nat.findGreatest F (H.runs L).length) := Nat.findGreatest_spec (m := j0) (by omega) ⟨e0, he0, hl0⟩
    have most : ∀ j' e', H.Edited L q j' e' → H.X.In e' l → j' ≤ Nat.findGreatest F (H.runs L).length := fun j' e' h h' => Nat.le_findGreatest (top h) ⟨e', h, h'⟩
    refine ⟨_, e, he, hel, most, fun e' hw' hl' hc => ?_⟩
    obtain ⟨g, ⟨a, ev⟩, w⟩ := he.acc
    rcases map_writer hw' hl' hl with hi | ⟨L', hc', j', hs, p, z, ev'⟩ | ⟨t, i, hcp⟩
    · exact H.ok.co_cycle hc (wf.co_init _ _ hi w ⟨l, hl', hel⟩ (by rintro rfl; exact wf.co_irrefl _ hc))
    · have h' : H.Edited L' q j' e' := ⟨hs, p, z, ev'⟩
      obtain rfl := leads_eq hc' (h'.leads.2.trans hw.symm) h'.leads.1 hL
      rcases (most _ _ h' hl').lt_or_eq with lt | rfl
      · obtain ⟨g', ⟨a', ev'⟩, -⟩ := h'.acc
        exact H.ok.cohCause _ _ (.inr (.inl hc)) (global_cause ev' ev lt g' g)
      · obtain rfl := he.same h' hel hl'; exact wf.co_irrefl _ hc
    · cases s.same_array (s.work_byte L.1.isLt q.isLt hl) ((copies_edits H e').1 t i l hcp) (by decide)
  obtain ⟨⟨_, e0, hlt⟩, parts⟩ := hb.resolve_left fun h => by cases h.1
  cases e0
  have hlt : b < 2 ^ (8 * 128) := by rwa [width_sum g8, len] at hlt
  -- it is `y` if each last one leaves the bytes of `y`
  have eq {y : Nat} (hy : y < 2 ^ (8 * 128)) (h : ∀ p l j e, (gl k (work k L.1 q) 128)[p]? = some l → H.Edited L q j e → H.X.In e l → (∀ j' e', H.Edited L q j' e' → H.X.In e' l → j' ≤ j) →
      ∃ c, (H.X.fp e)[c]? = some l ∧ (H.X.wv e).part 8 c = some (bits y (8 * p) 8)) : b = y := by
    refine num_eq_of_parts hlt hy fun p hp => ?_
    have hpl := List.getElem?_eq_getElem (l := gl k (work k L.1 q) 128) (i := p) (by omega)
    have hm := List.mem_of_getElem? hpl
    obtain ⟨j, e, he, hel, most, fin⟩ := last hm
    obtain ⟨c, hc, hv⟩ := h p _ j e hpl he hel most
    have := (parts e _ ⟨hm, he.acc.2.2, hel, fin⟩).2 p c _ hpl hc (by rw [g8 _ hm]; exact hv)
    rw [g8 _ hm] at this
    exact Option.some.inj this
  by_cases hex : ∃ i, H.Edits L q i
  · obtain ⟨i, he, most⟩ : ∃ i, H.Edits L q i ∧ ∀ j, H.Edits L q j → j ≤ i := by
      obtain ⟨i0, h0⟩ := hex
      exact ⟨_, Nat.findGreatest_spec (m := i0) h0.2.2.le h0, fun j h => Nat.le_findGreatest h.2.2.le h⟩
    obtain ⟨e, x, y, hev, uniq, hy, step⟩ := edit_ev he (all (i + 1))
    have E : H.Edited L q i e := ⟨.inr he, _, _, hev⟩
    have dims : ∀ j < i + 1, H.Edits L q j → isDim (H.st L j).pc = true → 0 < H.num L j (dimReg (H.st L j).pc) ∧ H.num L j (dimReg (H.st L j).pc) ≤ T k := by
      by_cases hq : q = 3
      · subst hq; exact out_dims he.2.2 (all _)
      · exact load_dims he.2.2 (all _) hq
    obtain ⟨v, hv, hm⟩ : ∃ v, H.X.rv e = .num v ∧ k.mapOf v = some (view k q (H.dimAt L q i)) := by
      by_cases hq : q = 3
      · subst hq; exact (copies_edits H e).2 L i _ _ he hev
      · exact load_edits hq hL i he e _ _ hev
    obtain rfl : x = .num v := by rw [← hv]; simp [Exec.rv, Exec.acc?, hev]
    have wv : H.X.wv e = .num y := by
      unfold Exec.wv Exec.acc?
      rw [hev]
      show ((Upd.eval (.atom .exch [y] 128) (.num v)).getD (.num v)) = .num y
      simp only [Upd.eval, AtomOp.apply, Option.getD_some, Nat.mod_eq_of_lt hy]
    have fp : H.X.fp e = gl k (work k L.1 q) 128 := by simp only [Exec.fp_own hev, Ev.fp]; exact List.map_id _
    have hd := dimAt_ok (H := H) (L := L) (q := q) (b := i) fun j hj => dims j (by omega)
    refine ⟨_, eq hy (fun p l j e' hp h' hl' top => ?_) ▸ step v _ rfl hm hd.1 hd.2 (dims i (by omega) he)⟩
    have le := top i e E (by rw [Exec.In, fp]; exact List.mem_of_getElem? hp)
    obtain rfl : j = i := by
      refine le_antisymm (h'.1.elim (fun hs => ?_) (most j)) le
      by_cases hq : q = 3
      · subst hq; exact (out_order _ _ hs he).le
      · exact (load_order hq hs he).le
    obtain ⟨-, p', z, ev'⟩ := h'
    obtain rfl := uniq _ _ _ ev'
    exact ⟨p, by rw [fp]; exact hp, by rw [wv]; rfl⟩
  · have hy : k.arg (mapParam q) < 2 ^ (8 * 128) := by
      obtain ⟨v, hv, hs⟩ : ∃ v, pars[mapParam q]? = some v ∧ v.size = 128 := by
        clear * -; revert q; intro q; fin_cases q <;> exact ⟨_, rfl, rfl⟩
      have h := KLaunch.field_arg s.admits (s.params.symm ▸ hv)
      rw [hs] at h
      rw [← h]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    refine ⟨T k, eq hy (fun p l j e hp h' hl' _ => ?_) ▸ s.view_initial q⟩
    obtain ⟨hs, p', z, ev⟩ := h'
    have hs := hs.resolve_right fun h => hex ⟨j, h⟩
    obtain ⟨m, hm, rfl, rfl⟩ := seed_own hs ev
    obtain ⟨hp128, hpl⟩ := (gget p l).1 hp
    have off : seedOff (H.st L j).pc + 4 ≤ 16 := Nat.le_of_ble_eq_true (List.all_eq_true.1 seeds_off _ hs.1)
    have fp : H.X.fp e = gl k (work k L.1 q + 8 * (seedOff (H.st L j).pc + m)) 8 := by simp only [Exec.fp_own ev, Ev.fp]; exact List.map_id _
    rw [Exec.In, fp] at hl'
    obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 hl'
    have hc2 := ((s.gl_get (s.buffer .work) (a := work k L.1 q + 8 * (seedOff (H.st L j).pc + m)) (w := 8) (by omega) (by omega)).2.2 c l).1 hc
    have e1 := KLaunch.allocLoc_inj hc2.2 hpl
    refine ⟨c, by rw [fp]; exact hc, ?_⟩
    have e2 : H.X.wv e = .num (seedWord k q (seedOff (H.st L j).pc + m)) := by unfold Exec.wv Exec.acc?; rw [ev]; rfl
    rw [e2]
    show some (bits ((k.arg (mapParam q)).field (8 * (seedOff (H.st L j).pc + m)) 8) (8 * c) 8) = _
    have hb : ∀ x i, bits x (8 * i) 8 = x / 256 ^ i % 256 := fun x i => by unfold bits; rw [pow_mul]; rfl
    rw [hb, hb, field_byte _ _ (by omega)]
    congr 4; omega

end History

/-- The states of a run, up to its last. -/
theorem Run.states {e : Env Nat Loc} : ∀ {rs : List Rec} {s z : State}, Run e s rs z → ∃ st : Nat → State, st 0 = s ∧ st rs.length = z ∧ ∀ {i r}, rs[i]? = some r → Next e (st i) r (st (i + 1))
  | [], s, _, h => ⟨fun _ => s, rfl, h.symm, fun h => by simp at h⟩
  | r :: rs, s, z, ⟨s', h1, h2⟩ => by
    obtain ⟨st, h3, h4, h5⟩ := Run.states h2
    refine ⟨fun i => match i with | 0 => s | i + 1 => st i, rfl, h4, fun {i r'} hr => ?_⟩
    cases i with
    | zero => cases hr; show Next e s r (st 0); rw [h3]; exact .inl h1
    | succ i => exact h5 hr

/-- **The map that a copy would find now** steps by two bytes along its first axis. -/
theorem map_widths (h : Setup k d) : MapWidths k d := by
  classical
  intro runs hr E X he ha t s run g dw sw dst src sz mb cm group hc _ _ a hs _ ls hls b hb m hm ax hax
  obtain ⟨st, h0, h1, h2⟩ := Run.states run
  let O := History.of h hr.issued he ha
  let H : History k d := { O with
    st := fun u => if u = t then st else O.st u
    st_tape := fun u => by
      split
      · next e => subst e; exact ⟨h0, h2⟩
      · exact O.st_tape u }
  have all : ∀ (u : Thread k) (n : Nat), H.Past u n := fun u n _ _ _ _ _ _ _ hz => he.own_event hz
  have hst : H.st t (runs t).length = s := by show (if t = t then st else _) _ = s; rw [ite_eq_left rfl]; exact h1
  have hlt : s.pc < Site.length := h.length t ▸ (List.getElem?_eq_some_iff.1 hc).1
  have hla : line s.pc = (g, .cpBulk dw sw dst src sz mb cm group) := Option.some.inj ((Tape.code h hlt).symm.trans hc)
  obtain ⟨-, q, hq, lane⟩ := History.box_known (H := H) (t := t) (i := (runs t).length) le_rfl (all _ _) (by rw [hst]; exact hlt) (by rw [hst]; exact hla)
  rw [hst] at hq lane
  obtain rfl := Option.some.inj (hs.symm.trans hq)
  obtain rfl := Option.some.inj ((h.work_bytes t q.isLt).symm.trans hls)
  obtain ⟨n, hn⟩ : ∃ n, k.mapOf b = some (view k q n) := by
    rcases lane with ⟨hq, w, hL, hI, -⟩ | ⟨rfl, -, hp⟩
    · refine History.map_ends (H := H) (L := t) (all t) hL (by rw [ite_eq_right hq]; exact w) le_rfl ?_ hb
      exact History.load_seeded hL le_rfl (all _ _) (H.load_well w (all _ _)) (by change (H.st t (runs t).length).pc < _; rw [hst]; exact hlt)
        (by change inS _ (H.st t (runs t).length).pc = _; rw [hst]; rw [inS_iff] at hI ⊢; simp at hI ⊢; omega) hq
    · obtain ⟨L, h1, h2, h3⟩ := History.exists_leader H t
      have w : wp t = 11 := History.at_out (H := H) (t := t) (n := (runs t).length) le_rfl (all _ _) le_rfl (by rw [hst]; rcases History.copy_lines hp with h | h <;> rw [h] <;> rfl)
      obtain ⟨n, hn, sd⟩ := History.copy_seeded (H := H) (t := t) (i := (runs t).length) (by rw [hst]; exact hp) (all _ _) le_rfl h1 h2 h3
      exact History.map_ends (H := H) (all L) h3 (by rw [ite_eq_left rfl]; exact h2.trans w) hn sd (by rw [h1]; exact hb)
  obtain rfl := Option.some.inj (hn.symm.trans hm)
  clear * - hax
  fin_cases q <;> cases hax <;> decide

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.map_widths
