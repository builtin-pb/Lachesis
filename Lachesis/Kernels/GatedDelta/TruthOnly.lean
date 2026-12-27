import Kernels.GatedDelta.TruthProxy
import Kernels.GatedDelta.HostEvents

/-! # Who writes a map in memory

A seed or an edit of it, by its block, or a copy that would leave the output. -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

theorem copies_form : copyLines.all (fun p => match line p with
  | (none, .cpBulk (.sp .global) (.sp .shared) (.reg r) _ (.tile [_]) none none false) => Nat.beq r 7345 && inS (spanOf 7345) p && Nat.blt p Site.length | _ => false) = true := by decide +kernel

namespace History
variable (H : History k d)

/-- `w` is the write of the output's copy at record `i` of thread `t`: its unit has read the map of the block. -/
structure Copy (t : Thread k) (i : Nat) (w : H.E) (l : Loc) : Prop where
  line : (H.st t i).pc ∈ copyLines
  past : H.Past t i
  ok : ∃ s f v m xs sh ps g, H.X.ev s = .own t (t, i) 0 (.issue .bulkGroup) ∧ (∀ s' x, H.X.ev s' = .own t (t, i) 0 x → s' = s) ∧ H.X.ev f = .unit s ⟨gl k (work k t.1 3) 128, .read .weak (.feed (.map (work k t.1 3))) (.num v)⟩ ∧
    H.X.Dep f w ∧ k.mapOf v = some m ∧ m.bytes xs sh = some ps ∧ (∃ q ∈ ps, q.1 = some g) ∧ k.allocLoc 1 g = some l ∧ i < (H.runs t).length

variable {H} {t : Thread k} {i : Nat} {r : Rec}

theorem unit_step (hr : (H.runs t)[i]? = some r) {u j : Nat} {b : Access Loc Nat .unit} (hb : (r.unit[u]?).bind (·[j]?) = some b)
    (hg : (line (H.st t i).pc).1 = none) : ∃ u v, Instr.step (env k d t) (H.st t i) u v (line (H.st t i).pc).2 = some (r, H.st t (i + 1)) := by
  have T := H.st_tape t
  have hc := T.fetch H.setup hr
  have hs := srcs_some (fun x => T.some_ H.setup hr (x := x)) (e := env k d t)
  have hn := T.next hr
  generalize line (H.st t i).pc = l at hg hc hs
  obtain ⟨g, a⟩ := l
  subst hg
  rcases hn with hv | hf
  · exact Flow.took hc rfl hv
  · rw [(hf.of_set hc hs).1] at hb; simp at hb

theorem copy_of (hr : (H.runs t)[i]? = some r) (past : H.Past t i) (hp : (H.st t i).pc ∈ copyLines) {w s : H.E} {c : Access Loc H.E .unit} {u j : Nat} {b : Access Loc Nat .unit} {l : Loc} {x}
    (hw : H.X.ev w = .unit s c) (hwr : H.X.Writes w) (hb : (r.unit[u]?).bind (·[j]?) = some b) (hl : l ∈ b.fp) (hbw : b.op.writes) (hs : H.X.ev s = .own t (t, i) 0 x) : H.Copy t i w l := by
  have hf := List.all_eq_true.1 copies_form _ hp
  split at hf
  · rename_i a src cs hln
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hf
    obtain ⟨⟨rfl, h3⟩, h4⟩ := hf
    have hn := (List.getElem?_eq_some_iff.1 hr).1
    obtain ⟨us, hus, hj⟩ := bind_getElem_mem hb
    have st := unit_step hr hb (by rw [hln])
    rw [hln] at st
    obtain ⟨told, pick, st⟩ := st
    have hD : (H.st t i).val (env k d t) (.reg 7345) = some (work k t.1 3) := (known_work hn.le past).get le_rfl rfl 7345 rfl (by rw [Bool.and_eq_true]; exact ⟨Nat.blt_eq.mpr h4, h3⟩)
    obtain ⟨v, m, xs, sh, ps, g, h0, hm, hps, hg, hal, hun, how⟩ := store_unit H.setup t st hD (H.setup.workspace_dynamic (p := t) (j := 3) (by decide)) (List.mem_of_getElem? hus) (List.mem_of_getElem? hj) hbw hl
    have shape : ∀ {j z}, ownAt H.runs t i 0 j = some z → j = 0 ∧ z = .issue .bulkGroup := fun {j z} hz => by
      rw [own_at hr, how] at hz
      rcases j with _ | j <;> simp at hz ⊢; exact hz.symm
    have hx : x = .issue .bulkGroup := by
      obtain ⟨_, j, e, hz⟩ := H.own hs
      cases e; exact (shape hz).2
    subst hx
    have uniq : ∀ s' x, H.X.ev s' = .own t (t, i) 0 x → s' = s := fun s' x h => same_ev h hs fun _ _ _ _ h1 h2 => (shape h1).1.trans (shape h2).1.symm
    obtain ⟨f, s', c', hf, hs', name, hc'⟩ := H.units hs hr (u := 0) (i := 0) (b := ⟨gl k (work k t.1 3) 128, .read .weak (.feed (.map (work k t.1 3))) (.num v)⟩) (by rw [hun]; exact h0) (x := .issue .bulkGroup) (by rw [own_at hr, how]; rfl)
    obtain rfl := uniq _ _ hs'
    have hc'' := Walk.read_named (b := c') (l := gl k (work k t.1 3) 128) (v := .num v) (u := .feed (.map (work k t.1 3))) hc'
    subst hc''
    refine ⟨hp, past, s', f, v, m, xs, sh, ps, g, hs, uniq, hf, .inl ⟨⟨s', by simp [Exec.issueOf, hf], by simp [Exec.issueOf, hw]⟩, ?_, hwr⟩, hm, hps, hg, hal, hn⟩
    simp [Exec.Writes, Exec.acc?, hf]; rfl
  · cases hf

/-- A line that may write global memory by an operation of its own unit is a copy. -/
theorem unit_line (hr : (H.runs t)[i]? = some r) (hp : (H.st t i).pc ∈ storeLines ++ seedLines ++ editLines ++ copyLines) (hgd : (line (H.st t i).pc).1 = none) {u j : Nat} {b : Access Loc Nat .unit} (hb : (r.unit[u]?).bind (·[j]?) = some b) : (H.st t i).pc ∈ copyLines := by
  simp only [List.mem_append] at hp
  obtain ⟨_, _, st⟩ := unit_step hr hb hgd
  have none_ : (∃ e a xs, (line (H.st t i).pc).2 = .st .weak (.sp .global) e a xs) ∨ (∃ a f y, (line (H.st t i).pc).2 = .tmapReplace (.sp .global) a f y) → r.unit = [] := by
    rintro (⟨e, a, xs, h⟩ | ⟨a, f, y, h⟩) <;> rw [h] at st <;>
      simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at st
    · obtain ⟨_, -, _, -, _, -, rfl, -⟩ := st; rfl
    · obtain ⟨_, -, _, -, _, -, _, -, rfl, -⟩ := st; rfl
  have store : ∀ {x o}, stForm (line (H.st t i).pc) = some (x, o) → False := fun h => by
    obtain ⟨xs, h, -⟩ := stForm_is h
    rw [none_ (.inl ⟨_, _, _, by rw [h]⟩)] at hb; simp at hb
  rcases hp with ((hp | hp) | hp) | hp
  · have hf := List.all_eq_true.1 stores_form _ hp
    split at hf
    · exact (store ‹_›).elim
    · cases hf
  · have hf := List.all_eq_true.1 seeds_form _ hp
    split at hf
    · exact (store ‹_›).elim
    · cases hf
  · have hf := List.all_eq_true.1 edits_form _ hp
    split at hf
    · obtain ⟨_, _, h⟩ := editForm_is ‹_›
      rw [none_ (.inr ⟨_, _, _, by rw [h]⟩)] at hb; simp at hb
    · cases hf
  · exact hp

/-- **A byte of a map** is written by a seed or an edit of that map in its block, or by a copy of the output. -/
theorem map_writer {w : H.E} {l : Loc} {c : Fin k.nctas} {q : Fin 4} (hw : H.X.Writes w) (hin : H.X.In w l) (hl : l ∈ gl k (work k c q) 128) :
    H.X.IsInit w ∨ (∃ u : Thread k, u.1 = c ∧ ∃ i, (H.Seeds u q i ∨ H.Edits u q i) ∧ ∃ p z, H.X.ev w = .own u (u, i) p z) ∨ ∃ t i, H.Copy t i w l := by
  have s := H.setup
  by_cases hi : H.X.IsInit w
  · exact .inl hi
  refine .inr ?_
  have hg : H.X.space l = .global := by
    obtain ⟨j, hj, hl⟩ := mem_gl hl
    obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte hl
    rw [H.graph.space]; rfl
  obtain ⟨t, i, r, hr, past, hp, hgd, h⟩ := H.writer hw hi hin hg
  have hlen := (List.getElem?_eq_some_iff.1 hr).1
  obtain ⟨y, hy, hly⟩ := mem_gl hl
  have wb := s.work_bounds c.isLt q.isLt
  have hp' := hp
  simp only [List.mem_append] at hp
  rcases h with ⟨m, j, b, hev, hb, hbl, hbw⟩ | ⟨s', c', u, j, b, hev, hb, hbl, hbw, x, hs⟩
  · refine .inl ?_
    rcases hp with ((hp | hp) | hp) | hp
    · obtain ⟨y', hy', h1⟩ := store_in hr past hp hb l hbl
      have e := KLaunch.allocLoc_inj hly h1
      rcases s.host.apart .pool (by simp) .work (by simp) with hh | hh <;> omega
    · have hs : H.Seeds t (lineMap (H.st t i).pc) i := ⟨hp, rfl, hlen⟩
      obtain ⟨j', hj', rfl, hz⟩ := seed_own hs hev
      cases hz
      obtain ⟨y', hy', h1⟩ := mem_gl hbl
      have e := KLaunch.allocLoc_inj hly h1
      have ho : seedOff (H.st t i).pc + 4 ≤ 16 := Nat.le_of_ble_eq_true (List.all_eq_true.1 seeds_off _ hp)
      obtain ⟨e1, e2, -⟩ := work_inj (k := k) (c := c) (c' := t.1) (j := q) (j' := lineMap (H.st t i).pc) (o := y) (o' := 8 * (seedOff (H.st t i).pc + j') + y') q.isLt (lineMap _).isLt hy (by omega) (by omega)
      exact ⟨t, Fin.ext e1.symm, i, .inl ⟨hp, Fin.ext e2.symm, hlen⟩, _, _, hev⟩
    · have hs : H.Edits t (lineMap (H.st t i).pc) i := ⟨hp, rfl, hlen⟩
      obtain ⟨_, _, rfl, hz⟩ := edit_own hs hev
      cases hz
      obtain ⟨y', hy', h1⟩ := mem_gl hbl
      have e := KLaunch.allocLoc_inj hly h1
      obtain ⟨e1, e2, -⟩ := work_inj (k := k) (c := c) (c' := t.1) (j := q) (j' := lineMap (H.st t i).pc) (o := y) (o' := y') q.isLt (lineMap _).isLt hy hy' (by omega)
      exact ⟨t, Fin.ext e1.symm, i, .inr ⟨hp, Fin.ext e2.symm, hlen⟩, _, _, hev⟩
    · exfalso
      have hf := List.all_eq_true.1 copies_form _ hp
      split at hf
      · rename_i a src cs hln
        obtain ⟨_, _, st⟩ := own_step hr hb hgd
        rw [hln] at st
        obtain ⟨⟨rest, how, hrest⟩, -⟩ := cpBulk_own st
        obtain ⟨st', h1, h2⟩ := bind_getElem_mem hb
        have h1 := List.mem_of_getElem? h1
        have h2 := List.mem_of_getElem? h2
        rw [how] at h1
        rcases List.mem_cons.1 h1 with rfl | h1
        · obtain ⟨_, -, h⟩ := List.mem_map.1 h2; cases h
        · rw [hrest _ h1, List.mem_singleton] at h2; cases h2
      · cases hf
  · refine .inr ⟨t, i, ?_⟩
    exact copy_of hr past (unit_line hr hp' hgd hb) hev hw hb hbl hbw hs

end History
end Lachesis.GatedDelta
