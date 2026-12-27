import Kernels.GatedDelta.HeapUse
import Kernels.GatedDelta.HeapBox

/-! # A map in the workspace is used well

The leader of a warp seeds and edits it. A copy's read of it falls
between two rounds of edits. -/

namespace Lachesis.GatedDelta
open Front Flow Warp Exec

variable {k : KLaunch} {d : KDecoded}

namespace History
variable {H : History k d} {L u : Thread k} {q : Fin 4} {i j : Nat} {e e' : H.E} {l : Loc}

/-- A seed or an edit of a map. -/
def Edited (H : History k d) (L : Thread k) (q : Fin 4) (i : Nat) (e : H.E) : Prop := (H.Seeds L q i ∨ H.Edits L q i) ∧ ∃ p z, H.X.ev e = .own L (L, i) p z

theorem Edited.leads (h : H.Edited L q i e) : leads k L ∧ wp L = if q = 3 then 11 else 9 := by
  obtain ⟨hs, p, z, he⟩ := h
  have past := H.past_of he
  have hlen : i < (H.runs L).length := by rcases hs with h | h <;> exact h.2.2
  have hw : wp L = if q = 3 then 11 else 9 := by
    split
    · next h =>
      refine at_out hlen.le past le_rfl ?_
      subst h
      rw [inS_iff]; simp only [List.mem_singleton, exists_eq_left]
      rcases hs with h | h
      · have := (History.lines3 h.2.1).1 h.1; omega
      · have := (History.lines3 h.2.1).2 h.1; omega
    · next h =>
      refine at_loader hlen.le past le_rfl ?_
      rw [inS_iff]; simp only [List.mem_singleton, exists_eq_left]
      rcases hs with h' | h'
      · have := (lines9 h h'.2.1).1 h'.1; omega
      · have := (lines9 h h'.2.1).2 h'.1; omega
  refine ⟨leader (List.getElem?_eq_getElem hlen) ?_ (List.mem_append.2 (hs.imp (·.1) (·.1))), hw⟩
  split at hw
  · exact H.out_well hw past
  · exact H.load_well hw past

/-- The line of a store of global memory. -/
theorem store_line {p : Nat} (hp : p ∈ storeLines ++ seedLines) : ∃ x o xs, line p = (none, .st .weak (.sp .global) 8 (.disp x 64 (o : Nat)) xs) := by
  rcases List.mem_append.1 hp with hp | hp
  · have hf := List.all_eq_true.1 stores_form _ hp
    split at hf
    · exact ⟨_, _, _, (stForm_is ‹_›).choose_spec.1⟩
    · cases hf
  · have hf := List.all_eq_true.1 seeds_form _ hp
    split at hf
    · exact ⟨_, _, _, (stForm_is ‹_›).choose_spec.1⟩
    · cases hf

theorem store_op {t : Thread k} {i p : Nat} {a : Access Loc Empty .thread} (hp : (H.st t i).pc ∈ storeLines ++ seedLines) (he : H.X.ev e = .own t (t, i) p (.acc a)) : ∃ n, a.op = .write .weak n := by
  obtain ⟨x, o, xs, hln⟩ := store_line hp
  obtain ⟨_, j, e1, xa⟩ := H.own he
  cases e1
  obtain ⟨r, hr, xa⟩ := Option.bind_eq_some_iff.1 xa
  obtain ⟨u, z, h⟩ := own_step hr xa (by rw [hln])
  rw [hln] at h
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨v, -, ls, hls, ys, -, rfl, -⟩ := h
  rcases p with _ | p <;> simp at xa
  obtain ⟨_, _, -, rfl⟩ := xa; exact ⟨_, rfl⟩

/-- A copy's thread has no access of its own. -/
theorem copy_own {t : Thread k} {i p : Nat} {a : Access Loc Empty .thread} (hp : (H.st t i).pc ∈ copyLines) (he : H.X.ev e = .own t (t, i) p (.acc a)) : False := by
  have hf := List.all_eq_true.1 copies_form _ hp
  split at hf
  · rename_i hln
    obtain ⟨_, j, e1, xa⟩ := H.own he
    cases e1
    obtain ⟨r, hr, xa⟩ := Option.bind_eq_some_iff.1 xa
    obtain ⟨_, _, st⟩ := own_step hr xa (by rw [hln])
    rw [hln] at st
    obtain ⟨⟨rest, how, hrest⟩, -⟩ := cpBulk_own st
    obtain ⟨st', h1, h2⟩ := bind_getElem_mem xa
    have h1 := List.mem_of_getElem? h1
    have h2 := List.mem_of_getElem? h2
    rw [how] at h1
    rcases List.mem_cons.1 h1 with rfl | h1
    · obtain ⟨_, -, h⟩ := List.mem_map.1 h2; cases h
    · rw [hrest _ h1, List.mem_singleton] at h2; cases h2
  · cases hf

/-- A thread writes the host's memory where it stores, but for the edits of its maps. -/
theorem stores_or {t : Thread k} {i p : Nat} {a : Access Loc Empty .thread} (he : H.X.ev e = .own t (t, i) p (.acc a)) (hw : H.X.Writes e) (hl : H.X.In e l) (hg : H.X.space l = .global) :
    (H.st t i).pc ∈ storeLines ++ seedLines ∨ ∃ q : Fin 4, l ∈ gl k (work k t.1 q) 128 := by
  obtain ⟨t', i', r, hr, -, hp, -, h⟩ := H.writer hw (by rintro ⟨_, _, c⟩; rw [he] at c; cases c) hl hg
  rcases h with ⟨m, j, b, hev, -⟩ | ⟨s', c', u, j, b, hev, -⟩
  · rw [he] at hev; cases hev
    simp only [List.mem_append] at hp ⊢
    rcases hp with (hp | hp) | hp
    · exact .inl hp
    · refine .inr ⟨lineMap (H.st t i).pc, ?_⟩
      obtain ⟨_, _, rfl, hz⟩ := edit_own (q := lineMap (H.st t i).pc) ⟨hp, rfl, (List.getElem?_eq_some_iff.1 hr).1⟩ he
      cases hz
      rwa [Exec.In, Exec.fp, he] at hl
    · exact (copy_own hp he).elim
  · rw [he] at hev; cases hev

/-- The four stores of a line are apart. -/
theorem store_same {t : Thread k} {i p p' : Nat} {a a' : Access Loc Empty .thread} (hp : (H.st t i).pc ∈ storeLines ++ seedLines) (he : H.X.ev e = .own t (t, i) p (.acc a)) (he' : H.X.ev e' = .own t (t, i) p' (.acc a'))
    (hl : l ∈ a.fp) (hl' : l ∈ a'.fp) : e = e' := by
  obtain ⟨x, o, xs, hln⟩ := store_line hp
  obtain ⟨_, inj, _, hn, _⟩ := H.graph
  obtain ⟨_, j, e1, na, xa⟩ := Prog.own_name hn he
  obtain ⟨_, j', e2, nb, xb⟩ := Prog.own_name hn he'
  cases e1; cases e2
  obtain ⟨r, hr, xa⟩ := Option.bind_eq_some_iff.1 xa
  obtain ⟨r', hr', xb⟩ := Option.bind_eq_some_iff.1 xb
  obtain rfl := Option.some.inj (hr.symm.trans hr')
  obtain ⟨u, z, h⟩ := own_step hr xa (by rw [hln])
  rw [hln] at h
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨v, -, ls, hls, ys, -, rfl, -⟩ := h
  simp only [Env.elems, Option.bind_eq_bind, Option.bind_eq_some_iff, H.setup.global] at hls
  obtain ⟨_, -, hls⟩ := hls
  have at_ {p j : Nat} {a : Access Loc Empty .thread} (h : ([List.map (fun x : List Loc × Nat => Ev.acc (⟨x.1, .write .weak (x.2 % 2 ^ (8 * 8))⟩ : Access Loc Empty .thread)) (ls.zip ys)][p]?).bind (·[j]?) = some (Ev.acc a)) (hl : l ∈ a.fp) :
      p = 0 ∧ ∃ y < 8, k.allocLoc 1 (v + j * 8 + y) = some l := by
    rcases p with _ | p <;> simp at h
    obtain ⟨fp, w, hz, rfl⟩ := h
    have hj := (List.getElem?_zip_eq_some.1 hz).1
    rw [← (mapM_getElem? hls).2 j] at hj
    obtain ⟨j0, h3, h2⟩ := Option.bind_eq_some_iff.1 hj
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 h3
    rw [List.getElem_range] at h2
    exact ⟨rfl, mem_gl (n := 8) (by rw [gl, bytesAt, h2]; exact hl)⟩
  obtain ⟨rfl, y, hy, h1⟩ := at_ xa hl
  obtain ⟨rfl, y', hy', h2⟩ := at_ xb hl'
  have := KLaunch.allocLoc_inj h1 h2
  obtain rfl : j = j' := by omega
  exact inj (by rw [na, nb])

/-- Two of them on one byte, by one thread at one line, are one. -/
theorem Edited.same (h : H.Edited L q i e) (h' : H.Edited L q i e') (hl : H.X.In e l) (hl' : H.X.In e' l) : e = e' := by
  obtain ⟨hs, p, z, he⟩ := h
  obtain ⟨-, p', z', he'⟩ := h'
  rcases hs with hs | hs
  · obtain ⟨_, -, rfl, rfl⟩ := seed_own hs he
    obtain ⟨_, -, rfl, rfl⟩ := seed_own hs he'
    rw [Exec.In, Exec.fp, he] at hl
    rw [Exec.In, Exec.fp, he'] at hl'
    exact store_same (List.mem_append_right _ hs.1) he he' hl hl'
  · obtain ⟨_, _, rfl, rfl⟩ := edit_own hs he
    obtain ⟨_, _, rfl, rfl⟩ := edit_own hs he'
    obtain ⟨h1, h2, h3⟩ := hs
    have hr := List.getElem?_eq_getElem h3
    obtain ⟨_, _, ho, -⟩ := edit_rec hr (H.past_of he) h1
    refine same_ev he he' fun a b z z' ha hb => ?_
    rw [own_at hr, ho] at ha hb
    rcases a with _ | a <;> rcases b with _ | b <;> simp at ha hb ⊢

theorem Edited.acc (h : H.Edited L q i e) : H.X.proxy e = .generic ∧ (∃ a, H.X.ev e = .own L (L, i) 0 (.acc a)) ∧ H.X.Writes e := by
  obtain ⟨hs, p, z, he⟩ := h
  rcases hs with hs | hs
  · obtain ⟨_, -, rfl, rfl⟩ := seed_own hs he
    exact ⟨by simp [Exec.proxy, he], ⟨_, he⟩, by simp [Exec.Writes, Exec.acc?, he, Op.mapR, _root_.Lachesis.Op.writes]⟩
  · obtain ⟨_, _, rfl, rfl⟩ := edit_own hs he
    exact ⟨by simp [Exec.proxy, he], ⟨_, he⟩, by simp [Exec.Writes, Exec.acc?, he, Op.mapR, _root_.Lachesis.Op.writes]⟩

/-- **They are in order** where they share a byte. -/
theorem Edited.order (h : H.Edited L q i e) (h' : H.Edited L q j e') (hl : H.X.In e l) (hl' : H.X.In e' l) (ne : e ≠ e') : H.X.Cause e e' ∨ H.X.Cause e' e := by
  obtain ⟨g, ⟨a, ev⟩, -⟩ := h.acc
  obtain ⟨g', ⟨a', ev'⟩, -⟩ := h'.acc
  rcases lt_trichotomy i j with lt | rfl | lt
  · exact .inl (global_cause ev ev' lt g g')
  · exact (ne (h.same h' hl hl')).elim
  · exact .inr (global_cause ev' ev lt g' g)

/-- A number is what each of them leaves. -/
theorem Edited.num (h : H.Edited L q i e) : ∃ n, H.X.wv e = .num n := by
  obtain ⟨hL, hw⟩ := h.leads
  obtain ⟨hs, p, z, he⟩ := h
  rcases hs with hs | hs
  · obtain ⟨_, -, rfl, rfl⟩ := seed_own hs he
    exact ⟨_, by unfold Exec.wv Exec.acc?; rw [he]; rfl⟩
  · obtain ⟨v, hv, -⟩ : ∃ v, H.X.rv e = .num v ∧ k.mapOf v = some (view k q (H.dimAt L q i)) := by
      by_cases hq : q = 3
      · subst hq; exact (copies_edits H e).2 L i p z hs he
      · exact load_edits hq hL i hs e p z he
    obtain ⟨x, y, rfl, rfl⟩ := edit_own hs he
    obtain rfl : x = .num v := by rw [← hv]; simp [Exec.rv, Exec.acc?, he]
    refine ⟨y % 2 ^ (8 * 128), ?_⟩
    unfold Exec.wv Exec.acc?
    rw [he]
    show ((Upd.eval (.atom .exch [y] 128) (.num v)).getD (.num v)) = _
    simp only [Upd.eval, AtomOp.apply, Option.getD_some]

/-- A map that has been seeded has a seed at each of its bytes. -/
theorem seeded_byte {n : Nat} (past : H.Past L n) (all : ∀ e < 16, ∃ j < n, H.Seeds L q j ∧ seedOff (H.st L j).pc ≤ e ∧ e < seedOff (H.st L j).pc + 4) (hl : l ∈ gl k (work k L.1 q) 128) :
    ∃ j < n, H.Seeds L q j ∧ ∃ e, H.Edited L q j e ∧ H.X.In e l := by
  obtain ⟨y, hy, hl⟩ := mem_gl hl
  obtain ⟨j, hj, hs, h1, h2⟩ := all (y / 8) (by omega)
  obtain ⟨e, he⟩ := seed_ev hs (past.mono (by omega)) (j := y / 8 - seedOff (H.st L j).pc) (by omega)
  refine ⟨j, hj, hs, e, ⟨.inl hs, _, _, he⟩, ?_⟩
  rw [Exec.In, Exec.fp, he]
  have b := H.setup.work_bounds L.1.isLt q.isLt
  have g := (H.setup.gl_get (H.setup.buffer .work) (a := work k L.1 q + 8 * (seedOff (H.st L j).pc + (y / 8 - seedOff (H.st L j).pc))) (w := 8) (by omega) (by omega)).2.2
  refine List.mem_of_getElem? ((g (y % 8) l).2 ⟨by omega, ?_⟩)
  rw [← hl]; congr 1; omega

end History
end Lachesis.GatedDelta
