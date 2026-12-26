import Kernels.MegaMoe.Plain5

/-! # What nobody writes

The parameters, the host's part of the buffer, the experts' matrices and their scales: these are only loaded, or copied from, and the host has written them all. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem shut_nh (h : Setup k d C) (t : Thread k) : Lie.Shut false k d t NH where
  loc := fun {w al n l} hw hl c o e => by
    subst e
    rcases w with _ | sp | _
    · cases hw
    · cases sp <;> first | (cases hw; done) | skip
      · exact shared_heap h hl
      · exact tmem_nh hl _ _ rfl
    · exact pair_heap h hl
  alloc := nh_far.2.1 _ _
  hand := nh_far.2.2 _
  peer := fun hl _ => peer_nh hl

/-- The lines that name the device's memory: by a copy, or at an operand. -/
def devI : Instr Nat → Bool | .ld _ (.sp .global) .. | .st _ (.sp .global) .. | .atom _ (.sp .global) .. | .red _ (.sp .global) .. | .spin _ (.sp .global) .. => true | _ => false
theorem dev_ok : ((List.range len).all fun p => match line p with
  | (none, .ld .weak (.sp .param) ..) | (none, .cpBulk ..) | (none, .prefetchMap _) => true
  | (g, i) => Lie.words i || Lie.wins false i || g.isNone && devI i && !special i) = true := by decide +kernel

namespace World
/-- What is read there and not written. -/
def Reading (W : World k d C) (e : W.E) : Prop := W.H.Data e ∧ ¬W.H.Writes e
/-- **Who touches the device's memory**: a thread itself, at an operand of its line; or a copy, which writes in the pool or behind it and reads there, the host's rows, or a matrix or its scales. -/
theorem dev_use {N : Nat → Nat} (TN : Totals W N) {e : W.E} {a x : Nat} (hl : W.H.In e (.heap a x)) (hi : ¬W.H.IsInit e) :
    (∃ (t : Thread k) (i j : Nat) (b : Access Loc Empty .thread) (rc : Rec), W.H.ev e = .own t (t, i) j (.acc b) ∧ (W.runs t)[i]? = some rc ∧ Valid (env k d t) (W.st t i) rc (W.st t (i + 1)) ∧ W.Past t i ∧ (∃ st ∈ rc.own, Ev.acc b ∈ st) ∧ (line (W.pc t i)).1 = none ∧ Plain b.op ∧ (b.op.writes = true → gwr (line (W.pc t i)).2 = true) ∧
      ∃ y ∈ gtaps (line (W.pc t i)).2, ∃ v j', (W.st t i).val (env k d t) y.1 = some v ∧ j' < y.2 ∧ v % y.2 = 0 ∧ k.allocLoc 1 (v + j') = some (.heap a x)) ∨
    (∃ (i0 : W.E) (b : Access Loc W.E .unit), W.H.ev e = .unit i0 b) ∧ ((∃ o, 192314112 ≤ o ∧ o < 371311872 ∧ k.allocLoc 1 (bufA k + o) = some (.heap a x)) ∨
      W.Reading e ∧ ((∃ o, 155611392 ≤ o ∧ o < 192314112 ∧ k.allocLoc 1 (bufA k + o) = some (.heap a x)) ∨ ∃ y ∈ Host, ∃ j < y.size k, k.allocLoc 1 (y.addr k + j) = some (.heap a x))) := by
  have GO := owed_all TN
  -- a line that names no such place touches none
  have far : ∀ {t : Thread k} {i : Nat} {rc : Rec}, (W.runs t)[i]? = some rc → Valid (env k d t) (W.st t i) rc (W.st t (i + 1)) → ((∃ n ds a, line (W.pc t i) = (none, .ld .weak (.sp .param) n ds a)) ∨ (∃ a, line (W.pc t i) = (none, .prefetchMap a)) ∨ Lie.words (line (W.pc t i)).2 = true ∨ Lie.wins false (line (W.pc t i)).2 = true) →
      (∀ us ∈ rc.unit, ∀ b ∈ us, Loc.heap a x ∉ b.fp) ∧ ∀ st ∈ rc.own, ∀ b, Ev.acc b ∈ st → Loc.heap a x ∉ b.fp := fun {t i rc} hr hv h => by
    have Nx := W.nx hr
    by_cases hw : Lie.words (line (W.pc t i)).2 = true
    · obtain ⟨h1, h2⟩ := words_rec Nx hv (g := (line (W.st t i).pc).1) rfl hw
      refine ⟨by rw [h1]; simp, fun st hst b hb hm => ?_⟩
      rcases h2 st hst b hb with h3 | ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨-, _, rfl⟩
      · rw [h3, List.mem_singleton] at hm; cases hm
      · rw [h3, List.mem_singleton] at hm; cases hm
      · rw [h3, List.mem_singleton] at hm; cases hm
      · rw [List.mem_singleton] at hm; cases hm
    rcases h with ⟨_, _, _, hln⟩ | ⟨_, hln⟩ | h | h
    · obtain ⟨_, _, _, _, -, h1, h2, -⟩ := Nx.rec_ld hln hv
      rw [h2]
      refine ⟨by simp, fun st hst b hb hm => ?_⟩
      rw [List.mem_singleton] at hst; subst hst
      obtain ⟨⟨fp, _⟩, h5, h6⟩ := List.mem_map.1 hb
      cases h6
      obtain ⟨_, -, h7⟩ := mem_elems h1 (List.fst_mem_of_mem_zipIdx h5) hm
      exact param_heap h7
    · obtain ⟨told, pick, hst⟩ := Nx.step_of hln hv
      simp only [Instr.step] at hst
      obtain ⟨_, -, hst⟩ := bind_iff.1 hst
      obtain ⟨_, -, hst⟩ := bind_iff.1 hst
      have h1 := (Prod.mk.inj (Option.some.inj hst)).1
      rw [← h1]; exact ⟨by simp, by simp⟩
    · exact absurd h hw
    · have hL := Lie.lies (shut_nh W.set t) W.set (fun g i' hg => by
        have e1 : i' = (line (W.pc t i)).2 := by change i' = (line (W.st t i).pc).2; rw [hg]
        rw [e1]; exact ⟨Bool.eq_false_iff.2 hw, h⟩) hv
      refine ⟨fun us hus b hb hm => hL.1 us hus b hb _ hm _ _ rfl, fun st hst b hb hm => ?_⟩
      rcases hL.2 st hst b hb with h3 | h3
      · rw [h3, List.mem_singleton] at hm; cases hm
      · exact h3 _ hm _ _ rfl
  have cls : ∀ {t : Thread k} {i : Nat} {rc : Rec}, (W.runs t)[i]? = some rc → Valid (env k d t) (W.st t i) rc (W.st t (i + 1)) →
      ((∀ us ∈ rc.unit, ∀ b ∈ us, Loc.heap a x ∉ b.fp) ∧ ∀ st ∈ rc.own, ∀ b, Ev.acc b ∈ st → Loc.heap a x ∉ b.fp) ∨ (∃ dw sw dst src sz mb cm gg, line (W.pc t i) = (none, .cpBulk dw sw dst src sz mb cm gg)) ∨ (line (W.pc t i)).1 = none ∧ special (line (W.pc t i)).2 = false := fun {t i rc} hr hv => by
    have hk := List.all_eq_true.1 dev_ok _ (List.mem_range.2 (W.nx hr).lt)
    split at hk
    · rename_i hln; exact .inl (far hr hv (.inl ⟨_, _, _, hln⟩))
    · rename_i hln; exact .inr (.inl ⟨_, _, _, _, _, _, _, _, hln⟩)
    · rename_i hln; exact .inl (far hr hv (.inr (.inl ⟨_, hln⟩)))
    · rename_i hln
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hk
      rcases hk with (h | h) | h
      · exact .inl (far hr hv (.inr (.inr (.inl (by change Lie.words (line (W.st t i).pc).2 = true; rw [hln]; exact h)))))
      · exact .inl (far hr hv (.inr (.inr (.inr (by change Lie.wins false (line (W.st t i).pc).2 = true; rw [hln]; exact h)))))
      · refine .inr (.inr ?_); change (line (W.st t i).pc).1 = none ∧ special (line (W.st t i).pc).2 = false; rw [hln]; exact ⟨h.1.1, h.2⟩
  cases hev : W.H.ev e with
  | init l' v => exact absurd ⟨_, _, hev⟩ hi
  | own t r j y =>
    obtain ⟨i, n, rc, rfl, hr, hx⟩ := own_pos hev
    simp only [Exec.In, Exec.fp, hev] at hl
    have hxf : y ≠ .fail := by rintro rfl; cases hl
    have hv := valid_of_ev hev hxf hr
    have hil := (List.getElem?_eq_some_iff.1 hr).1
    have hp := past_of hev
    cases y with
    | acc b =>
      obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hx
      have h1 := List.mem_of_getElem? h1
      have h2 := List.mem_of_getElem? h2
      have hl : Loc.heap a x ∈ b.fp := hl
      rcases cls hr hv with h | ⟨dw, sw, dst, src, sz, mb, cm, gg, hln⟩ | ⟨hg, hs⟩
      · exact absurd hl (h.2 st h1 b h2)
      · exfalso
        have hF := List.all_eq_true.1 copyF_ok _ (List.mem_range.2 (W.nx hr).lt)
        change copyF (W.pc t i) = true at hF
        unfold copyF at hF
        rw [hln] at hF
        obtain ⟨rfl, rfl⟩ : cm = none ∧ gg = false := by
          split at hF
          · rename_i heq; cases heq; exact ⟨rfl, rfl⟩
          · rename_i heq; cases heq; exact ⟨rfl, rfl⟩
          · cases hF
          · rename_i h1 h2 h3; exact absurd rfl (h3 _ _ _ _ _ _ _ _ _)
        obtain ⟨told, pick, hst⟩ := (W.nx hr).step_of hln hv
        obtain ⟨_, _, _, -, -, -, h3, -⟩ := Lie.bulk_units hst
        exact h3 st h1 b h2
      · obtain ⟨y, g1, g2, g3, v, j', g4, g5, g6, g7⟩ := gtap_ok W.set (W.nx hr) hv (g := (line (W.st t i).pc).1) rfl hs h1 h2 hl
        exact .inl ⟨t, i, j, b, rc, rfl, hr, hv, hp, ⟨st, h1, h2⟩, hg, g3, g2, y, g1, v, j', g4, g5, g6, g7⟩
    | meet l' o z =>
      exfalso
      obtain ⟨-, rfl, -⟩ := meets_at hr ⟨j, n, hx⟩
      cases List.mem_singleton.1 hl
    | _ => cases hl
  | unit i0 b =>
    obtain ⟨t, n, u, j, rc, b0, x', hr, h1, h2, h3, h4, h5, h6, h7, h7', -⟩ := unit_pos hev
    obtain ⟨un, h8, h9⟩ := Option.bind_eq_some_iff.1 h1
    have Nx := W.nx hr
    have hv : Valid (env k d t) (W.st t n) rc (W.st t (n + 1)) := by
      rcases Nx.next with hv | hf
      · exact hv
      · rw [(Nx.fails rfl hf).1] at h8; simp at h8
    simp only [Exec.In, Exec.fp, hev] at hl
    rw [h4] at hl
    have h8 := List.mem_of_getElem? h8
    have h9 := List.mem_of_getElem? h9
    rcases cls hr hv with h | ⟨dw, sw, dst, src, sz, mb, cm, gg, hln⟩ | ⟨-, hs⟩
    · exact absurd hl (h.1 un h8 b0 h9)
    · rcases bulk_heap GO hr (past_of h2) hv hln h8 h9 hl with ⟨o, o1, o2, o3⟩ | ⟨⟨o, v, hop⟩, H⟩
      · exact .inr ⟨⟨_, _, rfl⟩, .inl ⟨o, o1, o2, o3⟩⟩
      · refine .inr ⟨⟨_, _, rfl⟩, .inr ⟨?_, H⟩⟩
        have hop := (h7' _ _ _).1 hop
        obtain ⟨fp, op⟩ := b
        simp only at hop; subst hop
        exact ⟨.unit_read hev, by simp [Exec.Writes, Exec.acc?, hev, Op.writes]⟩
    · exact (unit_plain hr hv hs h8 h9 hl).elim

/-- **Which places of the device's memory are touched.** -/
theorem heap_event {N : Nat → Nat} (TN : Totals W N) {e : W.E} {a x : Nat} (hl : W.H.In e (.heap a x)) (hi : ¬W.H.IsInit e) :
    (∃ o, Common o ∧ k.allocLoc 1 (bufA k + o) = some (.heap a x)) ∨ (∃ j < Arr.size k .output, k.allocLoc 1 (Arr.output.addr k + j) = some (.heap a x)) ∨
      W.Reading e ∧ ((∃ o, 155611392 ≤ o ∧ o < 192314112 ∧ k.allocLoc 1 (bufA k + o) = some (.heap a x)) ∨ ∃ y ∈ Host, ∃ j < y.size k, k.allocLoc 1 (y.addr k + j) = some (.heap a x)) := by
  rcases dev_use TN hl hi with ⟨t, i, j, b, rc, hev, hr, hv, hp, ⟨st, h1, h2⟩, hg, -, -, y, g1, v, j', g4, g5, -, g7⟩ | ⟨-, ⟨o, o1, o2, o3⟩ | H⟩
  · have hil := (List.getElem?_eq_some_iff.1 hr).1
    rcases own_regs TN hil hp g1 g4 g5 with ⟨o, h3, h4⟩ | ⟨o, h3, h4, h5, h6⟩ | ⟨j2, h3, h4, -⟩
    · exact .inl ⟨o, h3, by rw [← h4]; exact g7⟩
    · refine .inr (.inr ⟨?_, .inl ⟨o, h3, h4, by rw [← h5]; exact g7⟩⟩)
      obtain ⟨g0, i0, hln⟩ : ∃ g0 i0, line (W.st t i).pc = (g0, i0) := ⟨(line _).1, (line _).2, rfl⟩
      have h6 : ldW (line (W.st t i).pc).2 = true := h6
      have hg : (line (W.st t i).pc).1 = none := hg
      rw [hln] at h6 hg
      simp only at hg; subst hg
      cases i0 with
      | ld sm sp w ds a0 =>
        cases sm with
        | strong => cases h6
        | weak =>
          obtain ⟨_, _, _, _, -, -, h7, -⟩ := (W.nx hr).rec_ld hln hv
          rw [h7, List.mem_singleton] at h1; subst h1
          obtain ⟨_, -, h8⟩ := List.mem_map.1 h2
          injection h8 with h8; subst h8
          exact ⟨.read hev, by simp [Exec.Writes, Exec.acc?, hev, Op.mapR, Op.writes]⟩
      | _ => cases h6
    · exact .inr (.inl ⟨j2, h3, by rw [← h4]; exact g7⟩)
  · exact .inl ⟨o, common_of (r := (192314112, 371311872)) (by decide) o1 o2, o3⟩
  · exact .inr (.inr H)

theorem common_host {o : Nat} (h : Common o) : ¬(155611392 ≤ o ∧ o < 192314112) := by
  obtain ⟨r, h1, h2, h3⟩ := h
  have := (by decide : ∀ r ∈ regs, r.2 ≤ 155611392 ∨ 192314112 ≤ r.1) r h1
  omega
theorem common_lt {o : Nat} (h : Common o) : o < Arr.size k .buffer := by
  obtain ⟨r, h1, h2, h3⟩ := h
  have := (by decide : ∀ r ∈ regs, r.2 ≤ 371311872) r h1
  change o < 371311872; omega

/-- **The host's part of the buffer is only read**, and all of it is written before the launch. -/
theorem safe_rows {N : Nat → Nat} (TN : Totals W N) (hx : (k.prog d).Executes W.runs W.H) : SafeBuf W 155611392 192314112 := by
  intro o l h1 h2 ho
  have hsz : o < Arr.size k .buffer := by change o < 371311872; omega
  have ho' := W.set.arr_loc .buffer hsz
  obtain rfl : l = .heap 0 o := Option.some.inj (ho.symm.trans ho')
  refine hx.read_only W.ha (W.set.arr_num (x := .buffer) (by decide) hsz) (by rw [W.he.space]; simp [KLaunch.prog, Vars.spaceOf]) fun {e} hi hl => ?_
  rcases heap_event TN hl hi with ⟨o', g1, g2⟩ | ⟨j, g1, g2⟩ | ⟨h, -⟩
  · rw [show bufA k + o' = Arr.addr k .buffer + o' from rfl, W.set.arr_loc .buffer (common_lt g1)] at g2
    cases g2; exact absurd ⟨h1, h2⟩ (common_host g1)
  · rw [W.set.arr_loc .output g1] at g2; cases g2
  · exact h
/-- **The matrices and their scales are only read.** -/
theorem safe_host {N : Nat → Nat} (TN : Totals W N) (hx : (k.prog d).Executes W.runs W.H) {y : Arr} (hy : y ∈ Host) {j : Nat} (hj : j < y.size k) : Safe W (.heap y.nth j) := by
  have hy2 : 2 ≤ y.nth ∧ y ≠ .output := by simp only [Host, List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl | rfl <;> decide
  refine hx.read_only W.ha (W.set.arr_num hy2.2 hj) (by rw [W.he.space]; simp [KLaunch.prog, Vars.spaceOf]) fun {e} hi hl => ?_
  rcases heap_event TN hl hi with ⟨o', g1, g2⟩ | ⟨j, g1, g2⟩ | ⟨h, -⟩
  · rw [show bufA k + o' = Arr.addr k .buffer + o' from rfl, W.set.arr_loc .buffer (common_lt g1)] at g2
    have := (Loc.heap.inj (Option.some.inj g2)).1; rw [← this] at hy2; exact absurd hy2.1 (by decide)
  · rw [W.set.arr_loc .output g1] at g2
    have := (Loc.heap.inj (Option.some.inj g2)).1; rw [← this] at hy2; exact absurd hy2.1 (by decide)
  · exact h
/-- **The parameters are only loaded.** -/
theorem safe_par (hx : (k.prog d).Executes W.runs W.H) {e0 : W.E} {l : Loc} (hl0 : W.H.In e0 l) (hi0 : ¬W.H.IsInit e0) (hp : Par l) : Safe W l := by
  have key : ∀ {e : W.E}, ¬W.H.IsInit e → W.H.In e l → W.Reading e ∧ ∃ q ∈ pars, ∃ j, l = .byte q.name none j := fun {e} hi hl => by
    obtain ⟨t, i, j, n, b, rc, hev, hr, hv, -, hx, hb, h⟩ := at_word hl hi (fun h => h.no_par hp) (by rintro _ _ _ _ rfl; obtain ⟨_, _, h⟩ := hp; cases h)
    obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hx
    have h1 := List.mem_of_getElem? h1
    have h2 := List.mem_of_getElem? h2
    rcases h with ⟨_, _, _, hln⟩ | hw
    · obtain ⟨_, _, _, _, -, h3, h7, -⟩ := (W.nx hr).rec_ld hln hv
      rw [h7, List.mem_singleton] at h1; subst h1
      obtain ⟨⟨fp, _⟩, h5, h8⟩ := List.mem_map.1 h2
      injection h8 with h8; subst h8
      obtain ⟨_, -, h9⟩ := mem_elems h3 (List.fst_mem_of_mem_zipIdx h5) hb
      obtain ⟨q, h10, -, h11⟩ := KLaunch.param_locate k W.set.dec.nonshared h9
      exact ⟨⟨.read hev, by simp [Exec.Writes, Exec.acc?, hev, Op.mapR, Op.writes]⟩, q, h10, _, h11⟩
    · exfalso
      have hf := (words_rec (W.nx hr) hv (g := (line (W.st t i).pc).1) rfl hw).2 st h1 b h2
      obtain ⟨_, _, rfl⟩ := hp
      rcases hf with hf | ⟨_, _, hf⟩ | ⟨_, _, hf⟩ | ⟨-, _, rfl⟩
      · rw [hf, List.mem_singleton] at hb; cases hb
      · rw [hf, List.mem_singleton] at hb; cases hb
      · rw [hf, List.mem_singleton] at hb; cases hb
      · rw [List.mem_singleton] at hb; cases hb
  obtain ⟨-, q, hq, j, rfl⟩ := key hi0 hl0
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hq
  have hini : (k.prog d).init (.byte q.name none j) = _ := KLaunch.init_arg W.set.admits (by rw [W.set.params]; exact W.set.par_names) (by rw [W.set.params]; exact hm) j
  refine hx.read_only W.ha ⟨_, hini⟩ ?_ fun hi hl => (key hi hl).1
  rw [W.he.space]
  simp only [KLaunch.prog, Vars.spaceOf]; split <;> simp
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.safe_rows
#print axioms Lachesis.MegaMoe.World.safe_host
#print axioms Lachesis.MegaMoe.World.safe_par
