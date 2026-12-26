import Kernels.MegaMoeEightGpus.UseF

/-! # The tokens: who reads them, and behind what

A rank's rows, their experts, weights and scales are only read: the rank's own behind the thread's wait for the writer (279); another rank's by the pull (680, 687, 705, 716), whose thread has waited at 491 till all eight ranks had announced, with a proxy fence behind it (531). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- The pull's lines at another rank's rows. -/
def pullLs : List Nat := [680, 687, 705, 716]
/-- The loads among the tokens. -/
def tokenLs : List Nat := [306, 453, 687, 705, 716, 5842]
theorem token_lines : (allL.all fun x => Nat.beq x.1 5857 || Nat.ble x.2.2.2 At.token || Nat.ble At.sharedInner x.2.2.1 || tokenLs.any (Nat.beq x.1) && (Nat.beq x.2.1 1 || pullLs.any (Nat.beq x.1))) = true ∧
    (tokenLs.all fun p => match line p with | (none, .ld .weak ..) => true | _ => false) = true := by decide +kernel
theorem pull_doms : domOk 493 [(494, 1088), (6487, 6492)] = true ∧ domOk 531 [(532, 1088), (6487, 6492)] = true ∧ domOk 279 [(280, 6502)] = true ∧ line 531 = (none, .fence (.proxy (.sp .global))) ∧ line 279 = (none, .asyncWait .grid) := by decide +kernel

theorem lane_test : predT 493 = [487, 492] ∧ headOf 492 ≤ 491 ∧ line 487 = (some (350, true), .bra 493) ∧ look (bankAt 487) 350 = some (.binary (.setp .gt 32 false) (.unary .mov (.var 2)) (.lit 47)) := by decide +kernel
theorem copies_late : ((List.range len).all fun p => !copyG (line p).2 || Nat.ble 280 p && Nat.blt p 6502) = true := by decide +kernel

/-- What the wait at 491 has heard: all ranks (`FarewellAll`: `World.poll_seen`). -/
def Polled (W : World k C) : Prop := ∀ {t : Thread k} {i : Nat}, i < (W.runs t).length → W.Past t (i + 1) → W.pc t i = 491 → ∃ (d : Fin 8) (x : Fin 48) (p : W.E) (y : Ev Loc), d.val = k.r ∧ W.H.ev p = .own t (t, i) 1 y ∧ W.H.tcgen05 p = false ∧ W.X.ranks.poll k.j d x p

namespace World
/-- An event of record `i` of thread `t`, or what that record issued. -/
def From (W : World k C) (e : W.E) (t : Thread k) (i : Nat) : Prop := (∃ j y, W.H.ev e = .own t (t, i) j y) ∨ ∃ i0 b y, W.H.ev e = .unit i0 b ∧ W.H.ev i0 = .own t (t, i) 0 y
/-- **A pull at another rank's row**: a load of the row's expert, weight or scales, or the copy of the row (680). -/
def Pulls (W : World k C) (e : W.E) (t : Thread k) (i : Nat) : Prop := (W.pc t i ∈ pullLs ∧ ∃ j y, W.H.ev e = .own t (t, i) j y) ∨ W.pc t i = 680 ∧ ∃ i0 b y, W.H.ev e = .unit i0 b ∧ W.H.ev i0 = .own t (t, i) 0 y
theorem Pulls.at_ {e : W.E} {t : Thread k} {i : Nat} (h : W.Pulls e t i) : 532 ≤ W.pc t i ∧ W.pc t i < 1088 := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · exact (by decide : ∀ p ∈ pullLs, 532 ≤ p ∧ p < 1088) _ h
  · omega
theorem From.later {e w : W.E} {t : Thread k} {i i' j : Nat} {y : Ev Loc} (h : W.From e t i) (hw : W.H.ev w = .own t (t, i') j y) (hi : i' < i) : W.H.Later w e := by
  rcases h with ⟨j', y', h⟩ | ⟨i0, b, y', h, h0⟩
  · exact .inl (W.X.po hw h (.inl hi))
  · exact .inr ⟨i0, by simp [Exec.issueOf, h], W.X.po hw h0 (.inl hi)⟩

/-- A thread past line 279 has waited there for the writer. -/
theorem waited_writer {e : W.E} {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 280 ≤ W.pc t i ∧ W.pc t i < 6502) (he : W.From e t i) : PastWait W e := by
  obtain ⟨-, -, d3, -, l2⟩ := pull_doms
  obtain ⟨j, j1, j2, -⟩ := (W.way t).since_dom d3 hi.le (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact h) (h.2.trans (by decide))
  have hj : j < (W.runs t).length := by omega
  have N := W.nx (List.getElem?_eq_getElem hj)
  have hl : line (W.st t j).pc = (none, .asyncWait .grid) := (congrArg line j2).trans l2
  have hv : Valid (env k t) (W.st t j) (W.runs t)[j] (W.st t (j + 1)) := N.takes (N.valid_of hl (told := ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩) (pick := .all) rfl)
  obtain ⟨told, pick, h1⟩ := N.step_of hl hv
  simp only [Instr.step, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨w, hw⟩ := hp j j1 (k' := 0) (j := 0) (z := .asyncWait .grid) ((own_of (List.getElem?_eq_getElem hj)).2 (by rw [← h1.1]; rfl))
  exact ⟨w, t, j, 0, hw, he.later hw j1⟩

/-- A pull comes behind its thread's wait for all ranks; a copy, behind the fence that follows it too. -/
theorem behind_poll (Q : Polled W) {e : W.E} {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 532 ≤ W.pc t i ∧ W.pc t i < 1088) (he : W.From e t i) (pl : W.H.Plain e) (hx : W.H.proxy e = .generic ∨ W.H.proxy e = .async ∧ ∀ l, W.H.In e l → W.H.space l = .global) :
    ∃ (d : Fin 8) (x : Fin 48) (p : W.E), d.val = k.r ∧ W.X.ranks.poll k.j d x p ∧ Behind_ W p e := by
  obtain ⟨d1, d2, -, l1, -⟩ := pull_doms
  have T := W.way t
  have hl : W.pc t i < tlen := by unfold tlen; omega
  obtain ⟨j, j1, j2, j3⟩ := T.since_dom d2 hi.le (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact .inl h) hl
  have j2 : W.pc t j = 531 := j2
  obtain ⟨m, m1, m2⟩ : ∃ m < j, W.pc t m = 491 := by
    obtain ⟨n, n1, n2, -⟩ := T.since_dom d1 (i := j) (by omega) (show within _ (W.pc t j) = true by rw [j2]; decide) (show W.pc t j < tlen by rw [j2]; decide)
    have n2 : W.pc t n = 493 := n2
    obtain ⟨b1, b2, b3, b4⟩ := lane_test
    have h0 : n ≠ 0 := fun h0 => by
      have h1 := T.pc0; have h2 := T.code.cases
      subst h0; change W.pc t 0 = _ at h1; omega
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hn : n < (W.runs t).length := by omega
    have hpr := (T.came hn (by change W.pc t (n + 1) < tlen; rw [n2]; decide) (by change W.pc t (n + 1) ≠ 0; rw [n2]; decide)).2
    change W.pc t n ∈ (match cutOf (W.pc t (n + 1)) with | some _ => predT (W.pc t (n + 1)) | none => [W.pc t (n + 1) - 1]) at hpr
    obtain ⟨B, hB⟩ := Option.isSome_iff_exists.1 (by decide +kernel : (cutOf 493).isSome)
    rw [n2, hB] at hpr
    simp only [b1, List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with h | h
    · exfalso
      have hb := (took_br hn h b3 b4).1 (by rw [n2]; decide)
      have hln : W.ρ t n 2 < 32 := by
        obtain ⟨-, -, h2⟩ := T.inv hn.le
        rw [h2 _ (by decide)]; change ((env k t).start.regs _).getD 0 < _; rw [W.set.initial t]; exact ln_lt t
      simp only [Term.eval, op_gt, op_mov] at hb
      exact hb (ite_eq_right (by omega))
    · obtain ⟨c1, c2, -, -⟩ := T.at_ (q := 491) hn.le h (by decide) b2 (by decide)
      exact ⟨n - (492 - 491), by omega, c2⟩
  obtain ⟨d, x, p, y, hd, ev, tc, hpoll⟩ := Q (i := m) (by omega) (hp.mono (by omega)) m2
  refine ⟨d, x, p, hd, hpoll, ?_⟩
  rcases hx with hx | ⟨hx, hsp⟩
  · exact .inl ⟨hx, (he.later ev (by omega)).path tc pl⟩
  · right
    have hj : j < (W.runs t).length := by omega
    have N := W.nx (List.getElem?_eq_getElem hj)
    have hl : line (W.st t j).pc = (none, .fence (.proxy (.sp .global))) := (congrArg line j2).trans l1
    have hv : Valid (env k t) (W.st t j) (W.runs t)[j] (W.st t (j + 1)) := N.takes (N.valid_of hl (told := ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩) (pick := .all) rfl)
    obtain ⟨told, pick, h1⟩ := N.step_of hl hv
    simp only [Instr.step, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨g, hg⟩ := hp j j1 (k' := 0) (j := 0) (z := .fence (.proxy (.sp .global))) ((own_of (List.getElem?_eq_getElem hj)).2 (by rw [← h1.1]; rfl))
    have tg : W.H.tcgen05 g = false := by simp [Exec.tcgen05, hg]
    have L := he.later hg j1
    refine ⟨g, Later.path (.inl (W.X.po ev hg (.inl m1))) tc ⟨tg, fun i' hi' => by simp [Exec.issueOf, hg] at hi'⟩, ⟨L.origin, ?_⟩, L.path tg pl⟩
    simp only [hg]
    exact ⟨trivial, hx, fun l hl => ⟨hsp l hl, fun h => by cases h⟩⟩

/-- **The tokens are only read**, plainly; the rank's own behind the wait for the writer, another's by a pull behind the wait for all ranks. -/
theorem token_read (K : Fetches W) (F : Tails W) (Q : Polled W) (T : ∀ (t : Thread k) i, i < (W.runs t).length → W.Past t i → Told' W t i) {e : W.E} {q o : Nat} (hM : W.Mine e) (hmo : W.H.IsMemOp e) (hq : q < 8) (h1 : At.token ≤ o) (h2 : o < At.sharedInner) (hl : W.H.In e (bufOf q o)) :
    (W.H.Data e ∧ ¬W.H.Writes e) ∧ W.H.proxy e ≠ .tensormap ∧ W.H.proxy e ≠ .texture ∧
      (q = k.r ∧ PastWait W e ∨ ∃ (t : Thread k) (i : Nat), i < (W.runs t).length ∧ W.Past t i ∧ W.Pulls e t i ∧ ∃ (d : Fin 8) (x : Fin 48) (p : W.E), d.val = k.r ∧ W.X.ranks.poll k.j d x p ∧ Behind_ W p e) := by
  have hw : ¬W.H.Writes e := fun hw => (World.stores hM hw hq hl).2 ⟨h1, h2⟩
  obtain ⟨pl, px, hall⟩ := use_plain hM hmo hl
  have hsp : ∀ l, W.H.In e l → W.H.space l = .global := fun l h => by
    obtain ⟨m, b, rfl⟩ := hall l h
    rw [W.he.space]; rfl
  have fin : ∀ {t : Thread k} {i : Nat}, i < (W.runs t).length → W.Past t i → W.From e t i → (280 ≤ W.pc t i ∧ W.pc t i < 6502) → (q = k.r ∨ W.Pulls e t i) → W.H.proxy e ≠ .texture → _ := fun {t i} hi hp he h h' ht => (h'.imp (fun h' => ⟨h', waited_writer hi hp h he⟩) fun h' =>
    ⟨t, i, hi, hp, h', behind_poll Q hi hp h'.at_ he pl (by
      cases h3 : W.H.proxy e with
      | generic => exact .inl rfl
      | async => exact .inr ⟨rfl, hsp⟩
      | tensormap => exact absurd h3 px
      | texture => exact absurd h3 ht)⟩ : (q = k.r ∧ PastWait W e ∨ ∃ (t : Thread k) (i : Nat), i < (W.runs t).length ∧ W.Past t i ∧ W.Pulls e t i ∧ ∃ (d : Fin 8) (x : Fin 48) (p : W.E), d.val = k.r ∧ W.X.ranks.poll k.j d x p ∧ Behind_ W p e))
  rcases touches F T hM hmo hl with ⟨t, i, j, a, L, -, -, x, hx, x1, x2, x3, x4⟩ | ⟨_, _, _, _, _, hm, _⟩ | ⟨t, i, i0, b, c, ev, ev0, hi, hp, ln, ⟨v, hr⟩, h⟩ | ⟨_, _, _, hw', _, _⟩
  · have h3 := List.all_eq_true.1 token_lines.1 x hx
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_dec, ble_dec, decide_eq_true_eq, List.any_eq_true] at h3
    rcases h3 with ((h3 | h3) | h3) | ⟨⟨p, h3, rfl⟩, h4⟩
    · exfalso
      obtain ⟨y, hy, v, j', hv, hj, ha⟩ := L.at_
      obtain ⟨q', hq', -, z, h7, h8, h9⟩ := fetch_site K L.lt L.past (x1.symm.trans h3) hy hv
      obtain ⟨-, rfl⟩ := ha.same W.set hq' (by rw [h7, Nat.add_assoc]) (num_fetch h8 h9 hj).1
      unfold At.token at h1; omega
    · omega
    · omega
    · have h5 := List.all_eq_true.1 token_lines.2 _ h3
      rw [x1] at h5
      obtain ⟨rc, hr, hv, st, h6, h7⟩ := L.has
      split at h5
      · rename_i hln
        obtain ⟨_, _, _, _, -, -, rfl, -⟩ := (W.nx hr).rec_ld hln hv
        rw [List.mem_singleton] at h6; subst h6
        obtain ⟨_, -, h8⟩ := List.mem_map.1 h7
        injection h8 with h8; subst h8
        have ev := L.ev
        have ht : W.H.proxy e ≠ .texture := by simp [Exec.proxy, ev]
        refine ⟨⟨.read ev, hw⟩, px, ht, fin L.lt L.past (.inl ⟨_, _, ev⟩) ?_ ?_ ht⟩
        · exact (by decide : ∀ p ∈ tokenLs, 280 ≤ p ∧ p < 6502) _ (x1 ▸ h3)
        · rcases h4 with h4 | ⟨p, h4, rfl⟩
          · exact .inl (x2 h4)
          · exact .inr (.inl ⟨x1 ▸ h4, _, _, ev⟩)
      · cases h5
  · exact absurd hm.symm (tensor_ne hq)
  · obtain ⟨f, op⟩ := b
    simp only at hr; subst hr
    have ht : W.H.proxy e ≠ .texture := by
      simp only [Exec.proxy, ev, Op.operand?]
      change (if _ then Proxy.async else Proxy.generic) ≠ Proxy.texture; split <;> simp
    have h3 := List.all_eq_true.1 copies_late _ (List.mem_range.2 (W.nx (List.getElem?_eq_getElem hi)).lt)
    rw [show (W.st t i).pc = W.pc t i from rfl, ln, Bool.not_true, Bool.false_or, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, decide_eq_true_eq] at h3
    refine ⟨⟨.unit_read ev, hw⟩, px, ht, fin hi hp (.inr ⟨i0, _, _, ev, ev0⟩) h3 ?_ ht⟩
    rcases h with ⟨h, -⟩ | ⟨-, rfl, -⟩ | ⟨rfl, -⟩ | ⟨_, _, hm⟩
    · exact .inr (.inr ⟨h, _, _, _, ev, ev0⟩)
    · exact .inl rfl
    · exact .inl rfl
    · exact absurd hm.symm (tensor_ne hq)
  · exact absurd hw' hw
end World
end Lachesis.MegaMoeEightGpus
