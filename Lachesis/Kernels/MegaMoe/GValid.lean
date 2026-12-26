import Kernels.MegaMoe.GTab1
import Kernels.MegaMoe.GTab2
import Kernels.MegaMoe.GTab3
import Kernels.MegaMoe.GTab4

/-! # The lines on the device's memory have their step -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem g_ok : ∀ p < len, byHand.any (Nat.beq p) = true ∨ (gtaps (line p).2).isEmpty = true ∨ 118 ≤ p ∧ gOk p = true := by
  intro p hp
  have key : ∀ {a b : Nat}, ((List.range' a b).all fun p => byHand.any (Nat.beq p) || (gtaps (line p).2).isEmpty || Nat.ble 118 p && gOk p) = true → a ≤ p → p < a + b → byHand.any (Nat.beq p) = true ∨ (gtaps (line p).2).isEmpty = true ∨ 118 ≤ p ∧ gOk p = true := fun h h1 h2 => by
    have := List.all_eq_true.1 h p (List.mem_range'_1.2 ⟨h1, h2⟩)
    simpa only [Bool.or_eq_true, Bool.and_eq_true, ble_dec, decide_eq_true_eq, or_assoc] using this
  unfold len at hp
  rcases Nat.lt_or_ge p 1200 with h | h
  · exact key g_ok1 (Nat.zero_le _) h
  rcases Nat.lt_or_ge p 3500 with h' | h'
  · exact key g_ok2 h h'
  rcases Nat.lt_or_ge p 5250 with h'' | h''
  · exact key g_ok3 h' h''
  · exact key g_ok4 h'' (by omega)

/-- The sizes of what is named, and that no such line has a guard. -/
theorem g_forms : ((List.range len).all fun p => (gtaps (line p).2).isEmpty || (line p).1.isNone && (gtaps (line p).2).all fun x => [1, 2, 4, 8, 16].any (Nat.beq x.2)) = true := by decide +kernel

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- An address of `n` bytes in the device's buffer. -/
def InBuf (k : KLaunch) (v n : Nat) : Prop := bufA k ≤ v ∧ v + n ≤ bufA k + 371311872 ∧ v % n = 0 ∧ 0 < n

namespace World
/-- What each thread's given numbers are to be. -/
abbrev Owed (W : World k d C) (t : Thread k) (i : Nat) : Prop := Given W owed t i

theorem gaddr {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hg : Owed W t i) (hb : byHand.any (Nat.beq (W.pc t i)) = false) {x : Src Nat × Nat} (hx : x ∈ gtaps (line (W.pc t i)).2) : ∃ v, (W.st t i).val (env k d t) x.1 = some v ∧ InBuf k v x.2 := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  rcases g_ok _ N.lt with h | h | ⟨h118, h⟩
  · change byHand.any (Nat.beq (W.pc t i)) = true at h; rw [hb] at h; cases h
  · rw [List.isEmpty_iff] at h; change gtaps (line (W.pc t i)).2 = [] at h; rw [h] at hx; cases hx
  have h118 : 118 ≤ W.pc t i := h118
  have hs := starts_ok W t
  obtain ⟨h1, h2⟩ := wide facts_ok ranges_ok owed_ok hi.le hp hg
  have hK : Known (starts k t) (allAt facts (ranges ++ owed) (W.pc t i)) (W.pc t i) (W.ρ t i) :=
    known hi hp h118 (fun _ _ => rfl) (fit hi.le hp (le_trans (by decide) h118)).1.small fun x hx => (List.mem_append.1 hx).elim (h2 N.lt x) (h1 x)
  have h : gOk (W.pc t i) = true := h
  unfold gOk at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exfalso
    obtain ⟨c, h3, h4⟩ := List.any_eq_true.1 h
    rw [blt_dec, decide_eq_true_eq] at h4
    obtain ⟨c0, h5, h6⟩ := List.mem_flatMap.1 h3
    have := hK.cons hs (pos := false) (by simp [hK.past c0 h5]) c h6
    have h7 := this.1.trans this.2
    omega
  · have h3 := List.all_eq_true.1 h x hx
    obtain ⟨tm, h4, h5⟩ := (Option.any_eq_true _ _).1 h3
    obtain ⟨r, h6, h7⟩ := (Option.any_eq_true _ _).1 h5
    obtain ⟨y, e1, e2, e3, e4⟩ := le_ok (hK.at_ hs (by simp) h6) h7
    refine ⟨_, rd_ok N.win N.lt32 N.on.2 h4, ?_⟩
    have h8 := List.all_eq_true.1 g_forms _ (List.mem_range.2 N.lt)
    rw [Bool.or_eq_true, Bool.and_eq_true] at h8
    have h9 := List.all_eq_true.1 (h8.resolve_left (by intro h; rw [List.isEmpty_iff] at h; change gtaps (line (W.pc t i)).2 = [] at h; rw [h] at hx; cases hx)).2 x hx
    have h10 : x.2 ∣ 16 ∧ 0 < x.2 ∧ x.2 ≤ 16 := by
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, beq_dec, decide_eq_true_eq] at h9
      rcases h9 with h | h | h | h | h <;> rw [h] <;> decide
    have h11 := h10.1.trans (buf_room W).2.2
    rw [starts_one] at e1
    have e3 : y ≤ 371311872 - x.2 := e3
    have e4 : y % x.2 = 0 := by have : y % x.2 = 0 % x.2 := e4; rw [this, Nat.zero_mod]
    rw [e1]
    refine ⟨Nat.le_add_right .., by omega, ?_, h10.2.1⟩
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h11, e4, Nat.zero_mod]

theorem _root_.Lachesis.MegaMoe.InBuf.elems (W : World k d C) {v w m : Nat} (h : InBuf k v (w * m)) {t : Thread k} : ∃ ls, (env k d t).elems (.sp .global) w m v = some ls := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hB := (buf_room W).1
  obtain ⟨l, g1, -⟩ := W.set.allocAt hB h1 h2 h4 h3
  simp only [Env.elems, W.set.global, g1, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine Option.isSome_iff_exists.1 (Front.mapM_isSome fun a ha => Front.mapM_isSome fun b hb => ?_)
  rw [List.mem_range] at ha hb
  have : a * w + b < w * m := by
    calc a * w + b < a * w + w := by omega
      _ = w * (a + 1) := by ring
      _ ≤ w * m := Nat.mul_le_mul_left _ ha
  obtain ⟨l, g2, -⟩ := W.set.allocAt hB (a := v + a * w + b) (al := 1) (by omega) (by omega) Nat.one_pos (Nat.mod_one _)
  rw [g2]; rfl
theorem _root_.Lachesis.MegaMoe.InBuf.bytes (W : World k d C) {v w : Nat} (h : InBuf k v w) {t : Thread k} : (env k d t).bytes (.sp .global) w w v = some (gl k v w) :=
  W.set.glBytes t (buf_room W).1 h.1 h.2.1 h.2.2.2 h.2.2.1

/-- The global lines but for the waits. -/
def _root_.Lachesis.MegaMoe.gK : Instr Nat → Bool
  | .ld _ (.sp .global) .. | .st _ (.sp .global) .. | .atom _ (.sp .global) .. | .red _ (.sp .global) .. => true
  | _ => false
theorem _root_.Lachesis.MegaMoe.g_arity : ((List.range len).all fun p => match (line p).2 with | .atom _ _ _ o _ _ xs => Nat.beq xs.length o.arity | .red _ _ _ _ o _ xs => Nat.beq xs.length o.arity | _ => true) = true := by decide +kernel

theorem _root_.Lachesis.MegaMoe.g_none : ((List.range len).all fun p => !gK (line p).2 || (line p).1.isNone) = true := by decide +kernel

theorem g_valid {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hk : gK (line (W.pc t i)).2 = true) (ha : ∀ x ∈ gtaps (line (W.pc t i)).2, ∃ v, (W.st t i).val (env k d t) x.1 = some v ∧ InBuf k v x.2) : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hf := List.all_eq_true.1 g_forms _ (List.mem_range.2 N.lt)
  have hr := List.all_eq_true.1 g_arity _ (List.mem_range.2 N.lt)
  obtain ⟨g, i1, hl⟩ : ∃ g i1, line (W.st t i).pc = (g, i1) := ⟨_, _, rfl⟩
  rw [show line (W.pc t i) = (g, i1) from hl] at hk ha
  rw [hl] at hf hr
  have hg : g = none := by
    have h := List.all_eq_true.1 g_none _ (List.mem_range.2 N.lt)
    rw [hl] at h; simp only [hk, Bool.not_true, Bool.false_or] at h; exact Option.isNone_iff_eq_none.1 h
  subst hg
  have ops : ∀ {xs : List (Src Nat)}, (∀ a ∈ xs, a ∈ i1.srcs) → ∃ vs, xs.mapM ((W.st t i).val (env k d t)) = some vs ∧ vs.length = xs.length := fun {xs} hx => by
    obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.1 (Front.mapM_isSome (l := xs) (f := (W.st t i).val (env k d t)) fun a ha => by obtain ⟨tm, -, hv⟩ := N.reads hl a (List.mem_append_right _ (hx a ha)); rw [hv]; rfl)
    exact ⟨vs, hvs, (Front.mapM_getElem? hvs).1⟩
  let told0 : Told := ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩
  suffices hs : ∃ told pick q, i1.step (env k d t) (W.st t i) told pick = some q by
    obtain ⟨told, pick, q, hq⟩ := hs
    exact N.takes (N.valid_of hl hq)
  cases i1 with
  | ld sm sp w ds a =>
    cases sp with
    | cluster | generic => cases hk
    | sp z =>
      cases z <;> first | (exfalso; cases hk; done) | skip
      obtain ⟨v, h1, h2⟩ := ha _ (List.mem_singleton_self _)
      obtain ⟨ls, h3⟩ := h2.elems W (t := t)
      exact ⟨told0, .all, _, bind_eq h1 (bind_eq h3 rfl)⟩
  | st sm sp w a xs =>
    cases sp with
    | cluster | generic => cases hk
    | sp z =>
      cases z <;> first | (exfalso; cases hk; done) | skip
      obtain ⟨v, h1, h2⟩ := ha _ (List.mem_singleton_self _)
      obtain ⟨ls, h3⟩ := h2.elems W (t := t)
      obtain ⟨vs, h4, -⟩ := ops (xs := xs) fun a ha => List.mem_cons_of_mem _ ha
      exact ⟨told0, .all, _, bind_eq h1 (bind_eq h3 (bind_eq h4 rfl))⟩
  | atom sm sp w o x a xs =>
    cases sp with
    | cluster | generic => cases hk
    | sp z =>
      cases z <;> first | (exfalso; cases hk; done) | skip
      obtain ⟨v, h1, h2⟩ := ha _ (List.mem_singleton_self _)
      obtain ⟨vs, h4, h5⟩ := ops (xs := xs) fun a ha => List.mem_cons_of_mem _ ha
      simp only [Nat.beq_eq] at hr
      exact ⟨told0, .all, _, bind_eq h1 (bind_eq (h2.bytes W) (bind_eq h4 (bind_eq (a := ()) (guard_iff.2 (by rw [List.length_map, h5, hr])) rfl)))⟩
  | red sm sp w m o a xs =>
    cases sp with
    | cluster | generic => cases hk
    | sp z =>
      cases z <;> first | (exfalso; cases hk; done) | skip
      obtain ⟨v, h1, h2⟩ := ha _ (List.mem_singleton_self _)
      obtain ⟨ls, h3⟩ := h2.elems W (t := t)
      obtain ⟨vs, h4, h5⟩ := ops (xs := xs) fun a ha => List.mem_cons_of_mem _ ha
      simp only [Nat.beq_eq] at hr
      exact ⟨told0, .all, _, bind_eq h1 (bind_eq h3 (bind_eq h4 (bind_eq (a := ()) (guard_iff.2 (by rw [h5, hr])) rfl)))⟩
  | _ => cases hk

/-- The waits on the device's memory but for the scheduler's two. -/
def _root_.Lachesis.MegaMoe.spinOk (p : Nat) : Bool := match line p with
  | (g, .spin _ sp w d _ body x pos) => Nat.beq p 2674 || Nat.beq p 2677 || g.isNone && pos && !(Nat.beq d x) && decide (sp = .sp .global) && (match body with
    | [(.setp c n sg, y, [.reg e, b])] => Nat.beq x y && Nat.beq d e && Nat.beq n (8 * w) && Nat.ble 1 w && (rd (bankAt p) b).isSome && (match b with | .reg r => !(Nat.beq r d) | .imm _ => true | _ => false) && (match c, b with
      | .ne, _ => !sg
      | .eq, _ => !sg
      | _, .imm m => [0, 2 ^ 31].any fun v => Nat.blt v (2 ^ (8 * w)) && c.on n sg v m
      | _, _ => false)
    | _ => false)
  | _ => true
theorem _root_.Lachesis.MegaMoe.spins_ok : ((List.range len).all spinOk) = true := by decide +kernel

theorem spin_valid {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) {g : Guard Nat} {sm : Strength Rd} {sp : Win} {w u : Nat} {a : Src Nat} {body : LoopBody Nat} {x : Nat} {pos : Bool} (hl : line (W.pc t i) = (g, .spin sm sp w u a body x pos)) (hn : W.pc t i ≠ 2674 ∧ W.pc t i ≠ 2677)
    (ha : ∃ v, (W.st t i).val (env k d t) a = some v ∧ InBuf k v w) : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have h := List.all_eq_true.1 spins_ok _ (List.mem_range.2 N.lt)
  change spinOk (W.pc t i) = true at h
  unfold spinOk at h
  rw [hl] at h
  simp only [beq_dec, decide_eq_false hn.1, decide_eq_false hn.2, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨hg, rfl⟩, hux⟩, rfl⟩, h⟩ := h
  obtain rfl := Option.isNone_iff_eq_none.1 hg
  obtain ⟨v, h1, h2⟩ := ha
  split at h
  swap
  · cases h
  rename_i c n sg y e b
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hw⟩, hrd⟩, hbu⟩, h⟩ := h
  rw [ble_dec, decide_eq_true_eq] at hw
  obtain ⟨tm, htm⟩ := Option.isSome_iff_exists.1 hrd
  have hb := rd_ok N.win N.lt32 N.on.2 htm
  generalize tm.eval (W.ρ t i) = m at hb
  have hbc : (∃ r, b = .reg r ∧ r ≠ u) ∨ b = .imm m := by
    split at hbu
    · exact .inl ⟨_, rfl, by simpa using hbu⟩
    · cases hb; exact .inr rfl
    · cases hbu
  -- the operand is not what the loop writes
  have hbx : ∀ z, ((W.st t i).set u z).val (env k d t) b = some m := fun z => by
    rcases hbc with ⟨r, rfl, hr⟩ | rfl
    · change (if r = u then some z else (W.st t i).regs r) = _; rw [ite_eq_right hr]; exact hb
    · rfl
  have hp1 : 1 < 2 ^ (8 * w) := Nat.one_lt_two_pow (by omega)
  -- some value keeps the thread waiting
  obtain ⟨z, h3, h4⟩ : ∃ z, z < 2 ^ (8 * w) ∧ c.on (8 * w) sg z m = true := by
    split at h
    · rw [Bool.not_eq_true'] at h; subst h
      by_cases h0 : m % 2 ^ (8 * w) = 0
      · refine ⟨1, hp1, ?_⟩
        simp only [Cmp.on, Cmp.test, Bool.false_eq_true, ite_false, bne_iff_ne, ne_eq, Nat.cast_inj]; rw [Nat.mod_eq_of_lt hp1]; omega
      · refine ⟨0, by omega, ?_⟩
        simp only [Cmp.on, Cmp.test, Bool.false_eq_true, ite_false, bne_iff_ne, ne_eq, Nat.cast_inj]; rw [Nat.zero_mod]; omega
    · rw [Bool.not_eq_true'] at h; subst h
      have h0 := Nat.mod_lt m (show 0 < 2 ^ (8 * w) by omega)
      refine ⟨m % 2 ^ (8 * w), h0, ?_⟩
      simp only [Cmp.on, Cmp.test, Bool.false_eq_true, ite_false, beq_iff_eq, Nat.cast_inj]; rw [Nat.mod_mod]
    · obtain ⟨z, -, h5⟩ := List.any_eq_true.1 h
      rw [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at h5
      cases hb; exact ⟨z, h5⟩
    · cases h
  have hit : iter (env k d t) (W.st t i) u [(.setp c (8 * w) sg, x, [.reg u, b])] z = some (((W.st t i).set u z).set x 1) := by
    have e1 : ((W.st t i).set u z).val (env k d t) (.reg u) = some z := by change (if u = u then some z else _) = _; rw [ite_eq_left rfl]
    have e2 : (AluOp.setp c (8 * w) sg).unspec [z, m] = none := rfl
    have e3 : AluOp.apply (.setp c (8 * w) sg) [z, m] = 1 := by rw [op_setp, h4]; rfl
    simp only [iter, runBody, List.mapM_cons, List.mapM_nil, e1, hbx z, e2, e3, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    rfl
  obtain ⟨cnd, hcl⟩ : ∃ cnd, Cond.loop (env k d t) (W.st t i) u [(.setp c (8 * w) sg, x, [.reg u, b])] x true = some cnd := by
    refine Option.isSome_iff_exists.1 ?_
    rcases hbc with ⟨r, rfl, hr⟩ | rfl
    · have hb : (W.st t i).regs r = some m := hb
      simp [Cond.loop, closeBody, Src.reg?, TState.val, hb, Option.filter, Ne.symm hr, hr]
    · simp [Cond.loop, closeBody, Src.reg?, TState.val, Option.filter]
  have hev : cnd.eval (.num z) = some false := by
    rw [Cond.loop_iter hcl (by simp) z, hit]; simp [TState.set]
  obtain ⟨q, hq⟩ : ∃ q, (Instr.spin sm (.sp .global) w u a [(.setp c (8 * w) sg, x, [.reg u, b])] x true).step (env k d t) (W.st t i) ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ ⟨fun _ => z, fun _ _ _ => none⟩ = some q := by
    simp only [Instr.step]
    refine bind_ex h1 (bind_ex (h2.bytes W) (bind_ex hcl (bind_ex (a := ()) ?_ ⟨_, rfl⟩)))
    rw [guard_iff]; exact ⟨h3, hev⟩
  exact N.takes (N.valid_of hl hq)
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.spin_valid
