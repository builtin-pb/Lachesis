import Kernels.MegaMoeEightGpus.GTab1
import Kernels.MegaMoeEightGpus.GTab2
import Kernels.MegaMoeEightGpus.GTab3
import Kernels.MegaMoeEightGpus.GTab4
import Kernels.MegaMoeEightGpus.Give
import Kernels.MegaMoeEightGpus.Tm

/-! # The lines on the device's memory have their step -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem g_ok : ∀ p < tlen, byHand.any (Nat.beq p) = true ∨ (gtaps (line p).2).isEmpty = true ∨ 118 ≤ p ∧ gOk p = true := by
  intro p hp
  have key : ∀ {a b : Nat}, ((List.range' a b).all fun p => byHand.any (Nat.beq p) || (gtaps (line p).2).isEmpty || Nat.ble 118 p && gOk p) = true → a ≤ p → p < a + b → byHand.any (Nat.beq p) = true ∨ (gtaps (line p).2).isEmpty = true ∨ 118 ≤ p ∧ gOk p = true := fun h h1 h2 => by
    have := List.all_eq_true.1 h p (List.mem_range'_1.2 ⟨h1, h2⟩)
    simpa only [Bool.or_eq_true, Bool.and_eq_true, ble_dec, decide_eq_true_eq, or_assoc] using this
  rcases Nat.lt_or_ge p 1200 with h | h
  · exact key g_ok1 (Nat.zero_le _) h
  rcases Nat.lt_or_ge p 3500 with h' | h'
  · exact key g_ok2 h h'
  rcases Nat.lt_or_ge p 5250 with h'' | h''
  · exact key g_ok3 h' h''
  · exact key g_ok4 h'' (by change p < 6503 at hp; omega)

/-- The sizes of what is named, and that no such line has a guard. -/
theorem g_forms : ((List.range len).all fun p => (gtaps (line p).2).isEmpty || (line p).1.isNone && (gtaps (line p).2).all fun x => [1, 2, 4, 8, 16].any (Nat.beq x.2)) = true := by decide +kernel

variable {k : Job} {C : Calls} {W : World k C}

theorem g_size {p : Nat} (hp : p < len) {x : Src Nat × Nat} (hx : x ∈ gtaps (line p).2) : x.2 ∣ 16 ∧ 0 < x.2 := by
  have h8 := List.all_eq_true.1 g_forms _ (List.mem_range.2 hp)
  rw [Bool.or_eq_true, Bool.and_eq_true] at h8
  have h9 := List.all_eq_true.1 (h8.resolve_left (by intro h; rw [List.isEmpty_iff] at h; rw [h] at hx; cases hx)).2 x hx
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, beq_dec, decide_eq_true_eq] at h9
  rcases h9 with h | h | h | h | h <;> rw [h] <;> decide

namespace World
/-- What a thread's numbers are known to be at a line, given what it is owed. -/
theorem known_at {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hg : W.Owed t i) (h118 : 118 ≤ W.pc t i ∧ W.pc t i < 6503) : Known (starts k C t) (knownAt facts (ranges ++ owed) (W.pc t i)) (W.pc t i) (W.ρ t i) := by
  obtain ⟨h1, h2⟩ := wide facts_ok ranges_ok owed_ok hi.le hp hg.1 fun j hj => hg.2 j hj.le
  exact known hi hp h118 (fun _ _ => rfl) (fit hi.le hp (by omega)).1.small fun x hx => (List.mem_append.1 hx).elim (hg.2 i le_rfl x) fun hx => (List.mem_append.1 hx).elim (h2 h118.2 x) (h1 x)

/-- An address that a range counts from a buffer lies there. -/
theorem in_buf (W : World k C) {t : Thread k} {v n : Nat} {r : Iv} (h : InIv (starts k C t) v r) (hn : n ∣ 16 ∧ 0 < n) (hb : r.b = 1 ∨ r.b = 4) (hl : r.le ⟨r.b, 0, At.size - n, n, 0⟩ = true) : InBuf k C v n := by
  obtain ⟨s, y, e0, e1, e2, e3, e4⟩ := le_ok h hl
  have h5 : ∃ q < 8, s = C.buffer k.r q := by rcases hb with hb | hb <;> rw [hb] at e0 <;> [exact ⟨k.r, W.set.gpu, e0⟩; exact e0]
  obtain ⟨q, hq, rfl⟩ := h5
  obtain ⟨-, h6, h7⟩ := buf_room W hq
  rw [show wrap r.b = 0 by rcases hb with hb | hb <;> rw [hb] <;> exact wrap_off (by decide) (by decide), Nat.modEq_zero_iff] at e1
  have e3 : y ≤ At.size - n := e3
  have e4 : y % n = 0 := by have : y % n = 0 % n := e4; rw [this, Nat.zero_mod]
  have h8 : n ≤ 16 := Nat.le_of_dvd (by decide) hn.1
  have h9 : (16 : Nat) ≤ At.size := by decide
  refine ⟨q, hq, by omega, by omega, ?_, hn.2⟩
  rw [e1, Nat.add_mod, Nat.mod_eq_zero_of_dvd (hn.1.trans ((by decide : 16 ∣ 128).trans h7)), e4, Nat.zero_mod]

/-- **An address of the device's memory lies in a rank's buffer**, on its size. -/
theorem gaddr {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hg : W.Owed t i) (hl : W.pc t i < 6503) (hb : byHand.any (Nat.beq (W.pc t i)) = false) {x : Src Nat × Nat} (hx : x ∈ gtaps (line (W.pc t i)).2) : ∃ v, (W.st t i).val (env k t) x.1 = some v ∧ InBuf k C v x.2 := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  rcases g_ok _ hl with h | h | ⟨h118, h⟩
  · change byHand.any (Nat.beq (W.pc t i)) = true at h; rw [hb] at h; cases h
  · rw [List.isEmpty_iff] at h; change gtaps (line (W.pc t i)).2 = [] at h; rw [h] at hx; cases hx
  have hs := starts_ok W t
  have hK := known_at hi hp hg ⟨h118, hl⟩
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
    rw [Bool.and_eq_true, Bool.or_eq_true, beq_dec, beq_dec, decide_eq_true_eq, decide_eq_true_eq] at h7
    exact ⟨_, rd_ok N.win N.lt32 N.on.2 h4, in_buf W (hK.at_ hs (by simp) h6) (g_size N.lt hx) h7.1 h7.2⟩

/-- The two windows that name global memory. -/
def _root_.Lachesis.MegaMoeEightGpus.globW : Win → Bool | .sp .global | .generic => true | _ => false

/-- **A generic address in a rank's buffer is a global one.** -/
theorem gen_eq (W : World k C) {t : Thread k} {w : Win} (hw : globW w = true) {al v q : Nat} (hq : q < 8) (h1 : C.buffer k.r q ≤ v) (h2 : v < C.buffer k.r q + At.size) : (env k t).locate w al v = (k.ℓ.allocLoc al v).map k.own := by
  cases w with
  | sp z => cases z <;> first | exact W.set.global t al v | cases hw
  | cluster => cases hw
  | generic =>
    rw [env_at]
    refine congrArg _ ?_
    obtain ⟨A, hA, a1, a2⟩ := (buf_room W hq).1
    have hD := W.set.alone.dec
    have w1 := W.set.admits.windows A hA .shared _ _ rfl
    have w2 := W.set.admits.windows A hA .local _ _ rfl
    have hn : (k.g.d.vars k.ℓ.dyn).locateIn k.ℓ.clusters t.1 t.2 .generic al v = none := by
      have h3 : ¬(sharedGeneric ≤ v ∧ v - sharedGeneric < PTX.vol k.ℓ.clusters.shape * PTX.ctaSharedWindow) := by
        change ¬(sharedGeneric ≤ v ∧ v - sharedGeneric < PTX.vol k.ℓ.cluster * PTX.ctaSharedWindow); omega
      have h4 : ¬(localGeneric ≤ v ∧ v - localGeneric < slotSpace) := by omega
      simp only [Vars.locateIn_generic, h3, h4, ite_false, k.g.d.vars_locate _ (sp := .global) (by decide), KDecoded.locate_none hD.nonshared par_space (sp := .global) (by decide) (by decide)]
    change k.ℓ.locate k.g.d t.1 t.2 .generic al v = _
    simp only [KLaunch.locate, hn]
/-- The bytes of a place in a buffer. -/
theorem _root_.Lachesis.MegaMoeEightGpus.InBuf.elems (W : World k C) {v w m : Nat} (h : InBuf k C v (w * m)) {t : Thread k} {sp : Win} (hw : globW sp = true) : ∃ ls, (env k t).elems sp w m v = some ls := by
  obtain ⟨q, hq, h1, h2, h3, h4⟩ := h
  have hB := (buf_room W hq).1
  obtain ⟨l, g1, -⟩ := W.set.allocAt hB h1 h2 h4 h3
  simp only [Env.elems, gen_eq W hw hq h1 (by omega), g1, Option.map_some, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine Option.isSome_iff_exists.1 (Front.mapM_isSome fun a ha => Front.mapM_isSome fun b hb => ?_)
  rw [List.mem_range] at ha hb
  have : a * w + b < w * m := by
    calc a * w + b < a * w + w := by omega
      _ = w * (a + 1) := by ring
      _ ≤ w * m := Nat.mul_le_mul_left _ ha
  obtain ⟨l, g2, -⟩ := W.set.allocAt hB (a := v + a * w + b) (al := 1) (by omega) (by omega) Nat.one_pos (Nat.mod_one _)
  rw [gen_eq W hw hq (by omega) (by omega), g2]; rfl
theorem _root_.Lachesis.MegaMoeEightGpus.InBuf.bytes (W : World k C) {v w : Nat} (h : InBuf k C v w) {t : Thread k} : (env k t).bytes (.sp .global) w w v = some (gl k v w) := by
  obtain ⟨q, hq, h1, h2, h3, h4⟩ := h
  exact W.set.glBytes t (buf_room W hq).1 h1 h2 h4 h3

theorem _root_.Lachesis.MegaMoeEightGpus.gtaps_ld {sm : Strength Rd} {sp : Win} {w : Nat} {ds : List Nat} {a : Src Nat} (h : globW sp = true) : gtaps (.ld sm sp w ds a) = [(a, w * ds.length)] := by
  rcases sp with _ | z | _ <;> [rfl; (cases z <;> first | rfl | cases h); cases h]
theorem _root_.Lachesis.MegaMoeEightGpus.gtaps_st {sm : Strength Wr} {sp : Win} {w : Nat} {xs : List (Src Nat)} {a : Src Nat} (h : globW sp = true) : gtaps (.st sm sp w a xs) = [(a, w * xs.length)] := by
  rcases sp with _ | z | _ <;> [rfl; (cases z <;> first | rfl | cases h); cases h]

/-- The global lines but for the waits. -/
def _root_.Lachesis.MegaMoeEightGpus.gK : Instr Nat → Bool
  | .ld _ w .. | .st _ w .. => globW w
  | .atom _ (.sp .global) .. | .red _ (.sp .global) .. => true
  | _ => false
theorem _root_.Lachesis.MegaMoeEightGpus.g_arity : ((List.range len).all fun p => match (line p).2 with | .atom _ _ _ o _ _ xs => Nat.beq xs.length o.arity | .red _ _ _ _ o _ xs => Nat.beq xs.length o.arity | _ => true) = true := by decide +kernel

theorem _root_.Lachesis.MegaMoeEightGpus.g_none : ((List.range len).all fun p => !gK (line p).2 || (line p).1.isNone) = true := by decide +kernel

theorem g_valid {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hk : gK (line (W.pc t i)).2 = true) (ha : ∀ x ∈ gtaps (line (W.pc t i)).2, ∃ v, (W.st t i).val (env k t) x.1 = some v ∧ InBuf k C v x.2) : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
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
  have ops : ∀ {xs : List (Src Nat)}, (∀ a ∈ xs, a ∈ i1.srcs) → ∃ vs, xs.mapM ((W.st t i).val (env k t)) = some vs ∧ vs.length = xs.length := fun {xs} hx => by
    obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.1 (Front.mapM_isSome (l := xs) (f := (W.st t i).val (env k t)) fun a ha => by obtain ⟨tm, -, hv⟩ := N.reads hl a (List.mem_append_right _ (hx a ha)); rw [hv]; rfl)
    exact ⟨vs, hvs, (Front.mapM_getElem? hvs).1⟩
  let told0 : Told := ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩
  suffices hs : ∃ told pick q, i1.step (env k t) (W.st t i) told pick = some q by
    obtain ⟨told, pick, q, hq⟩ := hs
    exact N.takes (N.valid_of hl hq)
  cases i1 with
  | ld sm sp w ds a =>
    have hk : globW sp = true := hk
    obtain ⟨v, h1, h2⟩ := ha (a, w * ds.length) (by rw [gtaps_ld hk]; exact List.mem_singleton_self _)
    obtain ⟨ls, h3⟩ := h2.elems W (t := t) hk
    exact ⟨told0, .all, _, bind_eq h1 (bind_eq h3 rfl)⟩
  | st sm sp w a xs =>
    have hk : globW sp = true := hk
    obtain ⟨v, h1, h2⟩ := ha (a, w * xs.length) (by rw [gtaps_st hk]; exact List.mem_singleton_self _)
    obtain ⟨ls, h3⟩ := h2.elems W (t := t) hk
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
      obtain ⟨ls, h3⟩ := h2.elems W (t := t) (sp := .sp .global) rfl
      obtain ⟨vs, h4, h5⟩ := ops (xs := xs) fun a ha => List.mem_cons_of_mem _ ha
      simp only [Nat.beq_eq] at hr
      exact ⟨told0, .all, _, bind_eq h1 (bind_eq h3 (bind_eq h4 (bind_eq (a := ()) (guard_iff.2 (by rw [h5, hr])) rfl)))⟩
  | _ => cases hk

end World
end Lachesis.MegaMoeEightGpus
