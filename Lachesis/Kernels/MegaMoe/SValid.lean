import Kernels.MegaMoe.STab1
import Kernels.MegaMoe.STab2
import Kernels.MegaMoe.STab3
import Kernels.MegaMoe.SArg

/-! # The lines on shared memory have their step -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem s_ok : ∀ p < len, sOk p = true := by
  intro p hp
  unfold len at hp
  rcases Nat.lt_or_ge p 2300 with h | h
  · exact List.all_eq_true.1 s_ok1 p (List.mem_range'_1.2 ⟨Nat.zero_le _, h⟩)
  rcases Nat.lt_or_ge p 4200 with h' | h'
  · exact List.all_eq_true.1 s_ok2 p (List.mem_range'_1.2 ⟨h, h'⟩)
  · exact List.all_eq_true.1 s_ok3 p (List.mem_range'_1.2 ⟨h', by omega⟩)
variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- `n` bytes of shared memory at `v`, of the thread's block or of its pair. -/
def InSm (t : Thread k) (pair : Bool) (n v : Nat) : Prop := ∃ c o, (pair = false → c = t.1.val) ∧ ld c = ld t.1 ∧ v = adr c o ∧ o + n ≤ smBytes ∧ o % n = 0 ∧ 1024 % n = 0 ∧ 0 < n

theorem inSm_ok {t : Thread k} {pair : Bool} {n v : Nat} (h : inSm n pair (rk t) v = true) : InSm t pair n v := by
  unfold inSm at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_dec, blt_dec, ble_dec, decide_eq_true_eq, List.any_cons, List.any_nil, Bool.or_false] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have h6 : 1024 % n = 0 ∧ 0 < n ∧ 2 ^ 24 % n = 0 := by rcases h4 with h | h | h | h | h <;> rw [h] <;> decide
  have h7 : (v % 2 ^ 24 - 1024) % n = 0 := by
    refine Nat.mod_eq_zero_of_dvd (Nat.dvd_sub ((Nat.dvd_mod_iff (Nat.dvd_of_mod_eq_zero h6.2.2)).2 (Nat.dvd_of_mod_eq_zero h3)) (Nat.dvd_of_mod_eq_zero h6.1))
  have hrk : rk t = t.1.val % 2 := rfl
  by_cases h8 : v / 2 ^ 24 = rk t
  · exact ⟨t.1.val, v % 2 ^ 24 - 1024, fun _ => rfl, rfl, by rw [adr_def]; omega, by omega, h7, h6.1, h6.2.1⟩
  · obtain ⟨rfl, h9⟩ := h1.resolve_left h8
    exact ⟨ld t.1.val + v / 2 ^ 24, v % 2 ^ 24 - 1024, by simp, by unfold ld; omega, by rw [adr_def]; unfold ld; omega, by omega, h7, h6.1, h6.2.1⟩

namespace World
theorem saddr {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hb : sByHand.any (Nat.beq (W.pc t i)) = false) {x : Tp} (hx : x ∈ taps (line (W.pc t i)).2) : ∃ v, (W.st t i).val (env k d t) x.src = some v ∧ InSm t x.pair x.n v := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have h := s_ok _ N.lt
  change sOk (W.pc t i) = true at h
  unfold sOk at h
  rw [hb, Bool.false_or] at h
  have h := List.all_eq_true.1 h x hx
  rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h
  obtain ⟨h24, h⟩ := h
  obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 h
  obtain ⟨σ, h3, -⟩ := tried hi hp h24 h2
  exact ⟨_, rd_ok N.win N.lt32 N.on.2 h1, inSm_ok h3⟩

theorem saddr_range {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hg : Owed W t i) (hb : W.pc t i ∈ sRange) {x : Tp} (hx : x ∈ taps (line (W.pc t i)).2) : ∃ v, (W.st t i).val (env k d t) x.src = some v ∧ InSm t x.pair x.n v := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have h118 : 118 ≤ W.pc t i := by revert hb; generalize W.pc t i = p; revert p; decide
  obtain ⟨h1, h2⟩ := wide facts_ok ranges_ok owed_ok hi.le hp hg
  have hs := starts_ok W t
  have hK : Known (starts k t) (allAt facts (ranges ++ owed) (W.pc t i)) (W.pc t i) (W.ρ t i) :=
    known hi hp h118 (fun _ _ => rfl) (fit hi.le hp (le_trans (by decide) h118)).1.small fun x hx => (List.mem_append.1 hx).elim (h2 N.lt x) (h1 x)
  have h := List.all_eq_true.1 (List.all_eq_true.1 sRange_ok _ hb) x hx
  rw [Bool.and_eq_true, beq_dec, decide_eq_true_eq] at h
  obtain ⟨h8, h⟩ := h
  obtain ⟨tm, h4, h5⟩ := (Option.any_eq_true _ _).1 h
  obtain ⟨r, h6, h7⟩ := (Option.any_eq_true _ _).1 h5
  obtain ⟨y, e1, e2, e3, e4⟩ := le_ok (hK.at_ hs (by simp) h6) h7
  rw [starts_two] at e1
  have e2 : 1024 ≤ y := e2
  have e3 : y ≤ 1024 + smBytes - 8 := e3
  have e4 : y % 8 = 0 % 8 := e4
  have hsm : smBytes = 205940 := rfl
  exact ⟨_, rd_ok N.win N.lt32 N.on.2 h4, t.1.val, y - 1024, fun _ => rfl, rfl, by rw [e1, adr_def]; omega, by omega, by rw [h8]; omega, by rw [h8], by omega⟩

theorem saddr_held {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hb : W.pc t i ∈ sHeld) {x : Tp} (hx : x ∈ taps (line (W.pc t i)).2) : ∃ v, (W.st t i).val (env k d t) x.src = some v ∧ InSm t x.pair x.n v := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have h := List.all_eq_true.1 sHeld_ok _ hb
  unfold sHeldOk at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hd, h⟩ := h
  have h := List.all_eq_true.1 h x hx
  obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 h
  rw [Bool.and_eq_true] at h2
  have h3 := held held2835 hi hp hd
  have hw : 8 ≤ wp t ∧ wp t < 16 := by
    refine ⟨?_, W.wp_lt t⟩
    have hd : 2836 ≤ W.pc t i ∧ W.pc t i < 5396 := by
      simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at hd; omega
    have h5 := role hi hp (by omega)
    have h6 := List.all_eq_true.1 late_role _ (List.mem_range'_1.2 ⟨hd.1, by omega⟩)
    rw [Nat.beq_eq] at h6
    by_contra h7
    have h8 : (roleAt (W.pc t i) % 2 ^ 16).testBit (2 * wp t + rk t) = true := by rw [Nat.testBit_mod_two_pow, h5]; have := rk_lt t; simp; omega
    rw [h6, Nat.zero_testBit] at h8; cases h8
  have h4 := List.all_eq_true.1 h2.2 (wp t) (by obtain ⟨a, b⟩ := hw; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  have h5 := List.all_eq_true.1 (List.all_eq_true.1 h4 (rk t) (List.mem_range.2 (rk_lt t))) (ln t) (List.mem_range.2 (ln_lt t))
  refine ⟨_, rd_ok N.win N.lt32 N.on.2 h1, inSm_ok ?_⟩
  rw [only_eval h2.1, h3]; exact h5

theorem _root_.Lachesis.MegaMoe.InSm.bytes (W : World k d C) {t : Thread k} {pair : Bool} {n v : Nat} (h : InSm t pair n v) : ((env k d t).bytes (if pair then .cluster else .sp .shared) n n v).isSome := by
  obtain ⟨c, o, h1, h2, rfl, h3, h4, h5, h6⟩ := h
  cases pair with
  | true => rw [ite_eq_left rfl, W.set.bytesBoth t h2 h3 h6 h4 h5]; rfl
  | false => obtain rfl := h1 rfl; rw [ite_eq_right (by decide), W.set.bytesOwn t h3 h6 h4 h5]; rfl
theorem _root_.Lachesis.MegaMoe.InSm.elems (W : World k d C) {t : Thread k} {pair : Bool} {w m v : Nat} (h : InSm t pair (w * m) v) : ((env k d t).elems (if pair then .cluster else .sp .shared) w m v).isSome := by
  obtain ⟨c, o, h1, h2, rfl, h3, h4, h5, h6⟩ := h
  have loc : ∀ {al o' : Nat}, o' < smBytes → o' % al = 0 → 1024 % al = 0 → ((env k d t).locate (if pair then .cluster else .sp .shared) al (adr c o')).isSome := fun ho ha hal => by
    cases pair with
    | true => rw [ite_eq_left rfl, W.set.both t h2 ho ha hal]; rfl
    | false => obtain rfl := h1 rfl; rw [ite_eq_right (by decide), W.set.own t ho ha hal]; rfl
  simp only [Env.elems, loc (show o < smBytes by omega) h4 h5, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine Front.mapM_isSome fun a ha => Front.mapM_isSome fun b hb => ?_
  rw [List.mem_range] at ha hb
  have : a * w + b < w * m := by
    calc a * w + b < a * w + w := by omega
      _ = w * (a + 1) := by ring
      _ ≤ w * m := Nat.mul_le_mul_left _ ha
  rw [Nat.add_assoc, adr_add]
  exact loc (by omega) (Nat.mod_one _) (Nat.mod_one _)

theorem _root_.Lachesis.MegaMoe.red_global : ((List.range len).all fun p => match (line p).2 with | .red _ sp .. => decide (sp = .sp .global) | _ => true) = true := by decide +kernel
theorem every_cta (W : World k d C) (t : Thread k) : 1 < (env k d t).everyCta := by
  have h0 := W.set.hmap t ((env k d t).window)
  have hw : (env k d t).window < 2 ^ 25 := by rw [W.set.window]; omega
  have e1 : ∀ r < 32, ((env k d t).mapa (env k d t).window r).isSome = decide (r < 2) := fun r hr => by
    by_cases h : r < 2
    · rw [h0 r hw h]; simp [h]
    · rw [W.set.mapa_none t (by omega)]; simp [h]
  unfold Env.everyCta
  rw [List.filter_congr (q := fun r => decide (r < 2)) fun r hr => e1 r (List.mem_range.1 hr)]
  decide

theorem s_valid {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hk : (taps (line (W.pc t i)).2).isEmpty = false) (ha : ∀ x ∈ taps (line (W.pc t i)).2, ∃ v, (W.st t i).val (env k d t) x.src = some v ∧ InSm t x.pair x.n v) : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hr := List.all_eq_true.1 g_arity _ (List.mem_range.2 N.lt)
  have hf := List.all_eq_true.1 sArgs_ok _ (List.mem_range.2 N.lt)
  unfold sArgOk at hf
  obtain ⟨g, i1, hl⟩ : ∃ g i1, line (W.st t i).pc = (g, i1) := ⟨_, _, rfl⟩
  rw [show line (W.pc t i) = (g, i1) from hl] at hk ha
  rw [hl] at hf hr
  have hg : g = none := by
    cases i1 <;> simp only [hk, Bool.false_or, Bool.and_eq_true] at hf <;> first | exact Option.isNone_iff_eq_none.1 hf | exact Option.isNone_iff_eq_none.1 hf.1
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
    obtain ⟨pair, rfl⟩ : ∃ pair : Bool, sp = if pair then .cluster else .sp .shared := by
      cases sp with
      | cluster => exact ⟨true, rfl⟩
      | sp z => cases z <;> first | exact ⟨false, rfl⟩ | cases hk
      | generic => cases hk
    obtain ⟨v, h1, h2⟩ := ha ⟨a, w * ds.length, pair, false⟩ (by cases pair <;> exact List.mem_singleton_self _)
    obtain ⟨ls, h3⟩ := Option.isSome_iff_exists.1 (h2.elems W)
    exact ⟨told0, .all, _, bind_eq h1 (bind_eq h3 rfl)⟩
  | st sm sp w a xs =>
    obtain ⟨pair, rfl⟩ : ∃ pair : Bool, sp = if pair then .cluster else .sp .shared := by
      cases sp with
      | cluster => exact ⟨true, rfl⟩
      | sp z => cases z <;> first | exact ⟨false, rfl⟩ | cases hk
      | generic => cases hk
    obtain ⟨v, h1, h2⟩ := ha ⟨a, w * xs.length, pair, true⟩ (by cases pair <;> exact List.mem_singleton_self _)
    obtain ⟨ls, h3⟩ := Option.isSome_iff_exists.1 (h2.elems W)
    obtain ⟨vs, h4, -⟩ := ops (xs := xs) fun a ha => List.mem_cons_of_mem _ ha
    exact ⟨told0, .all, _, bind_eq h1 (bind_eq h3 (bind_eq h4 rfl))⟩
  | atom sm sp w o x a xs =>
    obtain ⟨pair, rfl⟩ : ∃ pair : Bool, sp = if pair then .cluster else .sp .shared := by
      cases sp with
      | cluster => exact ⟨true, rfl⟩
      | sp z => cases z <;> first | exact ⟨false, rfl⟩ | cases hk
      | generic => cases hk
    obtain ⟨v, h1, h2⟩ := ha ⟨a, w, pair, true⟩ (by cases pair <;> exact List.mem_singleton_self _)
    obtain ⟨ls, h3⟩ := Option.isSome_iff_exists.1 (h2.bytes W)
    obtain ⟨vs, h4, h5⟩ := ops (xs := xs) fun a ha => List.mem_cons_of_mem _ ha
    simp only [Nat.beq_eq] at hr
    exact ⟨told0, .all, _, bind_eq h1 (bind_eq h3 (bind_eq h4 (bind_eq (a := ()) (guard_iff.2 (by rw [List.length_map, h5, hr])) rfl)))⟩
  | arrive sm sp x a n tx =>
    obtain ⟨pair, rfl⟩ : ∃ pair : Bool, sp = if pair then .cluster else .sp .shared := by
      cases sp with
      | cluster => exact ⟨true, rfl⟩
      | sp z => cases z <;> first | exact ⟨false, rfl⟩ | cases hk
      | generic => cases hk
    obtain ⟨v, h1, h2⟩ := ha ⟨a, 8, pair, true⟩ (by cases pair <;> exact List.mem_singleton_self _)
    obtain ⟨ls, h3⟩ := Option.isSome_iff_exists.1 (h2.bytes W)
    rw [Bool.and_eq_true] at hf
    obtain ⟨tm, h4, h5⟩ := (Option.any_eq_true _ _).1 hf.2
    rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h5
    obtain ⟨σ, h6, -⟩ := tried hi hp h5.1 h5.2
    obtain ⟨c, h7⟩ := Option.isSome_iff_exists.1 h6
    obtain ⟨tx', -, h8⟩ := N.reads hl tx (by simp [Instr.srcs])
    exact ⟨told0, .all, _, bind_eq h1 (bind_eq h3 (bind_eq (rd_ok N.win N.lt32 N.on.2 h4) (bind_eq h7 (bind_eq h8 rfl))))⟩
  | mbInit a n =>
    obtain ⟨v, h1, h2⟩ := ha _ (List.mem_singleton_self _)
    obtain ⟨ls, h3⟩ := Option.isSome_iff_exists.1 (h2.bytes W)
    rw [Bool.and_eq_true] at hf
    obtain ⟨tm, h4, h5⟩ := (Option.any_eq_true _ _).1 hf.2
    rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h5
    obtain ⟨σ, h6, -⟩ := tried hi hp h5.1 h5.2
    obtain ⟨c, h7⟩ := Option.isSome_iff_exists.1 h6
    exact ⟨told0, .all, _, bind_eq h1 (bind_eq h3 (bind_eq (rd_ok N.win N.lt32 N.on.2 h4) (bind_eq h7 rfl)))⟩
  | waitLoop o sc x a ph q body x' pos hint =>
    obtain ⟨v, h1, h2⟩ := ha _ (List.mem_singleton_self _)
    obtain ⟨ls, h3⟩ := Option.isSome_iff_exists.1 (h2.bytes W)
    obtain ⟨vq, -, h4⟩ := N.reads hl q (by simp [Instr.srcs])
    have hw := List.all_eq_true.1 wait_form _ (List.mem_range.2 N.lt)
    rw [hl] at hw
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_dec, decide_eq_true_eq, List.isEmpty_iff] at hw
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hw
    exact ⟨_, _, _, (N.step_of hl (N.wait_valid hl h1 h3 h4)).choose_spec.choose_spec⟩
  | stAsync w a xs mb =>
    obtain ⟨v, h1, h2⟩ := ha ⟨a, w * xs.length, true, true⟩ (List.mem_cons_self ..)
    obtain ⟨v', h1', h2'⟩ := ha ⟨mb, 8, true, true⟩ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    obtain ⟨ls, h3⟩ := Option.isSome_iff_exists.1 (h2.elems W)
    obtain ⟨ls', h3'⟩ := Option.isSome_iff_exists.1 (h2'.bytes W)
    obtain ⟨vs, h4, h5⟩ := ops (xs := xs) fun a ha => by simp only [Instr.srcs, List.mem_cons, List.mem_append]; tauto
    rw [Bool.and_eq_true] at hf
    have hf := hf.2
    split at hf
    swap
    · cases hf
    rename_i ta tb hta htb
    rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at hf
    obtain ⟨σ, h6, -⟩ := tried hi hp hf.1 hf.2
    rw [Nat.beq_eq] at h6
    have e1 := rd_ok N.win N.lt32 N.on.2 hta
    have e2 := rd_ok N.win N.lt32 N.on.2 htb
    have e1 := Option.some.inj (h1.symm.trans e1)
    have e2 := Option.some.inj (h1'.symm.trans e2)
    simp only [Term.eval, op_xor, op_shr _ _ _ (show 24 ≤ 32 by decide) (show 24 < 2 ^ 32 by decide), ← e1, ← e2] at h6
    obtain ⟨c, o, -, -, rfl, g3, -, -, g0⟩ := h2
    obtain ⟨c', o', -, -, rfl, g3', -, -, g0'⟩ := h2'
    simp only at g0 g0' g3 g3'
    have hsm : smBytes = 205940 := rfl
    have hrk : (env k d t).rank (adr c o) = (env k d t).rank (adr c' o') := by
      rw [W.set.rankOf t (by omega), W.set.rankOf t (by omega)]
      rw [adr_def, adr_def, show (c % 2 * 2 ^ 24 + 1024 + o) % 2 ^ 32 / 2 ^ 24 = c % 2 by omega, show (c' % 2 * 2 ^ 24 + 1024 + o') % 2 ^ 32 / 2 ^ 24 = c' % 2 by omega] at h6
      have hc := Nat.mod_two_eq_zero_or_one c
      have hc' := Nat.mod_two_eq_zero_or_one c'
      rcases hc with hc | hc <;> rcases hc' with hc' | hc' <;> rw [hc, hc'] at h6 ⊢ <;> simp at h6
    have hev : 1 < (env k d t).everyCta := every_cta W t
    exact ⟨told0, .all, _, bind_eq h1 (bind_eq h1' (bind_eq (a := ()) (guard_iff.2 ⟨hrk, hev⟩) (bind_eq h3 (bind_eq h4 (bind_eq h3' rfl)))))⟩
  | red sm sp w m o a xs =>
    have h := List.all_eq_true.1 red_global _ (List.mem_range.2 N.lt)
    rw [hl] at h; rw [of_decide_eq_true h] at hk; cases hk
  | spin sm sp w u a body x pos =>
    have h := List.all_eq_true.1 spins_global _ (List.mem_range.2 N.lt)
    rw [hl] at h; rw [of_decide_eq_true h] at hk; cases hk
  | _ => cases hk
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.s_valid
