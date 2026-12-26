import Kernels.MegaMoe.MidE
import Kernels.MegaMoe.LackJ

/-! # The threads' own stores there: of scales and of results -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

/-- A thread's own plain store of a number, the one of its record that has byte `l`. -/
structure Puts1 (W : World k d C) (l : Loc) (e : W.E) (t : Thread k) (i : Nat) : Prop where
  ev : ∃ fp n, W.H.ev e = .own t (t, i) 0 (.acc ⟨fp, .write .weak n⟩)
  one : ∀ {e' : W.E} {j : Nat} {b : Access Loc Empty .thread}, W.H.ev e' = .own t (t, i) j (.acc b) → l ∈ b.fp → e' = e

namespace Puts1
variable {l : Loc} {e : W.E} {t : Thread k} {i : Nat}
theorem facts (h : Puts1 W l e t i) : W.H.Data e ∧ W.H.Writes e ∧ (∃ n, W.H.wv e = .num n) ∧ W.H.obj e = false ∧ W.H.proxy e = .generic ∧ W.H.tcgen05 e = false ∧ W.Of e t i ∧ ¬W.H.IsInit e := by
  obtain ⟨fp, n, h⟩ := h.ev
  refine ⟨by simp [Data, Exec.obj, Exec.strong, Exec.acc?, Exec.scope?, h, Op.mapR, Op.obj, Op.scope?, Op.defined], by simp [Exec.Writes, Exec.acc?, h, Op.mapR, Op.writes], ⟨n, by simp [Exec.wv, Exec.acc?, h, Op.mapR]⟩, by simp [Exec.obj, Exec.acc?, h, Op.mapR, Op.obj], by simp [Exec.proxy, h], by simp [Exec.tcgen05, h], ⟨e, _, _, h, .inl rfl⟩, ?_⟩
  rintro ⟨_, _, h'⟩; rw [h] at h'; cases h'
/-- Two of one thread are ordered. -/
theorem order {e' : W.E} {i' : Nat} (h : Puts1 W l e t i) (h' : Puts1 W l e' t i') (hl : W.H.In e l) (hne : e ≠ e') : W.H.Cause e e' ∨ W.H.Cause e' e := by
  obtain ⟨fp, n, h1⟩ := h.ev
  obtain ⟨fp', n', h1'⟩ := h'.ev
  obtain ⟨-, -, -, -, a1, a2, -⟩ := h.facts
  obtain ⟨-, -, -, -, a1', a2', -⟩ := h'.facts
  rcases Nat.lt_trichotomy i i' with g | rfl | g
  · exact .inl (W.ha.base_cause (path h1 h1' (.inl g) a2 a2') a1 a1')
  · exact absurd (h'.one h1 (by simpa [Exec.In, Exec.fp, h1, Ev.fp] using hl)) hne
  · exact .inr (W.ha.base_cause (path h1' h1 (.inl g) a2' a2) a1' a1)
end Puts1

theorem sca_role : ((List.range 32).all fun j => Epi.scaG.all fun x => !(roleAt x.1).testBit j || Nat.beq (j / 2) 9 || Nat.beq (j / 2) 13) = true := by decide +kernel
/-- The warp at a store of scales is its half's second. -/
theorem World.sca_warp {t : Thread k} {i p h v : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hx : (p, h, v) ∈ Epi.scaG) (hpc : W.pc t i = p) : wp t = 9 ∨ wp t = 13 := by
  have hr := role hi hp (by rw [hpc]; have : ∀ x ∈ Epi.scaG, 24 ≤ x.1 := by decide
                            exact this _ hx)
  have h1 := W.wp_lt t; have h2 := rk_lt t
  have := List.all_eq_true.1 (List.all_eq_true.1 sca_role (2 * wp t + rk t) (List.mem_range.2 (by omega))) _ hx
  rw [← hpc, hr] at this
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Nat.beq_eq] at this
  omega

theorem mid_forms : (midLs.all fun p => match line p with | (none, .st .weak (.sp .global) w _ _) => Nat.blt 0 w | _ => false) = true ∧ (∀ p ∈ midLs, (∃ h v, (p, h, v) ∈ Epi.scaG) ∨ ∃ br H v c, (p, br, H, v, c) ∈ Epi.outG) := by
  refine ⟨by decide +kernel, ?_⟩
  have h : (midLs.all fun p => (Epi.scaG.any fun x => Nat.beq x.1 p) || Epi.outG.any fun x => Nat.beq x.1 p) = true := by decide +kernel
  intro p hp
  have := List.all_eq_true.1 h p hp
  rw [Bool.or_eq_true] at this
  rcases this with h | h
  · obtain ⟨⟨p', h1, v⟩, h2, h3⟩ := List.any_eq_true.1 h
    rw [Nat.beq_eq] at h3; exact .inl ⟨h1, v, h3 ▸ h2⟩
  · obtain ⟨⟨p', br, H, v, c⟩, h2, h3⟩ := List.any_eq_true.1 h
    rw [Nat.beq_eq] at h3; exact .inr ⟨br, H, v, c, h3 ▸ h2⟩

namespace World
/-- What a plain store to the device's memory records. -/
theorem st_own {t : Thread k} {i j w : Nat} {a : Src Nat} {xs : List (Src Nat)} {rc : Rec} {e : W.E} {b : Access Loc Empty .thread} {l : Loc} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))) (hln : line (W.pc t i) = (none, .st .weak (.sp .global) w a xs)) (hev : W.H.ev e = .own t (t, i) j (.acc b)) (hl : l ∈ b.fp) : Puts1 W l e t i := by
  obtain ⟨told, pick, hst⟩ := (W.nx hr).step_of (show line (W.st t i).pc = _ from hln) hv
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
  obtain ⟨v, -, ls, e2, ys, -, e4, -⟩ := hst
  obtain ⟨name, n1, n2⟩ := W.named
  have own : ∀ {e : W.E} {j : Nat} {b : Access Loc Empty .thread}, W.H.ev e = .own t (t, i) j (.acc b) → l ∈ b.fp → j = 0 ∧ ∃ m, name e = .own t i 0 m ∧ (∃ n, b.op = .write .weak n) ∧ ∃ z < w, k.allocLoc 1 (v + w * m + z) = some l := fun {e j b} hev hl => by
    obtain ⟨i', m, p1, p2, p3⟩ := Prog.own_name n2 hev
    cases p1
    obtain rfl : j = 0 := by
      simp only [ownAt, hr, Option.bind_some, ← e4] at p3
      rcases j with _ | j
      · rfl
      · simp at p3
    refine ⟨rfl, m, p2, ?_⟩
    simp only [ownAt, hr, Option.bind_some, ← e4, List.getElem?_cons_zero, List.getElem?_map] at p3
    obtain ⟨⟨fp, z⟩, p4, p5⟩ := Option.map_eq_some_iff.1 p3
    injection p5 with p5; subst p5
    obtain ⟨-, z', h4, h5⟩ := Env.elems_get e2 (List.getElem?_zip_eq_some.1 p4).1 hl
    rw [W.set.global] at h5
    exact ⟨⟨_, rfl⟩, z', h4, by rw [Nat.mul_comm w m]; exact h5⟩
  obtain ⟨rfl, m, g1, ⟨n, g2⟩, z, g3, g4⟩ := own hev hl
  refine ⟨⟨b.fp, n, by rw [hev, ← g2]⟩, fun {e' j' b'} hev' hl' => ?_⟩
  obtain ⟨rfl, m', g1', -, z', g3', g4'⟩ := own hev' hl'
  have h1 := KLaunch.allocLoc_inj g4 g4'
  obtain rfl : m = m' := by
    rcases Nat.lt_trichotomy m m' with h | h | h
    · have := Nat.mul_le_mul_left w (show m + 1 ≤ m' from h); rw [Nat.mul_add] at this; omega
    · exact h
    · have := Nat.mul_le_mul_left w (show m' + 1 ≤ m from h); rw [Nat.mul_add] at this; omega
  exact n1 (g1'.trans g1.symm)

/-- **Who touches these bytes**: a lane at a store of scales or of results; or a copy. -/
theorem mid_use (TN : Totals W N) {e : W.E} {l : Loc} {o : Nat} (hi : ¬W.H.IsInit e) (hl : W.H.In e l) (ho : k.allocLoc 1 (bufA k + o) = some l) (hR : Midway o) :
    (∃ (t : Thread k) (i : Nat), i < (W.runs t).length ∧ W.Past t i ∧ W.pc t i ∈ midLs ∧ Puts1 W l e t i) ∨ ∃ (i0 : W.E) (b : Access Loc W.E .unit), W.H.ev e = .unit i0 b := by
  obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte ho
  rcases dev_use TN hl hi with ⟨t, i, j, b, rc, hev, hr, hv, hp, -, -, -, -, y, g1, v, j', g4, g5, -, g7⟩ | ⟨h, -⟩
  · left
    have hil := (List.getElem?_eq_some_iff.1 hr).1
    have hm := mid_who TN hil hp g1 g4 g5 (KLaunch.allocLoc_inj g7 ho) hR
    refine ⟨t, i, hil, hp, hm, ?_⟩
    have hf := List.all_eq_true.1 mid_forms.1 _ hm
    split at hf
    · rename_i heq
      exact st_own hr hv heq hev (by simpa [Exec.In, Exec.fp, hev, Ev.fp] using hl)
    · cases hf
  · exact .inr h
end World
end Lachesis.MegaMoe
