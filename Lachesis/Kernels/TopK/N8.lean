import Kernels.TopK.N7
import Kernels.TopK.S5

/-! # The pivot: how many scores are above it -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

/-- How many of a long row's scores `P` holds of, over the eight blocks. -/
noncomputable def Cn (k : KLaunch) (d : KDecoded) (ρ L : Nat) (P : Nat → Prop) [DecidablePred P] : Nat := sm8 fun r => num (ln L r) fun p => P (val k d ρ L (st L r + p))

section
variable {ρ L : Nat}
theorem Cn_congr {P P' : Nat → Prop} [DecidablePred P] [DecidablePred P'] (h : ∀ u < 65536, P u ↔ P' u) : Cn k d ρ L P = Cn k d ρ L P' :=
  congrArg sm8 (funext fun _ => num_congr fun _ _ => h _ val_lt)
theorem Cn_add {P P' P'' : Nat → Prop} [DecidablePred P] [DecidablePred P'] [DecidablePred P''] (h : ∀ u, P u ↔ P' u ∨ P'' u) (h' : ∀ u, ¬(P' u ∧ P'' u)) : Cn k d ρ L P = Cn k d ρ L P' + Cn k d ρ L P'' := by
  have e (r : Nat) := num_add (L := ln L r) (P := fun p => P (val k d ρ L (st L r + p))) (P' := fun p => P' (val k d ρ L (st L r + p))) (P'' := fun p => P'' (val k d ρ L (st L r + p))) (fun _ => h _) fun _ => h' _
  have := e 0; have := e 1; have := e 2; have := e 3; have := e 4; have := e 5; have := e 6; have := e 7
  simp only [Cn, sm8]; omega
theorem Cn_ex {P : Nat → Prop} [DecidablePred P] (h : 0 < Cn k d ρ L P) : ∃ u < 65536, P u := by
  by_contra hn
  have e (r : Nat) : (num (ln L r) fun p => P (val k d ρ L (st L r + p))) = 0 := by
    unfold num; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro p _ hp; exact hn ⟨_, val_lt, of_decide_eq_true hp⟩
  simp only [Cn, sm8, e] at h; omega
theorem Cn_le (hL : L ≤ 2 ^ 19) {P : Nat → Prop} [DecidablePred P] : Cn k d ρ L P ≤ 2 ^ 19 := by
  have e (r : Nat) : (num (ln L r) fun p => P (val k d ρ L (st L r + p))) ≤ 65536 := (num_le _ _).trans (ln_le hL)
  have := e 0; have := e 1; have := e 2; have := e 3; have := e 4; have := e 5; have := e 6; have := e 7
  simp only [Cn, sm8]; omega
omit [Behind] in
theorem pre_sm8 (f : Nat → Nat) : pre f 8 = sm8 f := by
  simp only [pre, sm8, range8, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega

/-- The scores of `S` are those among which the pivot is, those of `G` above them all; `rem` more than these are wanted, and `S` has them. -/
structure Among (k : KLaunch) (d : KDecoded) (ρ L : Nat) (S G : Nat → Prop) [DecidablePred S] [DecidablePred G] (rem : Nat) : Prop where
  sum : Cn k d ρ L G + rem = 2048
  pos : 0 < rem
  le : rem ≤ Cn k d ρ L S
  ord : ∀ u < 65536, ∀ v < 65536, S u → (G v ↔ ¬S v ∧ ek u < ek v)

theorem cuH_cn {S : Nat → Prop} [DecidablePred S] {f : Nat → Nat} {H : Nat → Nat} (hH : ∀ t < 2048, H t = Cn k d ρ L fun u => S u ∧ f u = t) : ∀ {n : Nat}, n ≤ 2048 → cuH H n = Cn k d ρ L fun u => S u ∧ f u < n
  | 0, _ => by
    rw [cuH_zero]; by_contra hn
    obtain ⟨u, _, _, h⟩ := Cn_ex (k := k) (d := d) (ρ := ρ) (L := L) (Nat.pos_of_ne_zero fun e => hn e.symm); omega
  | n + 1, hn => by
    rw [cuH_succ, cuH_cn hH (by omega), hH n (by omega)]
    exact (Cn_add (fun u => ⟨fun ⟨h, h'⟩ => (Nat.lt_succ_iff_lt_or_eq.1 h').imp (⟨h, ·⟩) (⟨h, ·⟩), fun h => h.elim (fun h => ⟨h.1, by omega⟩) fun h => ⟨h.1, by omega⟩⟩) fun u h => by omega).symm

/-- **A round**: the digit `f` counted over `S`, the bin `x` where the wanted run out. -/
theorem Among.round {S G : Nat → Prop} [DecidablePred S] [DecidablePred G] {rem : Nat} (hA : Among k d ρ L S G rem) (hL : L ≤ 2 ^ 19) {f H : Nat → Nat} (hf : ∀ u < 65536, S u → f u < 2048) (hm : ∀ u < 65536, ∀ v < 65536, S u → S v → ek u ≤ ek v → f u ≤ f v) (hH : ∀ t < 2048, H t = Cn k d ρ L fun u => S u ∧ f u = t) :
    cuH H 2048 ≤ 2 ^ 20 ∧ rem ≤ 2048 ∧ (∃ x < 2048, IsBin (cuH H) rem x) ∧ ∀ x < 2048, IsBin (cuH H) rem x → Among k d ρ L (fun u => S u ∧ f u = x) (fun u => G u ∨ S u ∧ x < f u) (rem - (cuH H 2048 - cuH H (x + 1))) := by
  have hall : cuH H 2048 = Cn k d ρ L S := (cuH_cn hH (Nat.le_refl _)).trans (Cn_congr fun u hu => ⟨fun h => h.1, fun h => ⟨h, hf u hu h⟩⟩)
  have h1 := hA.sum; have h2 := hA.pos; have h3 := hA.le
  refine ⟨by rw [hall]; have := Cn_le (k := k) (d := d) (ρ := ρ) (P := S) hL; omega, by omega, bin_exists (cuH_zero H) h2 (by rw [hall]; exact h3), fun x hx hb => ?_⟩
  have e1 := cuH_cn hH (n := x + 1) (by omega)
  have e2 : Cn k d ρ L S = (Cn k d ρ L fun u => S u ∧ f u < x + 1) + Cn k d ρ L fun u => S u ∧ x < f u := Cn_add (fun u => ⟨fun h => (Nat.lt_or_ge (f u) (x + 1)).imp (⟨h, ·⟩) (⟨h, ·⟩), fun h => h.elim (·.1) (·.1)⟩) fun u h => by omega
  have e3 : (Cn k d ρ L fun u => G u ∨ S u ∧ x < f u) = Cn k d ρ L G + Cn k d ρ L fun u => S u ∧ x < f u := by
    have e : (Cn k d ρ L fun u => G u ∨ S u ∧ x < f u) = Cn k d ρ L fun u => (G u ∧ ¬S u) ∨ S u ∧ x < f u := Cn_congr fun u hu => ⟨fun h => h.elim (fun g => .inl ⟨g, fun s => ((hA.ord u hu u hu s).1 g).1 s⟩) .inr, fun h => h.imp (·.1) id⟩
    rw [e, Cn_add (P' := fun u => G u ∧ ¬S u) (P'' := fun u => S u ∧ x < f u) (fun u => Iff.rfl) (fun u h => h.1.2 h.2.1)]
    exact congrArg (· + _) (Cn_congr fun u hu => ⟨(·.1), fun g => ⟨g, fun s => ((hA.ord u hu u hu s).1 g).1 s⟩⟩)
  have hx1 := cuH_succ H x; have hx2 := hH x hx
  have hb1 := hb.1; have hb2 := hb.2
  refine ⟨by omega, by omega, by omega, fun u hu v hv ⟨hs, hfu⟩ => ?_⟩
  have ho := hA.ord u hu v hv hs
  constructor
  · rintro (g | ⟨s, hxv⟩)
    · exact ⟨fun h => (ho.1 g).1 h.1, (ho.1 g).2⟩
    · refine ⟨fun h => by omega, ?_⟩
      by_contra hn; have := hm v hv u hu s hs (by omega); omega
  · rintro ⟨h4, h5⟩
    by_cases s : S v
    · have := hm u hu v hv hs s (by omega)
      exact .inr ⟨s, by have : f v ≠ x := fun e => h4 ⟨s, e⟩; omega⟩
    · exact .inl (ho.2 ⟨s, h5⟩)

/-- As many at the pivot go round as are wanted, if there are so many. -/
theorem tE_ge {pv rm : Nat} (h : rm ≤ Cn k d ρ L fun u => ek u = pv) : rm ≤ pre (tE k d ρ L pv rm) 8 := by
  rw [pre_sm8]; unfold Cn at h; simp only [sm8, tE] at h ⊢; omega
theorem Cn_mono {P P' : Nat → Prop} [DecidablePred P] [DecidablePred P'] (h : ∀ r < 8, ∀ p < ln L r, P (val k d ρ L (st L r + p)) → P' (val k d ρ L (st L r + p))) : Cn k d ρ L P ≤ Cn k d ρ L P' := by
  have e (r : Nat) (hr : r < 8) : (num (ln L r) fun p => P (val k d ρ L (st L r + p))) ≤ num (ln L r) fun p => P' (val k d ρ L (st L r + p)) :=
    (num_congr (P' := fun p => P (val k d ρ L (st L r + p)) ∧ P' (val k d ρ L (st L r + p))) fun p hp => ⟨fun h' => ⟨h', h r hr p hp h'⟩, (·.1)⟩).trans_le (num_mono fun _ => (·.2))
  have := e 0 (by omega); have := e 1 (by omega); have := e 2 (by omega); have := e 3 (by omega); have := e 4 (by omega); have := e 5 (by omega); have := e 6 (by omega); have := e 7 (by omega)
  simp only [Cn, sm8]; omega

/-- **The pivot**: where all of `S` have one key. -/
theorem Among.pivot {S G : Nat → Prop} [DecidablePred S] [DecidablePred G] {rem pv : Nat} (hA : Among k d ρ L S G rem) (h1 : ∀ u < 65536, S u → ek u = pv) : pre (nA k d ρ L pv) 8 ≤ 2047 ∧ rem ≤ 2048 ∧ pre (nA k d ρ L pv) 8 + rem = 2048 ∧ pv < 2 ^ 32 ∧ rem ≤ pre (tE k d ρ L pv rem) 8 := by
  have h2 := hA.sum; have h3 := hA.pos; have h4 := hA.le
  obtain ⟨u, hu, s⟩ := Cn_ex (k := k) (d := d) (ρ := ρ) (L := L) (P := S) (by omega)
  have e : pre (nA k d ρ L pv) 8 = Cn k d ρ L G := (pre_sm8 (nA k d ρ L pv)).trans (Cn_congr (P := fun v => pv < ek v) fun v hv => by
    rw [hA.ord u hu v hv s, h1 u hu s]
    exact ⟨fun h => ⟨fun s' => by have := h1 v hv s'; omega, h⟩, (·.2)⟩)
  have h5 : pv < 2 ^ 32 := by rw [← h1 u hu s]; exact ek_lt hu
  have h6 := tE_ge (k := k) (d := d) (ρ := ρ) (h4.trans (Cn_mono fun _ _ _ _ => h1 _ val_lt))
  rw [e]; generalize Cn k d ρ L G = N at *; clear e hA
  exact ⟨by omega, by omega, h2, h5, h6⟩
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.Among.round
#print axioms Lachesis.TopK.Among.pivot
