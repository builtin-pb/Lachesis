import Kernels.MegaMoeEightGpus.HaltL
import Kernels.MegaMoeEightGpus.BarX
import Kernels.MegaMoeEightGpus.Ring.Last

/-! # What a halting thread lacks -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i j : Nat} {a : Access Loc Empty .thread}

namespace World
/-- **Whole warps have passed a line** that all their lanes come to, if whoever has left has, and whoever halts elsewhere than at its warp's meeting. -/
theorem all_passed (S : W.Stopped) {P : Thread k → Prop} (hP : ∀ {t u}, Mate t u → P t → P u) {K n : Nat} (hK : together K = true)
    (left : ∀ t, P t → W.Left t → n ≤ cnt (W.st t) K (W.runs t).length)
    (real : ∀ {t i j a}, P t → W.Halts t i j a → ¬W.AtMeet t i a → n ≤ cnt (W.st t) K i) (t : Thread k) (ht : P t) : ∃ F ≤ (W.runs t).length, W.Past t F ∧ n ≤ cnt (W.st t) K F := by
  rcases S.stands t with h1 | ⟨i, j, a, h⟩
  · exact ⟨_, le_rfl, h1.1, left t ht h1⟩
  · refine ⟨i, h.lt.le, h.past, ?_⟩
    by_cases hat : W.AtMeet t i a
    · obtain ⟨u, iu, ju, au, g1, g2, g3, g4⟩ := mate_halts S _ h hat rfl
      exact (real (hP g1 ht) g2 g3).trans (g4 K hK)
    · exact real ht h hat

variable {I : Type} {T : Plan I W.E} {w : I} {z : W.E} {m : Nat}

theorem last_of {s : W.E} {S : Finset Nat} (hw : T.Word W.H w z) (hl : T.Last W.H w z s m S) {w' : W.E} {l : Loc} (hz : W.H.In z l) (h : W.LastW w' l) : w' = s := by
  rcases hl.maximal w' h.1 ⟨l, h.2.1, hz⟩ with h1 | h1
  · exact h1
  · exact absurd h1 (h.2.2 s hl.writes ((hl.same l).2 hz))

/-- **Who halts at a ring's word** lacks an arrival of the lap before the one that it would not wait for, or that lap too is full. -/
theorem Halts.parity (S : W.Stopped) (H : T.Rules W.H) (hw : T.Word W.H w z) (hn : (T.mode w).named = false) {fp : List Loc} {sm : Strength Rd} {v : Val} (h : W.Halts t i j ⟨fp, .read sm (.wait (.parity (m % 2 == 0))) v⟩) (hf : ∀ l, l ∈ fp.map k.byte ↔ W.H.In z l) :
    (∃ m', m = m' + 1 ∧ ¬T.Filled w m') ∨ T.Filled w m := by
  by_contra hcon
  push Not at hcon
  obtain ⟨done, missing⟩ := hcon
  obtain ⟨s, n, S', hl⟩ := hw.last H W.ha
  obtain ⟨l, hz⟩ := hw.byte
  have hle := Nat.le_of_not_lt (mt (hl.complete_iff H hw m).mpr missing)
  have hge : m ≤ n := by
    cases m with
    | zero => omega
    | succ j => exact (hl.complete_iff H hw j).mp (done j rfl)
  have he : n = m := by omega
  have h1 := h.obj S (v0 := (T.mode w).state n S') (Mode.state_obj _ _ _) ((hf l).2 hz) fun w' l' h2 h3 => by
    rw [last_of hw hl ((hf l').1 h2) h3]; exact hl.value
  subst he
  cases hm : T.mode w <;> simp only [hm, Mode.named, Bool.false_eq_true, Bool.true_eq_false, reduceCtorEq] at hn
  rw [hm] at h1
  simp only [Op.withVal, Op.answers, Mode.state, Cond.eval] at h1
  rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [h2] at h1 <;> omega
/-- **Who halts at a named barrier** lacks an arrival of its phase. -/
theorem Halts.phase (S : W.Stopped) (H : T.Rules W.H) (hw : T.Word W.H w z) (hn : (T.mode w).named = true) {fp : List Loc} {sm : Strength Rd} {v : Val} {p : Nat} {x : W.E} (ha : T.arr w m p x) (h : W.Halts t i j ⟨fp, .read sm (.wait (.past (W.H.rv x).phase)) v⟩) (hf : ∀ l, l ∈ fp.map k.byte ↔ W.H.In z l) : ¬T.Filled w m := by
  intro done
  obtain ⟨s, n, S', hl⟩ := hw.last H W.ha
  obtain ⟨l, hz⟩ := hw.byte
  have hlt := (hl.complete_iff H hw m).mp done
  have hp := ((H.good W.ha x).arr ha).phase
  have h1 := h.obj S (v0 := (T.mode w).state n S') (Mode.state_obj _ _ _) ((hf l).2 hz) fun w' l' h2 h3 => by
    rw [last_of hw hl ((hf l').1 h2) h3]; exact hl.value
  cases hm : T.mode w <;> simp only [hm, Mode.named, Bool.false_eq_true, Bool.true_eq_false, reduceCtorEq] at hn
  rw [hm] at h1
  simp [Op.withVal, Op.answers, Mode.state, Cond.eval, hp, hlt] at h1

/-- **Who halts at a word of numbers** is not answered by the word's last write, if one write is the last of all its bytes. -/
theorem Halts.number (S : W.Stopped) {fp' fp : List Loc} {sm : Strength Rd} {c : Cond} {v : Val} (h : W.Halts t i j ⟨fp', .read sm (.wait c) v⟩) (hfp : fp'.map k.byte = fp) (h8 : ∀ l ∈ fp, (W.H.space l).bits = 8) (h0 : fp ≠ []) {w0 : W.E} {n : Nat} (hf : W.H.fp w0 = fp) (hv : W.H.wv w0 = .num n) (hn : n < 256 ^ fp.length)
    (hl : ∀ w l, l ∈ fp → W.LastW w l → w = w0) : c.eval (.num n) ≠ some true := by
  obtain ⟨v', h1, h2⟩ := h.fails
  rw [show (fp'.map k.byte : List Loc) = fp from hfp] at h1
  have last : ∀ l ∈ fp, W.LastW w0 l := fun l hm => by
    obtain ⟨w, hw⟩ := S.last_ l
    rw [← hl w l hm hw]; exact hw
  obtain ⟨l0, hl0⟩ := List.exists_mem_of_ne_nil _ h0
  have hsum : ∀ fp : List Loc, (∀ l ∈ fp, (W.H.space l).bits = 8) → (fp.map fun l => (W.H.space l).bits).sum = 8 * fp.length := fun fp => by
    induction fp with
    | nil => intro _; rfl
    | cons x xs ih => intro hx; rw [List.map_cons, List.sum_cons, hx x (List.mem_cons_self ..), ih fun l hl => hx l (List.mem_cons_of_mem _ hl), List.length_cons]; ring
  rcases h1 with ⟨ho, w, l, ⟨h3, h4⟩, rfl⟩ | ⟨⟨n', rfl, h3⟩, h4⟩
  · rw [hl w l h3 h4, hv] at ho; cases ho
  · rw [hsum fp h8, pow_mul] at h3
    have key : ∀ i < fp.length, n' / 256 ^ i % 256 = n / 256 ^ i % 256 := fun i hi => by
      have hm : fp[i]? = some fp[i] := List.getElem?_eq_getElem hi
      have := (h4 w0 fp[i] ⟨List.getElem_mem hi, last _ (List.getElem_mem hi)⟩).2 i i _ hm (by rw [hf]; exact hm) (by rw [hv, h8 _ (List.getElem_mem hi)]; rfl)
      rw [h8 _ (List.getElem_mem hi)] at this
      have := Option.some.inj this
      rwa [bits8, bits8] at this
    have e : n' = n := le_antisymm (byte_le h3 fun i hi => .inr (key i hi)) (byte_le hn fun i hi => .inr (key i hi).symm)
    rw [e] at h2
    intro hc
    simp only [Op.withVal, Op.answers, hc] at h2
    revert h2; decide
end World
end Lachesis.MegaMoeEightGpus
