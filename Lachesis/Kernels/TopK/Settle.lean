import Kernels.TopK.Easy

/-! # What a phase of stores and atomics leaves in memory -/

namespace Lachesis.TopK
open Front

/-- Two effects on a word: the words apart, or the same word and, for stores, the same number. -/
def Agree : Eff → Eff → Prop
  | .put fp v, .put fp' v' => Disj fp fp' ∨ fp = fp' ∧ v = v'
  | .tick fp .., .tick fp' .. => fp = fp' ∨ Disj fp fp'
  | x, y => Disj x.locs y.locs

theorem Disj.symm' {a b : Fp} (h : Disj a b) : Disj b a := fun l h1 h2 => h l h2 h1
theorem Agree.symm {x y : Eff} (h : Agree x y) : Agree y x := by
  cases x <;> cases y <;> simp only [Agree] at h ⊢ <;> first
    | exact Disj.symm' h
    | exact h.imp Disj.symm' fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩
    | exact h.imp Eq.symm Disj.symm'

/-- A store or an atomic, of a word of distinct bytes. -/
def Wordy : Eff → Prop
  | .put fp _ | .tick fp .. => fp.Nodup
  | _ => False

/-- **What the phase leaves**: every byte stored or added to holds its word's last number, every other what it held. -/
theorem settle {M : Mem} {es : Nat → List Eff} (fin : Fp → Nat) (hw : ∀ t < 1024, ∀ x ∈ es t, Wordy x)
    (h1 : ∀ t < 1024, ∀ t' < 1024, t ≠ t' → ∀ x ∈ es t, ∀ y ∈ es t', Agree x y) (h2 : ∀ t < 1024, (es t).Pairwise Agree) :
    ∃ M', Next M es fin M' ∧ (∀ l, ¬Wrote es l → M' l = M l) ∧
      (∀ t < 1024, ∀ fp v, .put fp v ∈ es t → ∀ i l, fp[i]? = some l → M' l = .num (v / 256 ^ i % 256)) ∧
      (∀ t < 1024, ∀ fp op a v, .tick fp op a v ∈ es t → ∀ i l, fp[i]? = some l → M' l = .num (fin fp / 256 ^ i % 256)) := by
  classical
  have all {t t' : Nat} (ht : t < 1024) (ht' : t' < 1024) {x y : Eff} (hx : x ∈ es t) (hy : y ∈ es t') : x = y ∨ Agree x y := by
    by_cases he : t = t'
    · subst he
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
      have hp := List.pairwise_iff_getElem.1 (h2 t ht)
      rcases Nat.lt_trichotomy i j with h | rfl | h
      · exact .inr (hp i j hi hj h)
      · exact .inl rfl
      · exact .inr (hp j i hj hi h).symm
    · exact .inr (h1 t ht t' ht' he x hx y hy)
  have hidx {fp : Fp} (hn : fp.Nodup) {i j : Nat} {l : Loc} (hi : fp[i]? = some l) (hj : fp[j]? = some l) : i = j := by
    obtain ⟨hi, e1⟩ := List.getElem?_eq_some_iff.1 hi; obtain ⟨hj, e2⟩ := List.getElem?_eq_some_iff.1 hj
    exact (List.Nodup.getElem_inj_iff hn).1 (e1.trans e2.symm)
  -- the writers of a byte agree
  have put {t t' : Nat} (ht : t < 1024) (ht' : t' < 1024) {fp : Fp} {v : Nat} {y : Eff} (hx : .put fp v ∈ es t) (hy : y ∈ es t') {l : Loc} (h1 : l ∈ fp) (h2 : l ∈ y.locs) : y = .put fp v := by
    rcases all ht ht' hx hy with rfl | h
    · rfl
    · cases y <;> simp only [Agree] at h
      · rcases h with h | ⟨rfl, rfl⟩
        · exact (h l h1 h2).elim
        · rfl
      all_goals exact (h l h1 h2).elim
  have tick {t t' : Nat} (ht : t < 1024) (ht' : t' < 1024) {fp : Fp} {op a v} {y : Eff} (hx : .tick fp op a v ∈ es t) (hy : y ∈ es t') {l : Loc} (h1 : l ∈ fp) (h2 : l ∈ y.locs) : ∃ op a v, y = .tick fp op a v := by
    rcases all ht ht' hx hy with rfl | h
    · exact ⟨_, _, _, rfl⟩
    · cases y <;> simp only [Agree] at h
      case tick => 
        rcases h with rfl | h
        · exact ⟨_, _, _, rfl⟩
        · exact (h l h1 h2).elim
      all_goals exact (h l h1 h2).elim
  let P (l : Loc) (b : Nat) := ∃ t < 1024, ∃ fp v i, .put fp v ∈ es t ∧ fp[i]? = some l ∧ b = v / 256 ^ i % 256
  let T (l : Loc) (b : Nat) := ∃ t < 1024, ∃ fp op a v i, .tick fp op a v ∈ es t ∧ fp[i]? = some l ∧ b = fin fp / 256 ^ i % 256
  have hP {l b b'} (h : P l b) (h' : P l b') : b = b' := by
    obtain ⟨t, ht, fp, v, i, hx, hi, rfl⟩ := h
    obtain ⟨t', ht', fp', v', i', hx', hi', rfl⟩ := h'
    cases put ht ht' hx hx' (List.mem_of_getElem? hi) (List.mem_of_getElem? hi')
    rw [hidx (hw t ht _ hx) hi hi']
  have hT {l b b'} (h : T l b) (h' : T l b') : b = b' := by
    obtain ⟨t, ht, fp, _, _, v, i, hx, hi, rfl⟩ := h
    obtain ⟨t', ht', fp', _, _, v', i', hx', hi', rfl⟩ := h'
    obtain ⟨_, _, _, e⟩ := tick ht ht' hx hx' (List.mem_of_getElem? hi) (List.mem_of_getElem? hi')
    cases e
    rw [hidx (hw t ht _ hx) hi hi']
  have hPT {l b b'} (h : P l b) (h' : T l b') : False := by
    obtain ⟨t, ht, fp, v, i, hx, hi, rfl⟩ := h
    obtain ⟨t', ht', fp', _, _, v', i', hx', hi', rfl⟩ := h'
    cases put ht ht' hx hx' (List.mem_of_getElem? hi) (List.mem_of_getElem? hi')
  refine ⟨fun l => if h : ∃ b, P l b then .num h.choose else if h : ∃ b, T l b then .num h.choose else M l, fun l => ?_, fun l hl => ?_, fun t ht fp v hx i l hi => ?_, fun t ht fp op a v hx i l hi => ?_⟩
  · beta_reduce
    split
    · rename_i h
      obtain ⟨t, ht, fp, v, i, hx, hi, he⟩ := h.choose_spec
      exact .put ⟨t, ht, _, hx, List.mem_of_getElem? hi⟩ fun t' ht' y hy hl => ⟨fp, v, i, put ht ht' hx hy (List.mem_of_getElem? hi) hl, hi, he⟩
    · split
      · rename_i h
        obtain ⟨t, ht, fp, _, _, v, i, hx, hi, he⟩ := h.choose_spec
        rw [he]
        exact .tick ⟨t, ht, _, hx, List.mem_of_getElem? hi⟩ hi fun t' ht' y hy hl => tick ht ht' hx hy (List.mem_of_getElem? hi) hl
      · rename_i hp ht
        refine .same fun ⟨t, h, x, hx, hl⟩ => ?_
        have := hw t h x hx
        cases x <;> simp only [Wordy] at this
        · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hl
          exact hp ⟨_, t, h, _, _, i, hx, hi, rfl⟩
        · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hl
          exact ht ⟨_, t, h, _, _, _, _, i, hx, hi, rfl⟩
  · beta_reduce
    rw [dite_eq_right, dite_eq_right]
    · rintro ⟨_, t, ht, fp, _, _, v, i, hx, hi, -⟩; exact hl ⟨t, ht, _, hx, List.mem_of_getElem? hi⟩
    · rintro ⟨_, t, ht, fp, v, i, hx, hi, -⟩; exact hl ⟨t, ht, _, hx, List.mem_of_getElem? hi⟩
  · have h : P l (v / 256 ^ i % 256) := ⟨t, ht, fp, v, i, hx, hi, rfl⟩
    beta_reduce
    rw [dite_eq_left ⟨_, h⟩]
    exact congrArg _ (hP (Exists.choose_spec (⟨_, h⟩ : ∃ b, P l b)) h)
  · have h : T l (fin fp / 256 ^ i % 256) := ⟨t, ht, fp, op, a, v, i, hx, hi, rfl⟩
    beta_reduce
    rw [dite_eq_right fun ⟨_, h'⟩ => hPT h' h, dite_eq_left ⟨_, h⟩]
    exact congrArg _ (hT (Exists.choose_spec (⟨_, h⟩ : ∃ b, T l b)) h)
end Lachesis.TopK
