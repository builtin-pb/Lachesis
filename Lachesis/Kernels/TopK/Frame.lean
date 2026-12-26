import Kernels.TopK.Solo
import Kernels.TopK.Settle

/-! # A phase of a block that works alone -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)

/-- The steps still to do of block 0 of row `ρ`. -/
abbrev Solo (B n b : Nat) (M : Mem) (Ts : Nat → Tree) : Prop :=
  Cta (fun q => env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (Rd0 k ρ (blk h hρ 0)) (Own0 k ρ (blk h hρ 0)) (fun _ => False) true B (fun M Ts => (∀ t < 1024, Ts t = .done) ∧ Won k d ρ M) n b M Ts

/-- What is always known of the memory: the input as it was, and the block's own places are bytes. -/
structure Mid (k : KLaunch) (d : KDecoded) (ρ c : Nat) (M : Mem) : Prop where
  given : ∀ l, Given k l → M l = mem0 k d l
  plain : ∀ l, Own0 k ρ c l → (M l).plain

variable {M : Mem} {R : Nat → Loc → Prop} {A : Loc → Prop} {B n b : Nat} {Ts : Nat → Tree} (P : Nat → List Eff → Tree → Prop)

/-- **One phase**: thread `t` ends it with a log and a tree of which `P t` holds. -/
theorem Solo.phase (hM : Mid k d ρ (blk h hρ 0) M) (hA : ∀ l, A l → Own0 k ρ (blk h hρ 0) l ∧ ∀ t < 1024, ¬R t l)
    (free : ∀ t < 1024, Free (env k d (th h (blk h hρ 0) t)) (mem0 k d) (Given k) (R t) A [] (0 + 1024 * 0) 0 (Ts t))
    (run : ∀ w < 32, Ww (fun q => env k d (th h (blk h hρ 0) q)) M (fun t l => Rd0 k ρ (blk h hρ 0) l ∧ (true = true → b ≤ 1 → ¬False) ∧ ¬A l ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬R t' l) w (fun es Ts => ∀ q < 32, P (32 * w + q) (es (32 * w + q)) (Ts (32 * w + q))) B (fun _ => []) Ts)
    (own : ∀ t < 1024, ∀ es T, P t es T → ∀ x ∈ es, Wordy x ∧ ∀ l ∈ x.locs, Own0 k ρ (blk h hρ 0) l)
    (agree : ∀ (es : Nat → List Eff) (fin : Fp → Nat) (Ts' : Nat → Tree), (∀ t < 1024, P t (es t) (Ts' t)) → Linear M es fin → (∀ t < 1024, ∀ t' < 1024, t ≠ t' → ∀ x ∈ es t, ∀ y ∈ es t', Agree x y) ∧ ∀ t < 1024, (es t).Pairwise Agree)
    (next : ∀ (es : Nat → List Eff) (fin : Fp → Nat) (Ts' : Nat → Tree) (M' : Mem), (∀ t < 1024, P t (es t) (Ts' t)) → Linear M es fin → Mid k d ρ (blk h hρ 0) M' → (∀ l, ¬Wrote es l → M' l = M l) →
      (∀ t < 1024, ∀ fp v, .put fp v ∈ es t → ∀ i l, fp[i]? = some l → M' l = .num (v / 256 ^ i % 256)) →
      (∀ t < 1024, ∀ fp op a v, .tick fp op a v ∈ es t → ∀ i l, fp[i]? = some l → M' l = .num (fin fp / 256 ^ i % 256)) →
      (∀ t < 1024, Ts' t = .done) ∧ Won k d ρ M' ∨ (∃ s, ∀ t < 1024, ∃ K, Ts' t = .act (.bar s) K) ∧ ∀ Ts'', (∀ t < 1024, Ts'' t = (Ts' t).next []) → Solo h hρ B n (b + 1) M' Ts'') :
    Solo h hρ B (n + 1) b M Ts := by
  refine .inr ⟨R, A, [], 0, 0, fun w es Ts => ∀ q < 32, P (32 * w + q) (es (32 * w + q)) (Ts (32 * w + q)), ?_⟩
  have hO {es : Nat → List Eff} {Ts' : Nat → Tree} (hP : ∀ t < 1024, P t (es t) (Ts' t)) : ∀ l, Wrote es l → Own0 k ρ (blk h hρ 0) l := fun l ⟨t, ht, x, hx, hl⟩ => (own t ht _ _ (hP t ht) x hx).2 l hl
  constructor
  · exact .inl rfl
  · intro l hl
    replace hl : A l := by simpa using hl
    exact ⟨rd0_own h (hA l hl).1, fun _ _ => id, (hA l hl).2⟩
  · exact ⟨_, _, .inl ⟨rfl, rfl⟩, free⟩
  · exact ⟨_, _, fun _ _ => .id, .inl fun _ _ => trivial, run⟩
  · intro es fin Ts' hP hL
    replace hP := OnWarp.all hP
    obtain ⟨g1, g2⟩ := agree es fin Ts' hP hL
    have hw {t} (ht : t < 1024) {x} (hx : x ∈ es t) := own t ht _ _ (hP t ht) x hx
    refine ⟨⟨fun t ht t' ht' hne x hx y hy => ?_, fun t ht => ?_⟩, hO hP, fun t ht fp v hx => ⟨fun l hl => hM.plain l ((hw ht hx).2 l hl), fun _ _ _ _ => id⟩, fun t ht _ _ _ hx => ((hw ht hx).1).elim, fun t ht _ _ hx => ((hw ht hx).1).elim, fun t ht _ _ hx => ((hw ht hx).1).elim⟩
    · have := g1 t ht t' ht' hne x hx y hy
      cases x <;> cases y <;> exact this
    · refine (List.Pairwise.imp_of_mem (R := Agree) (S := Follow) (fun {x y} hx hy h => ?_) (g2 t ht))
      have h1 := (hw ht hx).1; have h2 := (hw ht hy).1
      cases x <;> cases y <;> first | exact h | trivial | exact h1.elim | exact h2.elim
  · intro es fin Ts' hP hL
    replace hP := OnWarp.all hP
    obtain ⟨g1, g2⟩ := agree es fin Ts' hP hL
    obtain ⟨M', m1, m2, m3, m4⟩ := settle (M := M) fin (fun t ht x hx => (own t ht _ _ (hP t ht) x hx).1) g1 g2
    have hM' : Mid k d ρ (blk h hρ 0) M' := by
      refine ⟨fun l hl => ?_, fun l hl => ?_⟩
      · rw [m2 l fun hw => not_given h (hO hP l hw) hl]; exact hM.given l hl
      · by_cases hw : Wrote es l
        · obtain ⟨t, ht, x, hx, hl'⟩ := hw
          have := (own t ht _ _ (hP t ht) x hx).1
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hl'
          cases x
          case put => rw [m3 t ht _ _ hx i l hi]; trivial
          case tick => rw [m4 t ht _ _ _ _ hx i l hi]; trivial
          all_goals exact this.elim
        · rw [m2 l hw]; exact hM.plain l hl
    refine ⟨M', m1, ?_⟩
    rcases next es fin Ts' M' hP hL hM' m2 m3 m4 with h' | h'
    · exact .inl ⟨.inl h'.1, h'⟩
    · exact .inr h'
end
end Lachesis.TopK
