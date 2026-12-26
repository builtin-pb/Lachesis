import Kernels.TopK.Arith

/-! # Phases without a meeting -/

namespace Lachesis.TopK
open Front

section
variable {e : Nat → Env Reg Loc} {M : Mem} {rd : Nat → Loc → Prop}

/-- The lanes of a warp, each on its own. -/
theorem Ww.lanes {w n : Nat} {P : Nat → List Eff → Tree → Prop} {es : Nat → List Eff} {Ts : Nat → Tree} (h : ∀ q < 32, Lw e M rd (32 * w + q) (P (32 * w + q)) n (es (32 * w + q)) (Ts (32 * w + q))) (hP : ∀ t es T, P t es T → T.halts) :
    Ww e M rd w (fun es Ts => ∀ q < 32, P (32 * w + q) (es (32 * w + q)) (Ts (32 * w + q))) (n + 1) es Ts :=
  .run (fun q => P (32 * w + q)) h fun _ _ h' => .stop h' fun q hq => hP _ _ _ (h' q hq)

theorem OnWarp.all {P : Nat → List Eff → Tree → Prop} {es : Nat → List Eff} {Ts : Nat → Tree} (h : ∀ w < 32, OnWarp (fun w es Ts => ∀ q < 32, P (32 * w + q) (es (32 * w + q)) (Ts (32 * w + q))) es Ts w) : ∀ t < 1024, P t (es t) (Ts t) := fun t ht => by
  obtain ⟨es1, T1, h1, h2⟩ := h (t / 32) (by omega)
  have h3 := h1 (t % 32) (by omega); have h4 := h2 (t % 32) (by omega)
  rw [show 32 * (t / 32) + t % 32 = t by omega] at h3 h4
  rw [← h4.1, ← h4.2]; exact h3
end

variable {e : Nat → Env Reg Loc} {M0 : Mem} {Inp : Loc → Prop} {rd O D : Loc → Prop} {first : Bool} {B : Nat} {Fin : Mem → (Nat → Tree) → Prop}

/-- **A phase whose threads go each on its own**, without atomics: what thread `t` does and where it halts satisfies `P t`. -/
theorem Phase.lanes {After : Mem → (Nat → Tree) → Prop} {b : Nat} {M : Mem} {Ts : Nat → Tree} {R : Nat → Loc → Prop} (P : Nat → List Eff → Tree → Prop)
    (free : ∀ t < 1024, Free (e t) M0 Inp (R t) (fun _ => False) [] (0 + 1024 * 0) 0 (Ts t))
    (run : ∀ t < 1024, Lw e M (fun t l => rd l ∧ (first = true → b ≤ 1 → ¬D l) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬R t' l) t (P t) B [] (Ts t))
    (halts : ∀ t es T, P t es T → T.halts)
    (fits : ∀ (es : Nat → List Eff) (Ts' : Nat → Tree), (∀ t < 1024, P t (es t) (Ts' t)) → Compat es ∧ (∀ l, Wrote es l → O l) ∧
      (∀ t < 1024, ∀ fp v, .put fp v ∈ es t → M.all Cell.plain fp ∧ (first = true → b ≤ 1 → ∀ l ∈ fp, ¬D l)) ∧ (∀ t < 1024, ∀ ls ld mb, .cpy ls ld mb ∈ es t → ∀ l ∈ ls, Inp l) ∧
      (∀ t < 1024, ∀ fp m, .mbI fp m ∈ es t → first = true ∧ b = 0) ∧ ∀ t < 1024, ∀ fp tx, .exp fp tx ∈ es t → ∀ l ∈ fp, rd l)
    (next : ∀ (es : Nat → List Eff) (fin : Fp → Nat) (Ts' : Nat → Tree), (∀ t < 1024, P t (es t) (Ts' t)) → ∃ M', Next M es fin M' ∧
      (Halt Ts' ∧ Fin M' Ts' ∨ (∃ s, ∀ t < 1024, ∃ K, Ts' t = .act (.bar s) K) ∧ ∀ Ts'', (∀ t < 1024, Ts'' t = (Ts' t).next []) → After M' Ts'')) :
    Phase e M0 Inp rd O D first (B + 1) Fin After b M Ts R (fun _ => False) [] 0 0 (fun w es Ts => ∀ q < 32, P (32 * w + q) (es (32 * w + q)) (Ts (32 * w + q))) where
  word := .inl rfl
  atoms l h := by simp at h
  free := ⟨_, _, .inl ⟨rfl, rfl⟩, free⟩
  run := ⟨_, _, fun _ _ => .id, .inl fun _ _ => trivial, fun w hw => Ww.lanes (fun q hq => run _ (by omega)) halts⟩
  fits es fin Ts' h _ := fits es Ts' (OnWarp.all h)
  next es fin Ts' h _ := next es fin Ts' (OnWarp.all h)
end Lachesis.TopK
