import Kernels.TopK.E8
import Kernels.TopK.Mid

/-! # A long row's first two steps together, and the copies of every row -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

theorem far_len (hhi : (16384 : Int) < toInt 32 (length k ρ)) : length k ρ = len k ρ ∧ 16384 < length k ρ ∧ length k ρ ≤ 2 ^ 19 := by
  have h1 := (mem0_length h hρ).2
  have h2 : length k ρ < 2 ^ 31 := by
    by_contra hn
    rw [toInt] at hhi
    rw [Nat.mod_eq_of_lt h1] at hhi
    split at hhi <;> omega
  rw [toInt_small h2] at hhi
  have h3 : len k ρ = length k ρ := by unfold len; rw [ite_eq_left h2]
  have h4 := (len_le h hρ).2.1
  omega

omit h hρ in
theorem clu_cast {e : Nat → Nat → Env Reg Loc} {M0 : Mem} {Inp away : Loc → Prop} {D home : Nat → Loc → Prop} {End : Mem → Prop} {N N' B B' n : Nat} {f : Bool} {M : Mem} {Ts : Nat → Nat → Tree} (hN : N = N') (hB : B = B') (hc : Clu e M0 Inp away D home End N B f n M Ts) : Clu e M0 Inp away D home End N' B' f n M Ts := by
  subst hN; subst hB; exact hc

set_option maxRecDepth 100000 in
theorem row_long2 [Behind] {n N B F L : Nat} (hN : 1 ≤ N) (hB : 8 ≤ B) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (rest : (∀ [Behind] (M : Mem) (Ts : Nat → Nat → Tree), Grp k d h hρ L M → (∀ R < 8, ∀ b < 1024, Holds4 M (blk h hρ R) (528 + 4 * b) (tot k d ρ L b)) →
      (∀ r < 8, ∀ q < 1024, Ts r q = ((T2123 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)).next []).next []) → Row h hρ N B false n M Ts)) {M : Mem} {Ts : Nat → Nat → Tree} (hM : Grp k d h hρ L M) (hh : ∀ R < 8, ∀ b < 1024, Holds4 M (blk h hρ R) (528 + 4 * b) (hb k d ρ L R b))
    (hT : ∀ r < 8, ∀ q < 1024, Ts r q = ((T2083 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)).next []).next []) : Row h hρ N B false (n + 1) M Ts := by
  obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  obtain ⟨B, rfl⟩ : ∃ B', B = B' + 8 := ⟨B - 8, by omega⟩
  exact step2 h hρ hL2 hM hh hT rest

set_option maxRecDepth 100000 in
theorem row_long {n N B F L : Nat} (hN : 3 ≤ N) (hB : 290 ≤ B) (hF : 6 ≤ F) (hL : L = length k ρ) (hL3 : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (rest : (∀ [Behind] (M : Mem) (Ts : Nat → Nat → Tree), Grp k d h hρ L M → (∀ R < 8, ∀ b < 1024, Holds4 M (blk h hρ R) (528 + 4 * b) (tot k d ρ L b)) →
      (∀ r < 8, ∀ q < 1024, Ts r q = ((T2123 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)).next []).next []) → Row h hρ N B false n M Ts)) :
    Row h hρ N B true (n + 1 + 1) (mem0 k d) (fun r q => T0 (t := tb h hρ r q) F) := by
  have s2 : ∀ [Behind] (M : Mem) (Ts : Nat → Nat → Tree), Grp k d h hρ L M → (∀ R < 8, ∀ b < 1024, Holds4 M (blk h hρ R) (528 + 4 * b) (hb k d ρ L R b)) →
      (∀ r < 8, ∀ q < 1024, Ts r q = ((T2083 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)).next []).next []) → Row h hρ N B false (n + 1) M Ts := fun M Ts hM hh hT => by
    exact row_long2 h hρ (n := n) (N := N) (B := B) (F := F) (L := L) (by omega) (by omega) hL2 rest hM hh hT
  clear rest
  exact clu_cast (N := N - 3 + 3) (B := B - 290 + 290) (by omega) (by omega) (step1 h hρ (F := F) (L := L) (N := N - 3) (B := B - 290) (n := n + 1) (by omega) hL hL3 hL2 fun M Ts hM hh hT => clu_cast (N := N) (B := B) (by omega) (by omega) (s2 M Ts hM hh hT))

omit hρ in
theorem once_all (t : Thread k) {F : Nat} (hF : 4 ≤ F) : Once (env k d t) (mem0 k d) (Given k) (Dl k t.1) 0 0 (T0 (k := k) (t := t) F) := by
  by_cases hlo : (16384 : Int) < toInt 32 (length k (rw_ k t.1))
  · have hρ := (h.row33 t).1
    have hf := far_len h hρ hlo
    have e : tb h hρ (rk k t.1) t.2.val = t := by unfold tb; rw [← blk_of h hρ rfl]; exact th_self h
    have k2 : ∀ t', tb h hρ (rk k t.1) t.2.val = t' → Once (env k d t') (mem0 k d) (Given k) (Dl k t'.1) 0 0 (T0 (k := k) (t := t') F) := by
      rintro _ rfl; exact once_long h hρ (F := F) hF (r := rk k t.1) (q := t.2.val) (h.rk_lt t) (h.tid t) rfl hf.1 hf.2
    exact k2 t e
  · exact once_low h t hlo

/-! The same trees under the two names of a thread; the trees are not to be unfolded for it. -/
theorem T0_tb {F r q : Nat} : T0 (k := k) (t := tb h hρ r q) F = T0 (t := th h (blk h hρ r) q) F := congrArg (fun t => T0 (k := k) (t := t) F) (show tb h hρ r q = th h (blk h hρ r) q from rfl)
theorem row_tb {n N B F : Nat} : Row h hρ N B true n (mem0 k d) (fun r q => T0 (t := tb h hρ r q) F) = Row h hρ N B true n (mem0 k d) (fun r q => T0 (t := th h (blk h hρ r) q) F) :=
  congrArg (Row h hρ N B true n (mem0 k d)) (funext fun _ => funext fun _ => T0_tb h hρ)

omit hρ in
theorem away_aw : ∀ l, Given k l → ¬Aw k ρ l := fun _ hl hm => hm.elim fun _ h2 => given_mine h hl h2.2
theorem dl_sr : ∀ r l, Dl k (blk h hρ r) l → ∃ c o, l = sr c o := fun _ _ hl => hl.sr.elim fun o e => ⟨_, o, e⟩

theorem row_short {n N B F : Nat} (hhi : ¬(2048 : Int) < toInt 32 (length k ρ)) : Row h hρ (N + 1) (B + 7) true (n + 1) (mem0 k d) (fun r q => T0 (t := th h (blk h hρ r) q) (F + 2)) :=
  @clu_short k d h ρ hρ hhi (Aw k ρ) (away_aw h) (fun r => Dl k (blk h hρ r)) (dl_sr h hρ) F n N B

theorem row_mid {n N B F : Nat} (hF : 6 ≤ F) (hlo : ¬(16384 : Int) < toInt 32 (length k ρ)) (hhi : (2048 : Int) < toInt 32 (length k ρ)) :
    Row h hρ (N + 37) (B + 46) true (n + 1) (mem0 k d) (fun r q => T0 (t := th h (blk h hρ r) q) F) := by
  have hL := long_len h hρ hlo hhi
  have hD : (fun r => Dl k (blk h hρ r)) = fun r => Dk k (blk h hρ r) := funext fun r => funext fun l => by simp only [Dl, Dk, blk_row h hρ r, hlo, false_and]
  have h2 := @clu_solo k d h ρ hρ F n (N + 36) (B + 46) (by omega) hlo hhi (Cta.mono (by omega) (solo_mid h hρ hF hL (scores_end h hρ)))
  rw [← hD] at h2
  exact h2
end

/-- **What is left of the claim**: from the third step on, a row of more than 16,384 scores. -/
theorem plan_of_rest (h : Setup k d) {n N B : Nat}
    (rest : ∀ F ≥ 16, ∀ (ρ : Nat) (hρ : ρ < rows k) (L : Nat), L = length k ρ → L = len k ρ → 16384 < L ∧ L ≤ 2 ^ 19 → ∀ [Behind] (M : Mem) (Ts : Nat → Nat → Tree), Grp k d h hρ L M → (∀ R < 8, ∀ b < 1024, Holds4 M (blk h hρ R) (528 + 4 * b) (tot k d ρ L b)) →
      (∀ r < 8, ∀ q < 1024, Ts r q = ((T2123 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)).next []).next []) → Row h hρ (N + 37) (B + 290) false n M Ts) : ∀ F ≥ 16, Plan h (fun t => T0 (k := k) (t := t) F) (mem0 k d) (Given k) (Mine k) (Dl k) (Won k d) (n + 1 + 1) (N + 37) (B + 290) := fun F hF =>
    { flat := mem0_flat h
      inp := fun _ hl => .inl (given_heap h hl)
      whole := fun t => whole_all h t F
      once := fun t => once_all h t (by omega)
      gx := fun _ _ _ hij hl => mine_apart h hij hl
      row := fun ρ hρ => by
        by_cases hlo : (16384 : Int) < toInt 32 (length k ρ)
        · have hf := far_len h hρ hlo
          have := row_long h hρ (n := n) (N := N + 37) (B := B + 290) (F := F) (L := length k ρ) (by omega) (by omega) (by omega) rfl hf.1 hf.2 (rest F hF ρ hρ (length k ρ) rfl hf.1 hf.2)
          rw [row_tb h hρ] at this
          exact this
        · by_cases hhi : (2048 : Int) < toInt 32 (length k ρ)
          · exact row_mid h hρ (n := n + 1) (N := N) (B := B + 244) (by omega) hlo hhi
          · obtain ⟨F, rfl⟩ : ∃ F', F = F' + 2 := ⟨F - 2, by omega⟩
            exact row_short h hρ (n := n + 1) (N := N + 36) (B := B + 283) hhi }
end Lachesis.TopK
#print axioms Lachesis.TopK.plan_of_rest
