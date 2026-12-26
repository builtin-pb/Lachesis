import Kernels.TopK.Sl
import Kernels.TopK.Low
import Kernels.TopK.Short

/-! # A row that one block works on -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- What other rows may change. -/
abbrev Aw (k : KLaunch) (ρ : Nat) (l : Loc) : Prop := ∃ i, i ≠ ρ ∧ Mine k i l
/-- What block 0 may change: its own memory and the row's. -/
def Own0 (k : KLaunch) (ρ c : Nat) (l : Loc) : Prop := (∃ v u o, l = .byte v (some (c, u)) o) ∨ Mine k ρ l
/-- What block 0 may read. -/
def Rd0 (k : KLaunch) (ρ c : Nat) (l : Loc) : Prop := ¬Aw k ρ l ∧ (∀ r' < 8, r' ≠ 0 → ¬(r' = 0 ∧ ¬Given k l)) ∧ (false = true ∨ Home c l)

theorem Whole.mono {e : Env Reg Loc} {R R' : Loc → Prop} (hR : ∀ l, R l → R' l) {T : Tree} : Whole e R T → Whole e R' T := by
  induction T with
  | done | more => exact id
  | tau T ih => exact ih
  | act a K ih =>
    rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, fun as ha => ih as (h3 as ha)⟩
    cases a <;> first
      | exact fun fps he fp hf l hl => hR l (h2 fps he fp hf l hl)
      | exact fun fp he l hl => hR l (h2 fp he l hl)
      | exact ⟨fun fp he l hl => hR l (h2.1 fp he l hl), fun fp he l hl => hR l (h2.2 fp he l hl)⟩
      | trivial

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h

theorem not_given {c : Nat} {l : Loc} (hl : Own0 k ρ c l) : ¬Given k l := fun hg => by
  rcases hl with ⟨v, u, o, rfl⟩ | hm
  · obtain ⟨_, _, -, -, -, -, h3⟩ := given_at h hg
    obtain ⟨_, _, _, _, e⟩ := KLaunch.allocLoc_heap h3; cases e
  · exact given_mine h hg hm
omit h in
theorem home_heap {c : Nat} {l : Loc} (hl : ∃ i o, l = .heap i o) : Home c l := fun v c' u o e => by obtain ⟨_, _, h⟩ := hl; rw [h] at e; cases e
theorem rd0_given {c : Nat} {l : Loc} (hl : Given k l) : Rd0 k ρ c l := by
  refine ⟨fun ⟨i, _, hm⟩ => given_mine h hl hm, fun _ _ h' h'' => h' h''.1, .inr (home_heap ?_)⟩
  obtain ⟨_, _, -, -, -, -, h3⟩ := given_at h hl
  obtain ⟨_, _, _, _, e⟩ := KLaunch.allocLoc_heap h3; exact ⟨_, _, e⟩
theorem rd0_own {c : Nat} {l : Loc} (hl : Own0 k ρ c l) : Rd0 k ρ c l := by
  refine ⟨fun ⟨i, hi, hm⟩ => ?_, fun _ _ h' h'' => h' h''.1, .inr ?_⟩
  · rcases hl with ⟨v, u, o, rfl⟩ | hm'
    · obtain ⟨_, _, e⟩ := mine_heap h hm; cases e
    · exact mine_apart h hi hm hm'
  · rcases hl with ⟨v, u, o, rfl⟩ | hm'
    · intro _ _ _ _ e; cases e; rfl
    · exact home_heap (mine_heap h hm')

/-- Where the copies of a block go, if its row is long enough to be staged. -/
def Dk (k : KLaunch) (c : Nat) (l : Loc) : Prop := (16384 : Int) < toInt 32 (length k (rw_ k c)) ∧ Staged c l

/-- The other blocks load the length and leave; block 0 works through its phases. -/
theorem clu_solo {F N N' B : Nat} (hB : 2 ≤ B) (hlo : ¬(16384 : Int) < toInt 32 (length k ρ)) (hhi : (2048 : Int) < toInt 32 (length k ρ))
    (hb : Cta (fun q => env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (Rd0 k ρ (blk h hρ 0)) (Own0 k ρ (blk h hρ 0)) (fun _ => False) true B (fun M Ts => (∀ t < 1024, Ts t = .done) ∧ Won k d ρ M) (N' + 1) 0 (mem0 k d) (fun q => T0 (t := th h (blk h hρ 0) q) F)) :
    Clu (fun r q => env k d (th h (blk h hρ r) q)) (mem0 k d) (Given k) (Aw k ρ) (fun r => Dk k (blk h hρ r)) (fun r => Home (blk h hρ r)) (Won k d ρ) (N' + 1) B true (N + 1) (mem0 k d) (fun r q => T0 (t := th h (blk h hρ r) q) F) := by
  have hrk {q r : Nat} (hr : r < 8) : rk k (th h (blk h hρ r) q).1 = r := blk_rk h hρ hr
  have hrw {q r : Nat} : rw_ k (th h (blk h hρ r) q).1 = ρ := blk_row h hρ r
  have hD {r : Nat} : Dk k (blk h hρ r) = fun _ => False := funext fun l => by simp only [Dk, blk_row h hρ r, hlo, false_and]
  have idle {r q : Nat} (hr : r < 8) (h0 : r ≠ 0) : ∃ K, T0 (k := k) (t := th h (blk h hρ r) q) F = .act (.ld (.sp .global) 4 1 (dis 64 (v21 k (th h (blk h hρ r) q)) 0)) K ∧ K [length k ρ] = .done := by
    unfold T0
    refine ⟨_, rfl, ?_⟩
    simp only [List.getD_cons_zero, a_gts]
    rw [br_yes (by exact hhi), br_not (by exact hlo)]
    have hv : v31 k (th h (blk h hρ r) q) ≠ 0 := by
      rw [v31, v0, a_ne, hrk hr, ind_ne]; omega
    rw [br_pos hv]; rfl
  refine ⟨fun r l => r = 0 ∧ ¬Given k l, fun r l => r = 0 ∧ Own0 k ρ (blk h hρ 0) l, fun _ _ => Gb, fun _ _ => [], false, fun r M Ts => (∀ t < 1024, Ts t = .done) ∧ (r = 0 → Won k d ρ M), ?_⟩
  constructor
  · refine ⟨_, fun r hr q hq => ?_, .inl fun _ _ _ h => h⟩
    by_cases h0 : r = 0
    · subst h0
      have hw := whole_all h (th h (blk h hρ 0) q) F
      unfold T0 at hw ⊢
      refine ⟨hw.2.1, fun as ha => ?_⟩
      have hw' := hw.2.2 as ha.1
      rw [told_len h _ ha, hrw] at hw' ⊢
      refine (?_ : Still _ _) _ _ _ (hw'.mono fun l hl => ⟨rfl, hl.2.1⟩)
      simp only [List.getD_cons_zero, a_gts]
      rw [br_yes (by exact hhi), br_not (by exact hlo)]
      refine .br' (.act' rfl fun _ => .br' (.act' rfl fun _ => .act' rfl fun _ => ?_) ?_) (sl9460 _) <;> exact sl62 _ _ _
    · obtain ⟨K, h1, h2⟩ := idle (q := q) hr h0
      rw [h1]
      refine ⟨trivial, fun as ha => ?_⟩
      rw [told_len h _ ha, hrw, h2]; trivial
  · right
    rintro r hr l ⟨rfl, hl⟩
    exact (rd0_own h hl).2.2.resolve_left (by simp)
  · intro r hr
    by_cases h0 : r = 0
    · subst h0
      rw [show (fun l => 0 = 0 ∧ Own0 k ρ (blk h hρ 0) l) = Own0 k ρ (blk h hρ 0) from funext fun l => by simp, hD]
      simp only [forall_const]
      exact hb
    · right
      obtain ⟨B, rfl⟩ : ∃ B', B = B' + 2 := ⟨B - 2, by omega⟩
      refine ⟨fun _ _ => False, fun _ => False, [], 0, 0, _, Phase.lanes (B := B + 1) (P := fun _ es T => es = [] ∧ T = .done) (fun q hq => ?_) (fun q hq => ?_) ?_ (fun es Ts' hP => ?_) fun es fin Ts' hP => ?_⟩
      · obtain ⟨K, h1, h2⟩ := idle (q := q) hr h0
        beta_reduce
        rw [h1]
        refine .inr (.inl ⟨trivial, fun as ha => ?_⟩)
        rw [told_len h _ ha, hrw, h2]; trivial
      · obtain ⟨K, h1, h2⟩ := idle (q := q) hr h0
        obtain ⟨fps, g1, g2, g3⟩ := h.load_len (th h (blk h hρ r) q) hrw.symm
        beta_reduce
        rw [h1]
        refine .ld (vs := [length k ρ]) g1 g2 (fun fp hf l hl => ⟨⟨?_, fun _ _ => ?_, id, by simp, fun _ _ _ => id⟩, by simp⟩) (by rw [h2]; exact .stop ⟨rfl, rfl⟩ trivial)
        · refine ⟨(rd0_given (c := 0) h (g3 fp hf l hl)).1, fun _ _ _ h' => h'.2 (g3 fp hf l hl), .inr ((rd0_given (ρ := ρ) h (g3 fp hf l hl)).2.2.resolve_left (by simp))⟩
        · rw [hD]; exact id
      · rintro t es T ⟨-, rfl⟩; trivial
      · have none {t : Nat} (ht : t < 1024) {y : Eff} (hy : y ∈ es t) : False := by rw [(hP t ht).1] at hy; cases hy
        exact ⟨⟨fun t ht t' ht' hne y hy => (none ht hy).elim, fun t ht => by rw [(hP t ht).1]; exact .nil⟩, fun l ⟨t, ht, y, hy, _⟩ => (none ht hy).elim, fun t ht fp v hy => (none ht hy).elim, fun t ht _ _ _ hy => (none ht hy).elim, fun t ht _ _ hy => (none ht hy).elim, fun t ht _ _ hy => (none ht hy).elim⟩
      · exact ⟨mem0 k d, fun l => .same fun ⟨t, ht, y, hy, _⟩ => (by rw [(hP t ht).1] at hy; cases hy), .inl ⟨.inl fun t ht => (hP t ht).2, fun t ht => (hP t ht).2, fun h' => (h0 h').elim⟩⟩
  · rintro r hr r' hr' hne l ⟨h1, -⟩ ⟨h2, -⟩; omega
  · intro Ms Ts' hF
    exact .inl ⟨rfl, fun r hr => (hF r hr).1, _, joined_ok _ Ms _, ((hF 0 (by omega)).2 rfl).mono fun i hi l hl b hb => joined_eq (fun r _ r' _ hne l ⟨h1, _⟩ ⟨h2, _⟩ => hne (h2.trans h1.symm)) (r := 0) (by omega) ⟨rfl, .inr (outw_mine h hρ hi l hl)⟩ hb⟩
end
end Lachesis.TopK
