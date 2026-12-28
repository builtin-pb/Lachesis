import Kernels.TopK.D2

/-! # From one block's memory to the cluster's; the first two steps -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

omit [Behind] in
/-- **The blocks' memories, put together**: where block `r` may have written, its own; elsewhere what was there. -/
theorem glue {O : Nat → Loc → Prop} (ha : ∀ r < 8, ∀ r' < 8, r' ≠ r → ∀ l, O r l → ¬O r' l) (Ms : Nat → Mem) (M : Mem) : ∃ M' : Mem, (∀ l, (∃ r < 8, O r l ∧ (M' l).le (Ms r l)) ∨ (∀ r < 8, ¬O r l) ∧ (M' l).le (M l)) ∧
    (∀ r < 8, ∀ l, O r l → (Ms r l).plain → M' l = Ms r l) ∧ ∀ l, (∀ r < 8, ¬O r l) → (M l).plain → M' l = M l := by
  classical
  let nm (c : Cell) : Cell := if c.plain then c else .obj
  have h1 (c : Cell) : (nm c).le c := by
    by_cases h : c.plain
    · exact .inr ⟨h, .inl (ite_eq_left h)⟩
    · exact .inl (ite_eq_right h)
  refine ⟨fun l => nm (if h : ∃ r < 8, O r l then Ms h.choose l else M l), fun l => ?_, fun r hr l hl hp => ?_, fun l hl hp => ?_⟩
  · by_cases h : ∃ r < 8, O r l
    · refine .inl ⟨h.choose, h.choose_spec.1, h.choose_spec.2, ?_⟩
      beta_reduce; rw [dite_eq_left h]; exact h1 _
    · refine .inr ⟨fun r hr hl => h ⟨r, hr, hl⟩, ?_⟩
      beta_reduce; rw [dite_eq_right h]; exact h1 _
  · have h : ∃ r < 8, O r l := ⟨r, hr, hl⟩
    beta_reduce
    rw [dite_eq_left h]
    have : h.choose = r := by
      by_contra hne
      exact ha r hr _ h.choose_spec.1 hne l hl h.choose_spec.2
    rw [this]; exact ite_eq_left hp
  · beta_reduce
    rw [dite_eq_right fun ⟨r, hr, h⟩ => hl r hr h]; exact ite_eq_left hp

omit [Behind] in
/-- More phases may be allowed. -/
theorem Cta.mono {e : Nat → Env Reg Loc} {M0 : Mem} {Inp rd O D : Loc → Prop} {first : Bool} {B : Nat} {Fin : Mem → (Nat → Tree) → Prop} : ∀ {n m b : Nat} {M : Mem} {Ts : Nat → Tree}, n ≤ m → Cta e M0 Inp rd O D first B Fin n b M Ts → Cta e M0 Inp rd O D first B Fin m b M Ts
  | 0, 0, _, _, _, _, h => h
  | 0, _ + 1, _, _, _, _, h => .inl h
  | _ + 1, 0, _, _, _, hm, _ => by omega
  | n + 1, m + 1, _, _, _, hm, h => by
    rcases h with h | ⟨R, A, x, v, r, Q, P⟩
    · exact .inl h
    · refine .inr ⟨R, A, x, v, r, Q, { P with next := fun es fin Ts' h1 h2 => ?_ }⟩
      obtain ⟨M', g1, g2⟩ := P.next es fin Ts' h1 h2
      exact ⟨M', g1, g2.imp id fun ⟨g3, g4⟩ => ⟨g3, fun Ts'' h3 => Cta.mono (by omega) (g4 Ts'' h3)⟩⟩

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)

/-- The cluster's steps still to do. -/
abbrev Row (N B : Nat) (first : Bool) (n : Nat) (M : Mem) (Ts : Nat → Nat → Tree) : Prop :=
  Clu (eb h hρ) (mem0 k d) (Given k) (Aw k ρ) (fun r => Dl k (blk h hρ r)) (fun r => Home (blk h hρ r)) (Won k d ρ) N B first n M Ts

include h hρ

omit h hρ [Behind] in
theorem Holds4.eq_of {M M' : Mem} {c o v : Nat} (hv : Holds4 M c o v) (h : ∀ l ∈ wd c o, (M l).plain → M' l = M l) : Holds4 M' c o v := fun j hj => by
  rw [h _ (wd_mem.2 ⟨j, hj, rfl⟩) (by rw [hv j hj]; trivial)]; exact hv j hj

omit [Behind] in
theorem xs_apart {r r' : Nat} (hr : r < 8) (hr' : r' < 8) (hne : r' ≠ r) (l : Loc) (h1 : Xs2 k d h hρ r l) (h2 : Xs2 k d h hρ r' l) : False := by
  obtain ⟨R, hR, b, hb, h1⟩ := h1; obtain ⟨R', hR', b', hb', h2⟩ := h2
  exact wd_apart h hρ hR hR' (by omega) l h1 h2
omit [Behind] in
theorem xs_shr {r : Nat} (hr : r < 8) {l : Loc} (h1 : Xs2 k d h hρ r l) : ∃ R < 8, ∃ o, 528 ≤ o ∧ o < 4624 ∧ l = sr (blk h hρ R) o := by
  obtain ⟨R, hR, b, hb, h1⟩ := h1; obtain ⟨j, hj, rfl⟩ := wd_mem.1 h1
  exact ⟨R, hR, _, by omega, by omega, rfl⟩

omit [Behind] in
theorem mapa1615 {r q : Nat} (hr : r < 8) (hq : q < 1024) : (eb h hρ r q).mapa (v1615 k (tb h hρ r q)) (v1613 k (tb h hρ r q)) = some (q % 8 * 2 ^ 24 + (1280 + (528 + 4 * (128 * r + q / 8)))) := by
  obtain ⟨e1, e2⟩ := s1615 h hρ hr hq
  rw [e1, e2, h.mapa, win_r h hρ hr]
  have g1 : (r * 2 ^ 24 + (1280 + (528 + 4 * (128 * r + q / 8)))) / W24 = r := by change _ / 2 ^ 24 = _; omega
  have g2 : (r * 2 ^ 24 + (1280 + (528 + 4 * (128 * r + q / 8)))) % W24 = 1280 + (528 + 4 * (128 * r + q / 8)) := by change _ % 2 ^ 24 = _; omega
  rw [g1, g2, ite_eq_left ⟨hr, by omega⟩]

/-- **The second step.** -/
theorem step2 {F L N B n : Nat} {M : Mem} {Ts : Nat → Nat → Tree} (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hM : Grp k d h hρ L M) (hh : ∀ R < 8, ∀ b < 1024, Holds4 M (blk h hρ R) (528 + 4 * b) (hb k d ρ L R b))
    (hT : ∀ r < 8, ∀ q < 1024, Ts r q = ((T2083 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)).next []).next [])
    (next : ∀ M Ts, Grp k d h hρ L M → (∀ R < 8, ∀ b < 1024, Holds4 M (blk h hρ R) (528 + 4 * b) (tot k d ρ L b)) → (∀ r < 8, ∀ q < 1024, Ts r q = ((T2123 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)).next []).next []) → Row h hρ (N + 1) (B + 8) false n M Ts) :
    Row h hρ (N + 1) (B + 8) false (n + 1) M Ts := by
  refine ⟨Xs2 k d h hρ, Xs2 k d h hρ, fun _ _ _ => none, fun _ _ => [3773, 3775, 3777, 3780], true, fun r M' Ts' => (∀ R < 8, ∀ b < 128, Holds4 M' (blk h hρ R) (528 + 4 * (128 * r + b)) (tot k d ρ L (128 * r + b))) ∧ ∀ q < 1024, Ts' q = T2123 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r), ?_⟩
  constructor
  · refine ⟨_, fun r hr q hq => ?_, .inl fun _ _ _ h => h⟩
    have hadr := mapa1615 h hρ hr hq
    rw [hT r hr q hq, T2083_next]
    refine Stay.told hadr (by omega) ?_
    rw [dis0 (by omega)]
    refine ⟨trivial, fun _ _ => ⟨rfl, _, .inl ⟨rfl, by simp⟩, fun _ => ⟨rfl, _, .inl ⟨rfl, by simp⟩, fun _ => ⟨rfl, _, .inl ⟨rfl, by simp⟩, fun _ => ⟨fun fps he fp hf l hl => ?_, fun _ _ => ?_⟩⟩⟩⟩⟩
    · replace he : (eb h hρ r q).elems .cluster 4 1 _ = some fps := he
      rw [elems_cl h hρ (by omega) (by omega) (by omega)] at he
      cases he; rw [List.mem_singleton.1 hf] at hl; exact ⟨q % 8, by omega, q / 8, by omega, hl⟩
    · obtain ⟨K, K', e, e'⟩ := T2123_arr (t := tb h hρ r q) (F := F) (L := L) (s := st L r) (n := ln L r) (g := sg L r); rw [e]; exact ⟨rfl, rfl, K', e'⟩
  · exact .inl rfl
  · intro r hr
    have hs1 {l : Loc} {r' : Nat} (hr' : r' < 8) (hl : Xs2 k d h hρ r' l) : ¬Aw k ρ l := fun ⟨i, _, hm⟩ => by
      obtain ⟨_, _, _, _, _, rfl⟩ := xs_shr h hρ hr' hl
      obtain ⟨_, _, e⟩ := mine_heap h hm; cases e
    have := sum_blk h hρ (F := F) (B := B) (D := Dl k (blk h hρ r)) (rd := fun l => ¬Aw k ρ l ∧ (∀ r' < 8, r' ≠ r → ¬Xs2 k d h hρ r' l) ∧ (true = true ∨ Home (blk h hρ r) l)) hr hL2 hM hh (fun l hl => ⟨hs1 hr hl, fun r' hr' hne hl' => xs_apart h hρ hr hr' hne l hl hl', .inl rfl⟩) (hT r hr)
    exact Cta.mono (by omega) this
  · exact fun r hr r' hr' hne l h1 h2 => xs_apart h hρ hr hr' hne l h1 h2
  · intro Ms Ts' hF
    refine .inr ⟨fun _ => rfl, fun r hr => ⟨3780, fun q hq => by rw [(hF r hr).2 q hq]; exact T2123_arr⟩, ?_⟩
    obtain ⟨M', k1, k2, k3⟩ := glue (O := Xs2 k d h hρ) (fun r hr r' hr' hne l h1 h2 => xs_apart h hρ hr hr' hne l h1 h2) Ms M
    refine ⟨M', k1, fun Ts'' hT'' => next M' Ts'' ⟨fun l hl => ?_, fun R hR l hl ho => ?_, fun R hR p hp j hj => ?_, fun l hl => ?_⟩ (fun R hR b hb => ?_) fun r hr q hq => by rw [hT'' r hr q hq, (hF r hr).2 q hq]⟩
    · have h1 : ∀ r < 8, ¬Xs2 k d h hρ r l := fun r hr hl' => by
        obtain ⟨_, _, _, _, _, rfl⟩ := xs_shr h hρ hr hl'; exact not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩) hl
      rw [k3 l h1 ?_, hM.given l hl]
      rw [hM.given l hl]; exact mem0_plain h hl
    · by_cases h1 : ∃ r < 8, Xs2 k d h hρ r l
      · obtain ⟨r, hr, h1⟩ := h1
        have hp : (Ms r l).plain := by
          obtain ⟨R', hR', b, hb, h1⟩ := h1
          obtain ⟨j, hj, rfl⟩ := wd_mem.1 h1
          rw [(hF r hr).1 R' hR' b hb j hj]; trivial
        rw [k2 r hr l h1 hp]; exact hp
      · have hp := hM.plain R hR l hl ho
        rw [k3 l (fun r hr h2 => h1 ⟨r, hr, h2⟩) hp]; exact hp
    · have e := hM.score R hR p hp j hj
      rw [k3 _ (fun r hr h2 => ?_) (by rw [e]; trivial)]
      · exact e
      · obtain ⟨_, _, o, _, _, e⟩ := xs_shr h hρ hr h2
        have : 17024 + 2 * p + j = o := by simp only [sr, Loc.byte.injEq] at e; exact e.2.2
        omega
    · rw [k3 l (fun r hr h2 => ?_) (hM.mine l hl)]
      · exact hM.mine l hl
      · obtain ⟨_, _, _, _, _, e⟩ := xs_shr h hρ hr h2; obtain ⟨_, _, e'⟩ := mine_heap h hl; rw [e'] at e; cases e
    · have := (hF (b / 128) (by omega)).1 R hR (b % 128) (by omega)
      rw [show 128 * (b / 128) + b % 128 = b by omega] at this
      exact this.eq_of fun l hl hp => k2 (b / 128) (by omega) l ⟨R, hR, b % 128, by omega, by rwa [show 128 * (b / 128) + b % 128 = b by omega]⟩ hp
end
end Lachesis.TopK
#print axioms Lachesis.TopK.step2
