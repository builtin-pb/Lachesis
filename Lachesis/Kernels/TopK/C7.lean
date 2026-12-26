import Kernels.TopK.C6

/-! # The third phase whole -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- The kinds of effects of the count. -/
theorem gh_kind {ρ c L r q p x : Nat} (hp : p < 65536 + 4) {e : Eff} (he : e ∈ gh k d ρ c L r q p x) : (∃ i < 4, p = 65536 + i ∧ (e = .pol (mbp c i) ∨ e = .put (lw c q i) 1)) ∨ ∃ b < 1024, e = .tick (wd c (528 + 4 * b)) (.alu (.add 32)) 1 x := by
  unfold gh at he
  split at he
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    exact .inl ⟨p - 65536, by omega, by omega, he⟩
  · exact .inr ⟨_, kb_lt, List.mem_singleton.1 he⟩
theorem vs_kind {ρ c L r q s n : Nat} {es : List Eff} (hs : s ≤ 4) (hn : n ≤ 65536) (h : Vs (gh k d ρ c L r q) (vh s n q) es) {e : Eff} (he : e ∈ es) : (∃ i < 4, e = .pol (mbp c i) ∨ e = .put (lw c q i) 1) ∨ ∃ b < 1024, ∃ x, e = .tick (wd c (528 + 4 * b)) (.alu (.add 32)) 1 x := by
  obtain ⟨y, _, rfl⟩ := h
  obtain ⟨p, hp, he⟩ := List.mem_flatMap.1 he
  have : p < 65536 + 4 := by obtain ⟨_, _, h | ⟨h, _⟩⟩ := vh_mem.1 hp <;> omega
  rcases gh_kind this he with ⟨i, hi, _, he⟩ | ⟨b, hb, he⟩
  · exact .inl ⟨i, hi, he⟩
  · exact .inr ⟨b, hb, _, he⟩

/-- How often a bin is counted. -/
theorem ticks_gh {ρ c L r q b : Nat} {y : Nat → Nat} : ∀ {l : List Nat}, (ticksAt (wd c (528 + 4 * b)) (l.flatMap fun i => gh k d ρ c L r q i (y i))).length = (l.filter fun p => p < 65536 ∧ kb k d ρ L r p = b).length ∧
    ∀ z ∈ ticksAt (wd c (528 + 4 * b)) (l.flatMap fun i => gh k d ρ c L r q i (y i)), z.1 = .alu (.add 32) ∧ z.2.1 = 1
  | [] => ⟨rfl, by intro z hz; cases hz⟩
  | p :: l => by
    classical
    have ih := ticks_gh (ρ := ρ) (c := c) (L := L) (r := r) (q := q) (b := b) (y := y) (l := l)
    have e : ticksAt (wd c (528 + 4 * b)) ((p :: l).flatMap fun i => gh k d ρ c L r q i (y i)) = ticksAt (wd c (528 + 4 * b)) (gh k d ρ c L r q p (y p)) ++ ticksAt (wd c (528 + 4 * b)) (l.flatMap fun i => gh k d ρ c L r q i (y i)) := by
      rw [List.flatMap_cons]; unfold ticksAt; exact List.filterMap_append
    rw [e]
    by_cases hp : 65536 ≤ p
    · have : ticksAt (wd c (528 + 4 * b)) (gh k d ρ c L r q p (y p)) = [] := by unfold gh ticksAt; rw [ite_eq_left hp]; rfl
      rw [this, List.nil_append, List.filter_cons_of_neg (by simp; omega)]; exact ih
    · by_cases hb : kb k d ρ L r p = b
      · have : ticksAt (wd c (528 + 4 * b)) (gh k d ρ c L r q p (y p)) = [(.alu (.add 32), 1, y p)] := by unfold gh ticksAt; rw [ite_eq_right hp, hb]; simp
        rw [this, List.filter_cons_of_pos (by simp [hb]; omega)]
        refine ⟨by simp [ih.1], fun z hz => ?_⟩
        rcases List.mem_append.1 hz with hz | hz
        · rw [List.mem_singleton.1 hz]; exact ⟨rfl, rfl⟩
        · exact ih.2 z hz
      · have hne : wd c (528 + 4 * kb k d ρ L r p) ≠ wd c (528 + 4 * b) := fun h => hb (by have := wd_inj h; omega)
        have : ticksAt (wd c (528 + 4 * b)) (gh k d ρ c L r q p (y p)) = [] := by unfold gh ticksAt; rw [ite_eq_right hp]; simp [hne]
        rw [this, List.nil_append, List.filter_cons_of_neg (by simp [hb])]; exact ih

/-- No wait. -/
def np : Eff → Bool | .pol _ => false | _ => true
theorem ticks_np (fp : Fp) : ∀ l : List Eff, ticksAt fp (l.filter np) = ticksAt fp l
  | [] => rfl
  | x :: l => by
    have ih := ticks_np fp l
    unfold ticksAt at ih ⊢
    cases x <;> simp only [List.filter_cons, np, ite_true, Bool.false_eq_true, ite_false, List.filterMap_cons, ih]

/-- What a block holds when the cluster first meets: its staged scores and its own count of them. -/
structure Cnt (k : KLaunch) (d : KDecoded) (ρ c L r : Nat) (M : Mem) : Prop where
  given : ∀ l, Given k l → M l = mem0 k d l
  plain : ∀ l, Shr c l → (∀ o < 32, l ≠ sr c o) → (M l).plain
  score : ∀ p < 8 * ((ln L r + 7) / 8), ∀ j < 2, M (sr c (17024 + 2 * p + j)) = .num (val k d ρ L (st L r + p) / 256 ^ j % 256)
  hist : ∀ b < 1024, Holds4 M c (528 + 4 * b) (num (ln L r) fun p => kb k d ρ L r p = b)

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {r : Nat}
include h hρ

/-- The value-free side of the loop. -/
theorem Free.lp3 {R A : Loc → Prop} {q F L : Nat} (hr : r < 8) (hq : q < 1024) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hR : ∀ i < 4, ∀ l ∈ lw (blk h hρ r) q i, R l) (hA : ∀ b < 1024, ∀ l ∈ wd (blk h hρ r) (528 + 4 * b), A l) :
    ∀ (F' i : Nat), i < sg L r → Free (eb h hρ r q) (mem0 k d) (Given k) R A [] (0 + 1024 * 0) 0 (TopK.lp3 k d h hρ r q F F' L i)
  | 0, _, _ => trivial
  | F' + 1, i, hi => by
    have h4 := sg_le (r := r) hL2.2
    have hu : ((tb h hρ r q).2 : Nat) = q := th_val h hq
    rw [lp3_eq h hρ hr hq hL2 hi]
    refine .inr (.inl ⟨trivial, fun a _ => .inr (.inl ⟨trivial, fun _ _ => .inr (.inl ⟨fun fps he fp hf l hl => ?_, fun _ _ => ?_⟩)⟩)⟩)
    · rw [show ([AluOp.apply (.add 32) [a.getD 0 0, 1]] : List Nat).length = 1 from rfl, elems_lo h (tb h hρ r q) (j := i) rfl (by omega) (.inl rfl)] at he
      cases he
      obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hf
      have : i' = 0 := by simpa using hi'
      subst this
      rw [hu] at hl; exact hR i (by omega) l hl
    have hX : Free (eb h hρ r q) (mem0 k d) (Given k) R A [] (0 + 1024 * 0) 0 (if i + 1 = sg L r then T2083 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r) else TopK.lp3 k d h hρ r q F F' L (i + 1)) := by
      split
      · exact .inl rfl
      · exact Free.lp3 hr hq hL2 hR hA F' (i + 1) (by omega)
    generalize (if i + 1 = sg L r then T2083 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r) else TopK.lp3 k d h hρ r q F F' L (i + 1)) = X at *
    have hT {e K : Nat} {X : Tree} (hK : K < 2 ^ 32) (hX : Free (eb h hρ r q) (mem0 k d) (Given k) R A [] (0 + 1024 * 0) 0 X) {j u : Nat} : Free (eb h hρ r q) (mem0 k d) (Given k) R A [] (0 + 1024 * 0) 0 (hT (win k (tb h hρ r q) + 1280) e j u K X) := by
      have := cb_lt (e := e) hK
      exact .inr (.inl ⟨atom_intoR h hρ (o := 528 + 4 * cb e K) (by omega) (by omega) (by omega) fun l hl => ⟨hA _ this l hl, by simp⟩, fun _ _ => hX⟩)
    have hv : ∀ n j, Free (eb h hρ r q) (mem0 k d) (Given k) R A [] (0 + 1024 * 0) 0 (v8T (win k (tb h hρ r q) + 1280) (win k (tb h hρ r q) + (1280 + (17024 + 32768 * i + 4 * q))) q (lm L r i) X n j) := by
      intro n
      induction n with
      | zero => exact fun _ => hX
      | succ n ih => exact fun j => Free.br' (fun _ => .inr (.inl ⟨trivial, fun u _ => .inr (.inl ⟨trivial, fun x _ => hT (ky_lt _) (Free.br' (fun _ => hT (ky_lt _) (ih _)) fun _ => ih _)⟩)⟩)) fun _ => hX
    exact hv 8 0

set_option maxRecDepth 100000 in
omit h hρ in
theorem T2083_arr {t : Thread k} {F L s n g : Nat} : ∃ K K', T2083 (t := t) F L s n g = .act (.arr 3735) K ∧ K [] = .act (.await 3736) K' := ⟨_, _, rfl, rfl⟩

/-- **The third phase**: each block counts its scores by their first ten bits. -/
theorem long3 {F L B n : Nat} {Fin : Mem → (Nat → Tree) → Prop} {M : Mem} {Ts : Nat → Tree} (hF : 4 ≤ F) (hr : r < 8) (hL : L = length k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hM : Stg k d ρ (blk h hρ r) L r M)
    (hT : ∀ q < 1024, Ts q = (T1804 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)).next [])
    (fin : ∀ M Ts, Cnt k d ρ (blk h hρ r) L r M → (∀ q < 1024, Ts q = T2083 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)) → Fin M Ts) :
    Fst h hρ r (B + 162) (n + 1) 2 Fin M Ts := by
  have h4 := sg_le (r := r) hL2.2
  have hn := ln_le (r := r) hL2.2
  have hp := (sg_pos hr hL2.1).1
  have hsg : sg L r = (ln L r + 16383) / 16384 := rfl
  let Te (q : Nat) : Tree := T2083 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)
  let P (q : Nat) (es : List Eff) (T : Tree) : Prop := (q < 1024 ∧ Vs (gh k d ρ (blk h hρ r) L r q) (vh (sg L r) (ln L r) q) es) ∧ T = Te q
  have hsw {o b : Nat} (h2 : sr (blk h hρ r) o ∈ wd (blk h hρ r) (528 + 4 * b)) (hb : b < 1024) (ho : o < 32 ∨ 17024 ≤ o) : False := by obtain ⟨_, _, e⟩ := wd_mem.1 h2; have := sr_inj e; omega
  have hlw {q j b : Nat} {l : Loc} (h1 : l ∈ lw (blk h hρ r) q j) (h2 : l ∈ wd (blk h hρ r) b) : False := by
    obtain ⟨_, _, rfl⟩ := lw_mem.1 h1; obtain ⟨_, _, e⟩ := wd_mem.1 h2; simp [sr] at e
  have hT' (q : Nat) (hq : q < 1024) : Ts q = TopK.lp3 k d h hρ r q F F L 0 := by
    rw [hT q hq]
    change br (AluOp.apply (.setp .eq 32 false) [sg L r, 0]) _ _ = _
    rw [a_eq, br_not (by omega)]; rfl
  refine .inr ⟨fun q l => ∃ j < 4, l ∈ lw (blk h hρ r) q j, fun l => ∃ b < 1024, l ∈ wd (blk h hρ r) (528 + 4 * b), [], 0, 0, _, .inl rfl, fun l hl => ?_, ⟨_, _, .inl ⟨rfl, rfl⟩, fun q hq => ?_⟩, ⟨_, _, fun _ _ => .id, .inl fun _ _ => trivial, fun w hw => Ww.lanes (P := P) (n := B + 161) (fun q hq => ?_) fun q es T hT => ?_⟩, fun es fin Ts' hP hf => ?_, fun es fin' Ts' hP hf => ?_⟩
  · have hl : ∃ b < 1024, l ∈ wd (blk h hρ r) (528 + 4 * b) := by simpa using hl
    obtain ⟨b, hb, hl⟩ := hl
    exact ⟨rdF_own h hρ hr (by obtain ⟨_, _, rfl⟩ := wd_mem.1 hl; exact ⟨_, _, _, rfl⟩), fun _ h2 => by omega, fun t _ ⟨j, _, h2⟩ => hlw h2 hl⟩
  · rw [hT' q hq]
    exact Free.lp3 h hρ hr hq hL2 (fun i hi l hl => ⟨i, hi, hl⟩) (fun b hb l hl => ⟨b, hb, hl⟩) F 0 hp
  · have hq1 : 32 * w + q < 1024 := by omega
    generalize 32 * w + q = q' at *
    rw [hT' q' hq1]
    obtain ⟨m, hm⟩ : ∃ m, sg L r = m + 1 := ⟨sg L r - 1, by omega⟩
    refine (Lw.long3 h hρ hr hq1 hL2 hM (fun l h1 h2 h3 => ⟨rdF_own h hρ hr h1, fun _ h2 => by omega, h2, by simp, fun t' ht' hne ⟨j, hj, h5⟩ => h3 t' ht' hne j hj h5⟩) (n0 := 0) m 0 [] [] F (by omega) (by omega) (fun x hx => by cases hx) Vs.nil rfl fun es hs => .stop ⟨⟨hq1, hs⟩, rfl⟩ ?_).mono (by omega)
    exact rfl
  · rw [hT.2]; exact rfl
  · replace hP := OnWarp.all (P := P) hP
    have hk {q : Nat} (hq : q < 1024) {x : Eff} (hx : x ∈ es q) := vs_kind h4 hn (hP q hq).1.2 hx
    have tg {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y : Eff} (hx : x ∈ es q) (hy : y ∈ es q') : (q ≠ q' → Together x y) ∧ Follow x y := by
      have pd {fp : Fp} {z : Eff} : Disj (Eff.pol fp).locs z.locs := fun l h1 => by cases h1
      have pd' {fp : Fp} {z : Eff} : Disj z.locs (Eff.pol fp).locs := fun l _ h1 => by cases h1
      rcases hk hq hx with ⟨i, hi, rfl | rfl⟩ | ⟨b, hb, _, rfl⟩ <;> rcases hk hq' hy with ⟨i', hi', rfl | rfl⟩ | ⟨b', hb', _, rfl⟩
      · exact ⟨fun _ => (disj_together pd).1, disj_follow pd⟩
      · exact ⟨fun _ => (disj_together pd).1, disj_follow pd⟩
      · exact ⟨fun _ => (disj_together pd).1, disj_follow pd⟩
      · exact ⟨fun _ => (disj_together pd').1, disj_follow pd'⟩
      · refine ⟨fun hne => .inl fun l h1 h2 => hne ?_, trivial⟩
        obtain ⟨_, _, rfl⟩ := lw_mem.1 h1; obtain ⟨_, _, e⟩ := lw_mem.1 h2
        simp only [Loc.byte.injEq, Option.some.injEq, Prod.mk.injEq] at e; exact e.2.1.2
      · have : Disj (Eff.put (lw (blk h hρ r) q i) 1).locs (Eff.tick (wd (blk h hρ r) (528 + 4 * b')) (.alu (.add 32)) 1 ‹_›).locs := fun l h1 h2 => hlw h1 h2
        exact ⟨fun _ => (disj_together this).1, disj_follow this⟩
      · exact ⟨fun _ => (disj_together pd').1, disj_follow pd'⟩
      · have : Disj (Eff.tick (wd (blk h hρ r) (528 + 4 * b)) (.alu (.add 32)) 1 ‹_›).locs (Eff.put (lw (blk h hρ r) q' i') 1).locs := fun l h1 h2 => hlw h2 h1
        exact ⟨fun _ => (disj_together this).1, disj_follow this⟩
      · by_cases he : b = b'
        · subst he; exact ⟨fun _ => .inl rfl, .inl rfl⟩
        · exact ⟨fun _ => .inr (wd_disj (by omega)), .inr (wd_disj (by omega))⟩
    have own {q : Nat} (hq : q < 1024) {x : Eff} (hx : x ∈ es q) : ∀ l ∈ x.locs, Shr (blk h hρ r) l := fun l hl => by
      rcases hk hq hx with ⟨i, hi, rfl | rfl⟩ | ⟨b, hb, _, rfl⟩
      · cases hl
      · obtain ⟨_, _, rfl⟩ := lw_mem.1 hl; exact ⟨_, _, _, rfl⟩
      · obtain ⟨_, _, rfl⟩ := wd_mem.1 hl; exact ⟨_, _, _, rfl⟩
    refine ⟨⟨fun q hq q' hq' hne x hx y hy => (tg hq hq' hx hy).1 hne, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => (tg hq hq hx hy).2⟩, fun l ⟨q, hq, x, hx, hl⟩ => own hq hx l hl, fun q hq fp v hx => ⟨fun l hl => ?_, fun _ h2 => by omega⟩, fun q hq _ _ _ hx => ?_, fun q hq _ _ hx => ?_, fun q hq _ _ hx => ?_⟩
    · rcases hk hq hx with ⟨i, hi, e | e⟩ | ⟨b, hb, _, e⟩ <;> cases e
      obtain ⟨j, hj, rfl⟩ := lw_mem.1 hl
      rw [hM.loc q hq i hi j hj]; trivial
    all_goals rcases hk hq hx with ⟨i, hi, e | e⟩ | ⟨b, hb, _, e⟩ <;> cases e
  · replace hP := OnWarp.all (P := P) hP
    have hk {q : Nat} (hq : q < 1024) {x : Eff} (hx : x ∈ es q) := vs_kind h4 hn (hP q hq).1.2 hx
    classical
    -- the stores and counts, apart from the waits
    let es' (q : Nat) : List Eff := (es q).filter np
    have hk' {q : Nat} (hq : q < 1024) {x : Eff} (hx : x ∈ es' q) : x ∈ es q ∧ ((∃ i < 4, x = .put (lw (blk h hρ r) q i) 1) ∨ ∃ b < 1024, ∃ v, x = .tick (wd (blk h hρ r) (528 + 4 * b)) (.alu (.add 32)) 1 v) := by
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hx
      refine ⟨h1, ?_⟩
      rcases hk hq h1 with ⟨i, hi, rfl | rfl⟩ | h3
      · cases h2
      · exact .inl ⟨i, hi, rfl⟩
      · exact .inr h3
    have ht (fp : Fp) (q : Nat) : ticksAt fp (es' q) = ticksAt fp (es q) := ticks_np fp _
    have hf' : Linear M es' fin' := fun fp v h1 h2 => by simpa only [ht] using hf fp v h1 h2
    have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y : Eff} (hx : x ∈ es' q) (hy : y ∈ es' q') : Agree x y := by
      rcases (hk' hq hx).2 with ⟨i, hi, rfl⟩ | ⟨b, hb, _, rfl⟩ <;> rcases (hk' hq' hy).2 with ⟨i', hi', rfl⟩ | ⟨b', hb', _, rfl⟩
      · by_cases he : q = q' ∧ i = i'
        · obtain ⟨rfl, rfl⟩ := he; exact .inr ⟨rfl, rfl⟩
        · refine .inl fun l h1 h2 => he ?_
          obtain ⟨_, _, rfl⟩ := lw_mem.1 h1; obtain ⟨_, _, e⟩ := lw_mem.1 h2
          simp only [Loc.byte.injEq, Option.some.injEq, Prod.mk.injEq] at e; exact ⟨e.2.1.2, by omega⟩
      · exact fun l h1 h2 => hlw h1 h2
      · exact fun l h1 h2 => hlw h2 h1
      · by_cases he : b = b'
        · subst he; exact .inl rfl
        · exact .inr (wd_disj (by omega))
    obtain ⟨M1, _, k2, k3, k5⟩ := settle (M := M) (es := es') fin' (fun q hq x hx => by
      rcases (hk' hq hx).2 with ⟨i, hi, rfl⟩ | ⟨b, hb, _, rfl⟩
      · exact lw_nodup
      · exact wd_nodup) (fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy) fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy
    -- a byte that a wait settles
    let Sg (l : Loc) : Prop := ∃ p < 8 * ((ln L r + 7) / 8), ∃ j < 2, l = sr (blk h hρ r) (17024 + 2 * p + j)
    have hS {l : Loc} (hl : Sg l) {q : Nat} (hq : q < 1024) {x : Eff} (hx : x ∈ es q) : l ∉ x.locs := fun h1 => by
      obtain ⟨p, _, j, _, rfl⟩ := hl
      rcases hk hq hx with ⟨i, hi, rfl | rfl⟩ | ⟨b, hb, _, rfl⟩
      · cases h1
      · obtain ⟨_, _, e⟩ := lw_mem.1 h1; simp [sr] at e
      · exact hsw h1 hb (by omega)
    have hb {p j : Nat} (hj : j < 2) : bt k d ρ L r (sr (blk h hρ r) (17024 + 2 * p + j)) = val k d ρ L (st L r + p) / 256 ^ j % 256 := by
      rw [bt_sr, ite_eq_left (by omega), show (17024 + 2 * p + j - 17024) / 2 = p by omega, show (17024 + 2 * p + j - 17024) % 2 = j by omega]
    have hin {q : Nat} {x : Eff} (hx : x ∈ es q) (hl : ∃ l, l ∈ x.locs) : x ∈ es' q := List.mem_filter.2 ⟨hx, by cases x <;> first | rfl | (obtain ⟨_, h⟩ := hl; cases h)⟩
    have hw' {l : Loc} (hl : ¬Wrote es' l) : ¬Wrote es l := fun ⟨q, hq, x, hx, h1⟩ => hl ⟨q, hq, x, hin hx ⟨l, h1⟩, h1⟩
    let M3 : Mem := fun l => if Sg l then .num (bt k d ρ L r l) else M1 l
    have hM3 {l : Loc} (hl : Sg l) : M3 l = .num (bt k d ρ L r l) := ite_eq_left hl
    have hM1 {l : Loc} (hl : ¬Sg l) : M3 l = M1 l := ite_eq_right hl
    refine ⟨M3, fun l => ?_, .inl ⟨.inr ⟨3735, fun q hq => by rw [(hP q hq).2]; exact T2083_arr⟩, fin M3 Ts' ⟨fun l hl => ?_, fun l hl hl2 => ?_, fun p hp j hj => ?_, fun b hb => ?_⟩ fun q hq => (hP q hq).2⟩⟩
    · by_cases hl : Sg l
      · rw [hM3 hl]
        obtain ⟨p, hp1, j, hj, rfl⟩ := id hl
        rw [hb hj]
        have hn' : ¬Wrote es (sr (blk h hρ r) (17024 + 2 * p + j)) := fun ⟨q, hq, x, hx, h1⟩ => hS hl hq hx h1
        rcases hM.score p hp1 j hj with e | e
        · rw [← e]; exact .same hn'
        · refine .got (t := 0) hn' e (by omega) ?_
          obtain ⟨y, _, e⟩ := (hP 0 (by omega)).1.2
          rw [e]
          refine List.mem_flatMap.2 ⟨65536 + p / 16384, vh_mem.2 ⟨p / 16384, by omega, .inl rfl⟩, ?_⟩
          unfold gh; rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]; exact .head _
      · rw [hM1 hl]
        by_cases hw : Wrote es' l
        · obtain ⟨q, hq, x, hx, h1⟩ := hw
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h1
          rcases (hk' hq hx).2 with ⟨i', hi', rfl⟩ | ⟨b, hb', v, rfl⟩
          · rw [k3 q hq _ _ hx i l hi]
            refine .put ⟨q, hq, _, (hk' hq hx).1, h1⟩ fun q' hq' y hy h2 => ?_
            have hy := hin hy ⟨l, h2⟩
            rcases (hk' hq' hy).2 with ⟨i2, hi2, rfl⟩ | ⟨b, hb', v, rfl⟩
            · rcases ag hq hq' hx hy with h3 | ⟨h3, _⟩
              · exact (h3 l h1 h2).elim
              · exact ⟨_, _, i, rfl, h3 ▸ hi, rfl⟩
            · exact (hlw h1 h2).elim
          · rw [k5 q hq _ _ _ _ hx i l hi]
            refine .tick ⟨q, hq, _, (hk' hq hx).1, h1⟩ hi fun q' hq' y hy h2 => ?_
            have hy := hin hy ⟨l, h2⟩
            rcases (hk' hq' hy).2 with ⟨i2, hi2, rfl⟩ | ⟨b', hb2, v, rfl⟩
            · exact (hlw h2 h1).elim
            · rcases ag hq hq' hx hy with h3 | h3
              · exact ⟨_, _, _, by rw [h3]⟩
              · exact (h3 l h1 h2).elim
        · rw [k2 l hw]; exact .same (hw' hw)
    · have h1 : ¬Sg l := fun ⟨p, _, j, _, e⟩ => not_given h (ρ := ρ) (.inl ⟨_, _, _, e⟩) hl
      rw [hM1 h1, k2 l fun ⟨q, hq, x, hx, h2⟩ => ?_, hM.given l hl]
      rcases (hk' hq hx).2 with ⟨i, hi, rfl⟩ | ⟨b, hb, _, rfl⟩
      · obtain ⟨_, _, rfl⟩ := lw_mem.1 h2; exact not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩) hl
      · obtain ⟨_, _, rfl⟩ := wd_mem.1 h2; exact not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩) hl
    · by_cases h1 : Sg l
      · rw [hM3 h1]; trivial
      rw [hM1 h1]
      by_cases hw : Wrote es' l
      · obtain ⟨q, hq, x, hx, h1⟩ := hw
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h1
        rcases (hk' hq hx).2 with ⟨i', hi', rfl⟩ | ⟨b, hb', v, rfl⟩
        · rw [k3 q hq _ _ hx i l hi]; trivial
        · rw [k5 q hq _ _ _ _ hx i l hi]; trivial
      · rw [k2 l hw]
        refine hM.plain l hl (fun hD => ?_) hl2
        obtain ⟨_, i, hi, hD⟩ := hD
        rw [blk_row h hρ r, blk_rk h hρ hr, ← hL] at hi hD
        have hlm : lm L r i = min (ln L r - 16384 * i) 16384 := rfl
        rcases hD with hD | hD
        · obtain ⟨j, hj, rfl⟩ := mbp_mem.1 hD; exact hl2 _ (by omega) rfl
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hD
          have := List.mem_range.1 hj
          exact h1 ⟨16384 * i + j / 2, by omega, j % 2, by omega, by congr 1; omega⟩
    · rw [hM3 ⟨p, hp, j, hj, rfl⟩, hb hj]
    · have hns {j : Nat} (hj : j < 4) : ¬Sg (sr (blk h hρ r) (528 + 4 * b + j)) := fun ⟨p, _, j', _, e⟩ => by have := sr_inj e; omega
      have := settled_ones (M' := M1) (n := fun q => ((vh (sg L r) (ln L r) q).filter fun p => p < 65536 ∧ kb k d ρ L r p = b).length) hf' (hM.hist b hb) (fun q hq => ?_) (by rw [num_vh h4 (by omega)]; have := num_le (ln L r) fun p => kb k d ρ L r p = b; omega) (fun q hq x hx => ?_) k2 k5
      · rw [num_vh h4 (by omega), Nat.zero_add] at this
        intro j hj; rw [hM1 (hns hj)]; exact this j hj
      · rw [ht]; obtain ⟨y, _, e⟩ := (hP q hq).1.2; rw [e]; exact ticks_gh
      · rcases (hk' hq hx).2 with ⟨i, hi, rfl⟩ | ⟨b', hb', v, rfl⟩
        · exact .inr fun l h1 h2 => hlw h2 h1
        · by_cases he : b' = b
          · subst he; exact .inl ⟨_, _, _, rfl⟩
          · exact .inr (wd_disj (by omega))
end
end Lachesis.TopK
#print axioms Lachesis.TopK.long3
