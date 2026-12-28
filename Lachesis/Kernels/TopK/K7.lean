import Kernels.TopK.K6

/-! # A block's last step -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {M : Mem} {r q : Nat}
include h hρ

omit [Behind] in
theorem st_v {R : Loc → Prop} {a sz x : Nat} {nm : String} (hv : ∀ {al c o : Nat}, o < sz → 4 % al = 0 → o % al = 0 → shLoc al c (a + o) = some (.byte nm (some (c, none)) o)) (ha : a + sz ≤ 1280) (h2 : 4 ≤ sz) (hR : ∀ l ∈ wv (blk h hρ r) nm 0, R l) :
    (Act.st (.sp .shared) 4 (win k (tb h hρ r q) + a) [x]).into (eb h hρ r q) R := fun fps he fp hf l hl => by
  replace he : (eb h hρ r q).elems (.sp .shared) 4 1 (win k (tb h hρ r q) + (a + 0)) = some fps := he
  rw [elems_v h hρ hv ha (by omega) (by omega)] at he
  cases he; rw [List.mem_singleton.1 hf] at hl; exact hR l hl

omit [Behind] in
theorem Free.pfR {M1 : Mem} {I1 R A : Loc → Prop} {x : Fp} {B r0 ro : Nat} {X : Tree} (hR : ∀ l, l ∈ wv (blk h hρ r) nmQ 0 ∨ l ∈ wv (blk h hρ r) nmT 0 → R l) (hX : Free (eb h hρ r q) M1 I1 R A x B r0 X) :
    ∀ n j L H, Free (eb h hρ r q) M1 I1 R A x B r0 (TopK.pfR (win k (tb h hρ r q)) ro X n j L H)
  | 0, _, _, _ => hX
  | 1, j, L, H => by
    unfold TopK.pfR
    refine .inr (.inl ⟨trivial, fun a _ => ?_⟩)
    have hY : ∀ v, Free (eb h hρ r q) M1 I1 R A x B r0 (.act (.ld (.sp .shared) 2 1 (win k (tb h hρ r q) + 1052)) fun b => .act (.st (.sp .shared) 4 (win k (tb h hρ r q) + 1060) [(AluOp.add 32).apply [b.getD 0 0, v]]) fun _ => X) := fun v =>
      .inr (.inl ⟨trivial, fun _ _ => .inr (.inl ⟨st_v h hρ (fun h1 h2 h3 => shLoc_T h1 h2 h3) (by omega) (by omega) fun l hl => hR l (.inr hl), fun _ _ => hX⟩)⟩)
    exact Free.br' (fun _ => .inr (.inl ⟨st_v h hρ (fun h1 h2 h3 => shLoc_Q h1 h2 h3) (by omega) (by omega) fun l hl => hR l (.inl hl), fun _ _ => hY _⟩)) fun _ => hY _
  | n + 2, j, L, H => by
    unfold TopK.pfR
    refine .inr (.inl ⟨trivial, fun a _ => ?_⟩)
    exact Free.br' (fun _ => .inr (.inl ⟨st_v h hρ (fun h1 h2 h3 => shLoc_Q h1 h2 h3) (by omega) (by omega) fun l hl => hR l (.inl hl), fun _ _ => Free.pfR hR hX (n + 1) _ _ _⟩)) fun _ => Free.pfR hR hX (n + 1) _ _ _
omit [Behind] in
theorem Free.pfN {M1 : Mem} {I1 R A : Loc → Prop} {x : Fp} {B r0 ro : Nat} {X : Tree} (hR : ∀ l, l ∈ wv (blk h hρ r) nmQ 0 ∨ l ∈ wv (blk h hρ r) nmT 0 → R l) (hX : Free (eb h hρ r q) M1 I1 R A x B r0 X) :
    Free (eb h hρ r q) M1 I1 R A x B r0 (TopK.pfN (win k (tb h hρ r q)) ro X) := by
  unfold TopK.pfN
  have s1 {v : Nat} {Y : Tree} (hY : Free (eb h hρ r q) M1 I1 R A x B r0 Y) : Free (eb h hρ r q) M1 I1 R A x B r0 (.act (.st (.sp .shared) 4 (win k (tb h hρ r q) + 1056) [v]) fun _ => Y) :=
    .inr (.inl ⟨st_v h hρ (fun h1 h2 h3 => shLoc_Q h1 h2 h3) (by omega) (by omega) fun l hl => hR l (.inl hl), fun _ _ => hY⟩)
  have hP : Free (eb h hρ r q) M1 I1 R A x B r0 (.act (.ld (.sp .shared) 4 1 (win k (tb h hρ r q) + (1024 + 4 * 0))) fun a =>
      br ((AluOp.setp Cmp.ne 32 false).apply [ro, 1]) (.act (.st (.sp .shared) 4 (win k (tb h hρ r q) + 1056) [a.getD 0 0]) fun _ => TopK.pfR (win k (tb h hρ r q)) ro X 6 1 ((AluOp.and 32).apply [a.getD 0 0, 65535]) ((AluOp.shr 32 false).apply [a.getD 0 0, 16]))
        (TopK.pfR (win k (tb h hρ r q)) ro X 6 1 ((AluOp.and 32).apply [a.getD 0 0, 65535]) ((AluOp.shr 32 false).apply [a.getD 0 0, 16]))) :=
    .inr (.inl ⟨trivial, fun a _ => Free.br' (fun _ => s1 (Free.pfR h hρ hR hX _ _ _ _)) fun _ => Free.pfR h hρ hR hX _ _ _ _⟩)
  exact Free.br' (fun _ => s1 hP) fun _ => hP

omit h hρ in
/-- Where block `r` stores of the output in an ending: its part of those above the pivot, and of those at it. -/
def Own5 (k : KLaunch) (ρ : Nat) (na te : Nat → Nat) (r : Nat) (l : Loc) : Prop := (∃ i < na r, pre na r + i < 2048 ∧ l ∈ outw k ρ (pre na r + i)) ∨ ∃ i < te r, pre na 8 + pre te r + i < 2048 ∧ l ∈ outw k ρ (pre na 8 + pre te r + i)

/-- What a block has written when the row is over: from its place on the indices of the scores above the pivot, and from its place among the ties on as many of them as there is room for. -/
def Out5 (k : KLaunch) (ρ : Nat) (na te : Nat → Nat) (rm s r : Nat) (I J : Nat → Nat) (M : Mem) : Prop :=
  (∀ i < na r, M.Has (outw k ρ (pre na r + i)) (I i + s)) ∧ ∀ i < te r, pre te r + i < rm → pre na 8 + rm = 2048 → M.Has (outw k ρ (pre na 8 + pre te r + i)) (J i + s)

omit [Behind] in
/-- **A block's last step.** -/
theorem Cta.ending {na te : Nat → Nat} {rm s F B N b sb : Nat} {I J : Nat → Nat} {Ts Bt : Nat → Tree} {Md : Nat → Nat → Nat → Nat → Tree} (hF : 2 ≤ F) (hr : r < 8) (hrm : rm ≤ 2048) (htot : pre na 8 ≤ 2047) (hte : ∀ j < 8, te j ≤ 2048)
    (hc : ∀ j < 8, HoldsV M (blk h hρ r) nmK (4 * j) (na j + 65536 * te j))
    (hI : ∀ i < na r, Holds4 M (blk h hρ r) (148096 + 4 * i) (I i) ∧ I i + s < 2 ^ 32) (hJ : ∀ i < te r, Holds4 M (blk h hρ r) (528 + 4 * i) (J i) ∧ J i + s < 2 ^ 32)
    {rdU O D : Loc → Prop} {first : Bool} (hO : ∀ l, O l → (M l).plain) (hD : ∀ l, first = true → b ≤ 1 → ¬D l) (hD2 : ∀ l, first = true → b + 1 ≤ 1 → ¬D l) (hOw : ∀ l, l ∈ wv (blk h hρ r) nmQ 0 ∨ l ∈ wv (blk h hρ r) nmT 0 ∨ Own5 k ρ na te r l → O l)
    (hrd : ∀ l, (∃ nm o, l ∈ wv (blk h hρ r) nm o) ∨ (∃ o, 32 ≤ o ∧ l ∈ wd (blk h hρ r) o) → rdU l)
    (hT : ∀ q < 1024, Ts q = br ((AluOp.setp Cmp.ne 32 false).apply [q, 0]) (TopK.pfN (win k (tb h hρ r q)) (v0 k (tb h hρ r q)) (Bt q)) (Bt q)) (hB : ∀ q, ∃ K, Bt q = .act (.bar sb) K)
    (hBn : ∀ q < 1024, (Bt q).next [] = .act (.ld (.sp .shared) 4 1 (win k (tb h hρ r q) + 1056)) fun a => .act (.ld (.sp .shared) 4 1 (win k (tb h hρ r q) + 1060)) fun a1 =>
      TopK.emN F (obase k (tb h hρ r q)) s (na r) q (win k (tb h hρ r q) + (1280 + (148096 + 4 * q))) ((AluOp.and 32).apply [a.getD 0 0, 65535]) (Md q (a.getD 0 0) (a1.getD 0 0)) (TopK.tyN F (obase k (tb h hρ r q)) s rm q (win k (tb h hρ r q) + (1280 + (528 + 4 * q))) (te r) ((AluOp.shr 32 false).apply [a.getD 0 0, 16]) (a1.getD 0 0) .done))
    (hMd : ∀ q < 1024, q < na r → ∀ a a1 i, Md q a a1 i = TopK.tyN F (obase k (tb h hρ r q)) s rm q (win k (tb h hρ r q) + (1280 + (528 + 4 * q))) (te r) ((AluOp.shr 32 false).apply [a, 16]) a1 .done)
    (hW : ∀ q < 1024, Whole (eb h hρ r q) (Rg k (tb h hρ r q)) ((Bt q).next [])) (hG : ∀ q a a1 i, GlobD (Md q a a1 i)) :
    Cta (eb h hρ r) (mem0 k d) (Given k) rdU O D first (B + 26) (fun M' Ts' => (∀ q < 1024, Ts' q = .done) ∧ Out5 k ρ na te rm s r I J M') (N + 2) b M Ts := by
  have hv0 {q : Nat} : v0 k (tb h hρ r q) = r := blk_rk h hρ hr
  have nn := namesK
  simp only [List.nodup_cons, List.mem_cons, not_or] at nn
  have hna1 : ∀ j < 8, na j ≤ 2047 := fun j hj => by have h1 : pre na (j + 1) = pre na j + na j := pre_succ; have := pre_mono (f := na) (show j + 1 ≤ 8 by omega); omega
  have hPr : pre na r + na r ≤ pre na 8 := by have h1 : pre na (r + 1) = pre na r + na r := pre_succ; have := pre_mono (f := na) (show r + 1 ≤ 8 by omega); omega
  have hTr : pre te r ≤ 16384 := by have := pre_le (f := te) (c := 2048) (n := r) fun j hj => hte j (by omega); have : r * 2048 ≤ 8 * 2048 := Nat.mul_le_mul_right _ (by omega); omega
  have hbr {q : Nat} : (Bt q).rests ∧ (Bt q).halts := by obtain ⟨K, e⟩ := hB q; rw [e]; exact ⟨rfl, rfl⟩
  have dj {nm nm' : String} (hne : nm ≠ nm') {o o' : Nat} : Disj (wv (blk h hρ r) nm o) (wv (blk h hρ r) nm' o') := fun l h1 h2 => by
    obtain ⟨_, _, rfl⟩ := wv_mem.1 h1; obtain ⟨_, _, e⟩ := wv_mem.1 h2
    simp only [Loc.byte.injEq] at e; exact hne e.1
  let S : Nat := pre (fun j => na j + 65536 * te j) r
  have hS : S = pre na r + 65536 * pre te r := pre_pack r
  let lg (q : Nat) : List Eff := if q = 0 then [.put (wv (blk h hρ r) nmQ 0) S, .put (wv (blk h hρ r) nmT 0) (pre na 8)] else []
  have mem {q : Nat} {e : Eff} (he : e ∈ lg q) : q = 0 ∧ (e = .put (wv (blk h hρ r) nmQ 0) S ∨ e = .put (wv (blk h hρ r) nmT 0) (pre na 8)) := by
    simp only [lg] at he; split at he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he; exact ⟨‹_›, he⟩
    · cases he
  have hne0 {q : Nat} (hq : q < 1024) : (AluOp.setp Cmp.ne 32 false).apply [q, 0] = ind (¬q = 0) := by rw [a_ne]; exact ind_iff (by omega)
  refine Cta.fixed (Z := Bt) (lg := lg) (B := B + 25) (fun q l => q = 0 ∧ (l ∈ wv (blk h hρ r) nmQ 0 ∨ l ∈ wv (blk h hρ r) nmT 0)) hO hD (fun q hq x hx => ?_) (fun q hq q' hq' x hx y hy => ?_) (fun q _ => hbr.2) (fun q hq => ?_) (fun q hq => ?_) fun M' hpl hs hput Ts' hT' => .inr ⟨⟨sb, fun q hq => by rw [hT' q hq]; exact hB q⟩, fun Ts'' hT'' => ?_⟩
  · obtain ⟨_, rfl | rfl⟩ := mem hx
    · exact ⟨_, _, rfl, wv_nodup, fun l hl => hOw l (.inl hl)⟩
    · exact ⟨_, _, rfl, wv_nodup, fun l hl => hOw l (.inr (.inl hl))⟩
  · obtain ⟨_, rfl | rfl⟩ := mem hx <;> obtain ⟨_, rfl | rfl⟩ := mem hy
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl (dj nn.2.1.1)
    · exact .inl (dj (Ne.symm nn.2.1.1))
    · exact .inr ⟨rfl, rfl⟩
  · rw [hT q hq, hne0 hq]
    have hX : Free (eb h hρ r q) (mem0 k d) (Given k) (fun l => q = 0 ∧ (l ∈ wv (blk h hρ r) nmQ 0 ∨ l ∈ wv (blk h hρ r) nmT 0)) (fun _ => False) [] (0 + 1024 * 0) 0 (Bt q) := by obtain ⟨K, e⟩ := hB q; rw [e]; exact .inl rfl
    exact Free.br' (fun hc => Free.pfN h hρ (fun l hl => ⟨not_not.1 (ind_eq.1 hc), hl⟩) hX) fun _ => hX
  · rw [hT q hq, hne0 hq]
    refine Lw.br' (fun hz => ?_) fun hz => ?_
    · have h0 := not_not.1 (ind_eq.1 hz)
      rw [hv0]
      refine (Lw.pfN h hρ (n := B + 1) (na := na) (te := te) hr (fun j hj => by have := hna1 j hj; omega) hte hc (fun j hj l hl => ⟨hrd l (.inl ⟨_, _, hl⟩), hD l, id, by simp, fun t' _ hne h' => ?_⟩) (.stop ⟨?_, rfl⟩ hbr.1)).mono (by omega)
      · rcases h'.2 with h' | h'
        · exact dj nn.1.1 l hl h'
        · exact dj nn.1.2.1 l hl h'
      · simp only [lg]; rw [ite_eq_left h0]
    · have h0 := ind_ne.1 hz
      exact .stop ⟨by simp only [lg]; rw [ite_eq_right h0], rfl⟩ hbr.1
  -- the stores
  have hsame {l : Loc} (h1 : l ∉ wv (blk h hρ r) nmQ 0) (h2 : l ∉ wv (blk h hρ r) nmT 0) : M' l = M l := hs l fun q hq x hx hl => by
    obtain ⟨_, rfl | rfl⟩ := mem hx
    · exact h1 hl
    · exact h2 hl
  have keep {o v : Nat} (hv : Holds4 M (blk h hρ r) o v) : Holds4 M' (blk h hρ r) o v := fun j hj => by
    rw [hsame (fun hl => ?_) fun hl => ?_]
    · exact hv j hj
    · obtain ⟨_, _, e⟩ := wv_mem.1 hl; simp only [sr, Loc.byte.injEq] at e; exact nn.2.1.2.2.2.2.2.2.2.1 e.1.symm
    · obtain ⟨_, _, e⟩ := wv_mem.1 hl; simp only [sr, Loc.byte.injEq] at e; exact nn.2.2.1.2.2.2.2.2.2.1 e.1.symm
  have hQ : HoldsV M' (blk h hρ r) nmQ 0 S := fun j hj => hput 0 (by omega) (wv (blk h hρ r) nmQ 0) _ (by simp [lg]) j _ (by simp [wv, hj])
  have hV : HoldsV M' (blk h hρ r) nmT 0 (pre na 8) := fun j hj => hput 0 (by omega) (wv (blk h hρ r) nmT 0) _ (by simp [lg]) j _ (by simp [wv, hj])
  let lim : Nat := min (te r) (rm - pre te r)
  let l2 (q : Nat) : List Eff := cgL k ρ (na r) (pre na r) s I q ++ cgL k ρ lim (pre na 8 + pre te r) s J q
  have mem2 {q : Nat} {e : Eff} (he : e ∈ l2 q) : (∃ i < na r, pre na r + i < 2048 ∧ e = .put (outw k ρ (pre na r + i)) (I i + s)) ∨ ∃ i < te r, pre na 8 + pre te r + i < 2048 ∧ e = .put (outw k ρ (pre na 8 + pre te r + i)) (J i + s) := by
    rcases List.mem_append.1 he with he | he
    · exact .inl (cgL_mem he)
    · obtain ⟨i, hi, g⟩ := cgL_mem he; exact .inr ⟨i, by simp only [lim] at hi; omega, g⟩
  refine Cta.fixed (Z := fun _ => .done) (lg := l2) (B := B + 25) (fun _ => Mine k ρ) hpl hD2 (fun q hq x hx => ?_) (fun q hq q' hq' x hx y hy => ?_) (fun _ _ => trivial) (fun q hq => ?_) (fun q hq => ?_) fun M2 _ _ hput2 Ts2 hT2 => .inl ⟨.inl hT2, hT2, fun i hi => ?_, fun i hi h2 h3 => ?_⟩
  rotate_left 4
  · exact hput2 (i % 1024) (by omega) _ _ (List.mem_append_left _ (mem_cgL hi (by have := hna1 r hr; omega) (by omega)))
  · rw [Nat.add_assoc]
    exact hput2 (i % 1024) (by omega) _ _ (List.mem_append_right _ (by have := hte r hr; have := mem_cgL (k := k) (ρ := ρ) (A := lim) (pa := pre na 8 + pre te r) (s := s) (I := J) (i := i) (by simp only [lim]; omega) (by omega) (by omega); rwa [Nat.add_assoc] at this))
  · rcases mem2 hx with ⟨i, hi, h2, rfl⟩ | ⟨i, hi, h2, rfl⟩
    · exact ⟨_, _, rfl, outw_nodup h hρ h2, fun l hl => hOw l (.inr (.inr (.inl ⟨i, hi, h2, hl⟩)))⟩
    · exact ⟨_, _, rfl, outw_nodup h hρ h2, fun l hl => hOw l (.inr (.inr (.inr ⟨i, hi, h2, hl⟩)))⟩
  · have oo {a b u v : Nat} (ha : a < 2048) (hb : b < 2048) (hv : a = b → u = v) : Agree (.put (outw k ρ a) u) (.put (outw k ρ b) v) := by
      by_cases e : a = b
      · exact .inr ⟨by rw [e], hv e⟩
      · exact .inl (outw_disj h hρ ha hb e)
    rcases mem2 hx with ⟨i, hi, h2, rfl⟩ | ⟨i, hi, h2, rfl⟩ <;> rcases mem2 hy with ⟨i', hi', h2', rfl⟩ | ⟨i', hi', h2', rfl⟩
    · exact oo h2 h2' fun e => by rw [show i = i' by omega]
    · exact oo h2 h2' fun e => by omega
    · exact oo h2 h2' fun e => by omega
    · exact oo h2 h2' fun e => by rw [show i = i' by omega]
  · rw [hT'' q hq, hT' q hq]
    refine Whole.glob h (blk_row h hρ r) (hW q hq) (GlobD.glob ?_)
    rw [hBn q hq]
    exact ⟨trivial, fun a => ⟨trivial, fun a1 => gd_em (hG q _ _) (gd_ty trivial)⟩⟩
  · rw [hT'' q hq, hT' q hq, hBn q hq]
    have hr2 {l : Loc} (hl : (∃ nm o, l ∈ wv (blk h hρ r) nm o) ∨ (∃ o, 32 ≤ o ∧ l ∈ wd (blk h hρ r) o)) : rdU l ∧ (first = true → b + 1 ≤ 1 → ¬D l) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ q → ¬Mine k ρ l :=
      ⟨hrd l hl, hD2 l, id, by simp, fun _ _ _ => hl.elim (fun ⟨_, _, h1⟩ => mine_offV h hρ h1) fun ⟨_, _, h1⟩ => mine_off h hρ h1⟩
    refine Lw.ldV h hρ (n := B + 24) (a := 1056) (o := 0) (x := S) (fun h1 h2 h3 => shLoc_Q h1 h2 h3) (by omega) (by omega) (by omega) ⟨hQ, by omega⟩ (fun l hl => ⟨hr2 (.inl ⟨_, _, hl⟩), by simp⟩) ?_
    refine Lw.ldV h hρ (n := B + 23) (a := 1060) (o := 0) (x := pre na 8) (fun h1 h2 h3 => shLoc_T h1 h2 h3) (by omega) (by omega) (by omega) ⟨hV, by omega⟩ (fun l hl => ⟨hr2 (.inl ⟨_, _, hl⟩), by simp⟩) ?_
    have elo : (AluOp.and 32).apply [S, 65535] = pre na r := by rw [a_and, show 65535 = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    have ehi : (AluOp.shr 32 false).apply [S, 16] = pre te r := by rw [a_shr, show Nat.min (16 % 2 ^ 32) 32 = 16 from rfl, Nat.shiftRight_eq_div_pow]; omega
    simp only [List.getD_cons_zero, elo, ehi]
    refine (Lw.emN h hρ (n := 6) (I := I) hF hr hq (hna1 r hr) (by omega) (fun hq2 i => ?_) (fun i hi => ⟨keep (hI i hi).1, (hI i hi).2⟩) (fun i hi l hl => hr2 (.inr ⟨_, by omega, hl⟩)) ?_).mono (by omega)
    · rw [hMd q hq hq2, ehi]
    · refine Lw.tyN h hρ (n := 0) (J := J) hF hr hq hrm (by have := hte r hr; omega) (by omega) (by omega) (fun i hi => ⟨keep (hJ i (by omega)).1, (hJ i (by omega)).2⟩) (fun i hi l hl => hr2 (.inr ⟨_, by omega, hl⟩)) (fun y hy l hl => ?_) (.stop ⟨rfl, rfl⟩ trivial)
      obtain ⟨i, hi, h2, rfl⟩ := cgL_mem hy; exact outw_mine h hρ h2 l hl
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.Cta.ending
