import Kernels.TopK.K4

/-! # The endings' phases: the counts sent round, their sums, the stores -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {r q n : Nat} {es : List Eff}
include h hρ

/-- One word of a shared variable of block `R`, from any block of the cluster. -/
theorem elems_cvG {a sz R o : Nat} {nm : String} (hv : ∀ {al c o : Nat}, o < sz → 4 % al = 0 → o % al = 0 → shLoc al c (a + o) = some (.byte nm (some (c, none)) o)) (ha : a + sz ≤ 1280) (hR : R < 8) (h2 : o + 4 ≤ sz) (h4 : o % 4 = 0) :
    (eb h hρ r q).elems .cluster 4 1 (R * 2 ^ 24 + (a + o)) = some [wv (blk h hρ R) nm o] := by
  have loc {al o' : Nat} (h6 : o' < sz) (h7 : 4 % al = 0) (h8 : o' % al = 0) : (eb h hρ r q).locate .cluster al (R * 2 ^ 24 + (a + o')) = some (.byte nm (some (blk h hρ R, none)) o') := by
    have g1 : (R * 2 ^ 24 + (a + o')) / W24 = R := by change _ / 2 ^ 24 = _; omega
    have g2 : (R * 2 ^ 24 + (a + o')) % W24 = a + o' := by change _ % 2 ^ 24 = _; omega
    rw [h.locate_clu, g1, g2, ite_eq_left hR, hv h6 h7 h8, show rw_ k (tb h hρ r q).1 = ρ from blk_row h hρ r]
    have : ctaOf k ρ R = blk h hρ R := by change _ = ctaOf k ρ (R % 8); rw [Nat.mod_eq_of_lt hR]
    rw [this]
  unfold Env.elems
  rw [loc (by omega) rfl (by omega)]
  have e : ∀ j ∈ List.range 4, (eb h hρ r q).locate .cluster 1 (R * 2 ^ 24 + (a + o) + 0 * 4 + j) = some (.byte nm (some (blk h hρ R, none)) (o + j)) := fun j hj => by
    have := List.mem_range.1 hj
    rw [show R * 2 ^ 24 + (a + o) + 0 * 4 + j = R * 2 ^ 24 + (a + (o + j)) by omega]; exact loc (by omega) (Nat.mod_one _) (Nat.mod_one _)
  simp only [Option.isSome_some, guard, Option.pure_def, ite_true, Option.bind_eq_bind, Option.bind_some, show List.range 1 = [0] from rfl, List.mapM_cons, List.mapM_nil, mapM_some e]
  rfl

/-- The lower half of a word of a variable. -/
theorem Lw.ldVh {a o sz x : Nat} {nm : String} {K : List Nat → Tree} (hv : ∀ {al c o : Nat}, o < sz → 4 % al = 0 → o % al = 0 → shLoc al c (a + o) = some (.byte nm (some (c, none)) o)) (ha : a + sz ≤ 1280) (h2 : o + 4 ≤ sz) (h4 : o % 4 = 0)
    (hx : HoldsV M (blk h hρ r) nm o x) (hr : ∀ l ∈ wv (blk h hρ r) nm o, rd q l ∧ ∀ y ∈ es, l ∉ y.locs) (hK : Lw (eb h hρ r) M rd q Q n es (K [x % 65536])) : Lw (eb h hρ r) M rd q Q (n + 1) es (.act (.ld (.sp .shared) 2 1 (win k (tb h hρ r q) + (a + o))) K) := by
  have loc {al o' : Nat} (h6 : o' < sz) (h7 : 4 % al = 0) (h8 : o' % al = 0) : (eb h hρ r q).locate (.sp .shared) al (win k (tb h hρ r q) + (a + o')) = some (.byte nm (some (blk h hρ r, none)) o') := by
    obtain ⟨g1, g2⟩ := win_div (tb h hρ r q) (a := a + o') (by change _ < 2 ^ 24; omega)
    rw [h.locate_sh, g1, g2, ite_eq_left rfl, hv h6 h7 h8]; rfl
  have he : (eb h hρ r q).elems (.sp .shared) 2 1 (win k (tb h hρ r q) + (a + o)) = some [(List.range 2).map fun j => .byte nm (some (blk h hρ r, none)) (o + j)] := by
    unfold Env.elems
    rw [loc (by omega) rfl (by omega)]
    have e : ∀ j ∈ List.range 2, (eb h hρ r q).locate (.sp .shared) 1 (win k (tb h hρ r q) + (a + o) + 0 * 2 + j) = some (.byte nm (some (blk h hρ r, none)) (o + j)) := fun j hj => by
      have := List.mem_range.1 hj
      rw [show win k (tb h hρ r q) + (a + o) + 0 * 2 + j = win k (tb h hρ r q) + (a + (o + j)) by omega]; exact loc (by omega) (Nat.mod_one _) (Nat.mod_one _)
    simp only [Option.isSome_some, guard, Option.pure_def, ite_true, Option.bind_eq_bind, Option.bind_some, show List.range 1 = [0] from rfl, List.mapM_cons, List.mapM_nil, mapM_some e]
  have hw : M.word (polled es) ((List.range 2).map fun j => .byte nm (some (blk h hρ r, none)) (o + j)) = some (x % 65536) := by
    unfold Mem.word
    rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, hx 0 (by decide), hx 1 (by decide), Cell.get]
    simp <;> omega
  refine .ld he (vs := [x % 65536]) (by simp [hw]) (fun fp hf l hl => ?_) hK
  rw [List.mem_singleton.1 hf] at hl
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
  exact hr _ (wv_mem.2 ⟨j, by have := List.mem_range.1 hj; omega, rfl⟩)

/-- **The send**: the first eight threads store the block's two counts in every block. -/
theorem Cta.send {na ne rm s B N b : Nat} {X : Nat → Nat → Nat → Tree} {Ts : Nat → Tree} (hr : r < 8) (hna : na ≤ 2047) (hne : ne < 2 ^ 32) (hrm : rm ≤ 2048) (h1 : Holds4 M (blk h hρ r) 128 na) (h2 : Holds4 M (blk h hρ r) 256 ne)
    {rdU O D : Loc → Prop} {first : Bool} {Fin : Mem → (Nat → Tree) → Prop} (hO : ∀ l, O l → (M l).plain) (hD : ∀ l, first = true → b ≤ 1 → ¬D l) (hOw : ∀ R < 8, ∀ l ∈ wv (blk h hρ R) nmK (4 * r), O l) (hrd : ∀ o, 32 ≤ o → rdU (sr (blk h hρ r) o))
    (hX : ∀ q a b, ∃ K K', X q a b = .act (.arr s) K ∧ K [] = .act (.await (s + 1)) K') (hT : ∀ q < 1024, Ts q = snN (win k (tb h hρ r q)) q (v0 k (tb h hρ r q)) rm (X q))
    (fin : ∀ M' Ts', (∀ l, O l → (M' l).plain) → (∀ l, (∀ R < 8, l ∉ wv (blk h hρ R) nmK (4 * r)) → M' l = M l) → (∀ R < 8, HoldsV M' (blk h hρ R) nmK (4 * r) (na + 65536 * min ne rm)) → (∀ q < 1024, Ts' q = X q na (min ne rm)) → Fin M' Ts') :
    Cta (eb h hρ r) (mem0 k d) (Given k) rdU O D first (B + 6) Fin (N + 1) b M Ts := by
  have hw {q : Nat} : win k (tb h hρ r q) = r * 2 ^ 24 := win_r h hρ hr
  have hv0 {q : Nat} : v0 k (tb h hρ r q) = r := blk_rk h hρ hr
  let lg (q : Nat) : List Eff := if q < 8 then [.put (wv (blk h hρ q) nmK (4 * r)) (na + 65536 * min ne rm)] else []
  have mem {q : Nat} {e : Eff} (he : e ∈ lg q) : q < 8 ∧ e = .put (wv (blk h hρ q) nmK (4 * r)) (na + 65536 * min ne rm) := by
    simp only [lg] at he; split at he
    · exact ⟨‹_›, List.mem_singleton.1 he⟩
    · cases he
  have hmp {q : Nat} (hq8 : q < 8) : (eb h hρ r q).mapa (win k (tb h hρ r q) + 1024) q = some (q * 2 ^ 24 + 1024) := by
    rw [h.mapa, hw]
    have g1 : (r * 2 ^ 24 + 1024) / W24 = r := by change _ / 2 ^ 24 = _; omega
    have g2 : (r * 2 ^ 24 + 1024) % W24 = 1024 := by change _ % 2 ^ 24 = _; omega
    rw [g1, g2, ite_eq_left ⟨hr, hq8⟩]
  have had {q : Nat} (hq8 : q < 8) : dis 32 ((AluOp.add 32).apply [q * 2 ^ 24 + 1024, (AluOp.shl 32).apply [v0 k (tb h hρ r q), 2]]) 0 = q * 2 ^ 24 + (1024 + 4 * r) := by
    rw [hv0, a_shl, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl, a_add]; exact (dis0 (by omega)).trans (by omega)
  have hval : (AluOp.or 32).apply [(AluOp.shl 32).apply [min ne rm, 16], na] = na + 65536 * min ne rm := by
    rw [a_shl, show Nat.min (16 % 2 ^ 32) 32 = 16 from rfl, a_or, Nat.mod_eq_of_lt (show min ne rm * 2 ^ 16 < 2 ^ 32 by omega), or_add (by omega)]; omega
  have hmin : (AluOp.min 32 false).apply [ne, rm] = min ne rm := minU hne (by omega)
  have hbr {q : Nat} (hq : q < 1024) : (AluOp.setp Cmp.gt 32 false).apply [q, 7] = ind (7 < q) := by rw [a_gtu]; exact ind_iff (by omega)
  have hXr {q a b : Nat} : (X q a b).rests ∧ (X q a b).halts := by obtain ⟨K, _, e, _⟩ := hX q a b; rw [e]; exact ⟨rfl, rfl⟩
  have hd {q : Nat} {l : Loc} (hl : ∃ o, l ∈ wd (blk h hρ r) o) (hl' : l ∈ wv (blk h hρ q) nmK (4 * r)) : False := by
    obtain ⟨_, hl⟩ := hl
    obtain ⟨_, _, rfl⟩ := wd_mem.1 hl; obtain ⟨_, _, e⟩ := wv_mem.1 hl'
    simp only [sr, Loc.byte.injEq] at e
    have := namesK; simp only [List.nodup_cons, List.mem_cons, not_or] at this; exact this.1.2.2.2.2.2.2.2.2.1 e.1.symm
  refine Cta.fixed (Z := fun q => X q na (min ne rm)) (lg := lg) (B := B + 5) (fun q l => q < 8 ∧ l ∈ wv (blk h hρ q) nmK (4 * r)) hO hD (fun q hq x hx => ?_) (fun q hq q' hq' x hx y hy => ?_) (fun q _ => hXr.2) (fun q hq => ?_) (fun q hq => ?_) fun M' hpl hs hput Ts' hT' => .inl ⟨.inr ⟨s, fun q hq => ?_⟩, fin M' Ts' hpl (fun l hl => hs l fun q hq x hx hl' => ?_) (fun R hR j hj => ?_) hT'⟩
  · obtain ⟨h8, rfl⟩ := mem hx; exact ⟨_, _, rfl, wv_nodup, fun l hl => hOw q h8 l hl⟩
  · obtain ⟨g1, rfl⟩ := mem hx; obtain ⟨g2, rfl⟩ := mem hy
    by_cases he : q = q'
    · subst he; exact .inr ⟨rfl, rfl⟩
    · refine .inl fun l h3 h5 => he ?_
      obtain ⟨_, _, rfl⟩ := wv_mem.1 h3; obtain ⟨_, _, e⟩ := wv_mem.1 h5
      simp only [Loc.byte.injEq, Option.some.injEq, Prod.mk.injEq] at e; exact blk_inj h hρ g1 g2 e.2.1.1
  · rw [hT q hq]
    unfold snN
    rw [hbr hq]
    refine .inr (.inl ⟨trivial, fun a _ => .inr (.inl ⟨trivial, fun a1 _ => Free.br' (fun hc => ?_) fun _ => ?_⟩)⟩)
    · have hc := ind_eq.1 hc
      refine .inr (.inl ⟨trivial, fun as ha => ?_⟩)
      have := ha.2 _ (hmp (by omega)); subst this
      beta_reduce
      rw [List.getD_cons_zero, had (by omega)]
      refine .inr (.inl ⟨fun fps he fp hf l hl => ?_, fun _ _ => ?_⟩)
      · replace he : (eb h hρ r q).elems .cluster 4 1 _ = some fps := he
        rw [elems_cvG h hρ (fun h1 h2 h3 => shLoc_K h1 h2 h3) (by omega) (by omega) (by omega) (by omega)] at he
        cases he; rw [List.mem_singleton.1 hf] at hl; exact ⟨by omega, hl⟩
      · obtain ⟨K, _, e, _⟩ := hX q (a.getD 0 0) ((AluOp.min 32 false).apply [a1.getD 0 0, rm]); rw [e]; exact .inl rfl
    · obtain ⟨K, _, e, _⟩ := hX q (a.getD 0 0) ((AluOp.min 32 false).apply [a1.getD 0 0, rm]); rw [e]; exact .inl rfl
  · rw [hT q hq]
    unfold snN
    have hr1 {o : Nat} (ho : 32 ≤ o) {l : Loc} (hl : l ∈ wd (blk h hρ r) o) : (rdU l ∧ (first = true → b ≤ 1 → ¬D l) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ q → ¬(t' < 8 ∧ l ∈ wv (blk h hρ t') nmK (4 * r))) ∧ ∀ y ∈ ([] : List Eff), l ∉ y.locs := by
      refine ⟨⟨?_, hD l, id, by simp, fun t' _ _ h' => hd ⟨_, hl⟩ h'.2⟩, by simp⟩
      obtain ⟨j, _, rfl⟩ := wd_mem.1 hl; exact hrd _ (by omega)
    refine Lw.ldR h hρ (n := B + 4) (o := 128) (m := 1) (x := fun _ => na) (by omega) (by omega) (by omega) (by omega) (fun i hi => by rw [Nat.lt_one_iff.1 hi]; exact ⟨h1, by omega⟩) (fun i hi l hl => hr1 (by omega) hl) ?_
    refine Lw.ldR h hρ (n := B + 3) (o := 256) (m := 1) (x := fun _ => ne) (by omega) (by omega) (by omega) (by omega) (fun i hi => by rw [Nat.lt_one_iff.1 hi]; exact ⟨h2, by omega⟩) (fun i hi l hl => hr1 (by omega) hl) ?_
    simp only [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero, hmin, hbr hq]
    refine Lw.br' (fun hc => ?_) fun hc => ?_
    · have hc := ind_eq.1 hc
      refine .mapa (n := B + 2) (hmp (by omega)) ?_
      rw [List.getD_cons_zero, had (by omega), hval]
      refine .st (n := B + 1) (fps := [wv (blk h hρ q) nmK (4 * r)]) (elems_cvG h hρ (fun h1 h2 h3 => shLoc_K h1 h2 h3) (by omega) (by omega) (by omega) (by omega)) (List.pairwise_singleton _ _) (.stop ⟨?_, rfl⟩ hXr.1)
      simp only [lg]; rw [ite_eq_left (by omega)]
      simp [Nat.mod_eq_of_lt (show na + 65536 * min ne rm < 4294967296 by omega)]
    · have hc := ind_ne.1 hc
      exact .stop ⟨by simp only [lg]; rw [ite_eq_right (by omega)], rfl⟩ hXr.1
  · rw [hT' q hq]; exact hX q na (min ne rm)
  · obtain ⟨g1, rfl⟩ := mem hx; exact hl q g1 hl'
  · exact hput R (by omega) (wv (blk h hρ R) nmK (4 * r)) _ (by simp only [lg]; rw [ite_eq_left hR]; exact .head _) j _ (by simp [wv, hj])
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.Cta.send
