import Kernels.TopK.R10

/-! # The listed way's step where every list is whole: the back lists gone over, the counts sent round -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {M : Mem} {r : Nat}
include h hρ

set_option maxRecDepth 100000 in
/-- **The blocks agree**: thread 0 takes the `and` of the eight flags; all being set, the counters are cleared for the back list. -/
theorem Cta.whole {F n g B N b : Nat} {cf : Nat → LsP} {Ts : Nat → Tree} (hr : r < 8) (hf : ∀ j < 8, HoldsV M (blk h hρ r) nmR (4 * j) 1)
    {rdU O D : Loc → Prop} {first : Bool} {Fin : Mem → (Nat → Tree) → Prop} (hO : ∀ l, O l → (M l).plain) (hD : ∀ l, first = true → b ≤ 1 → ¬D l) (hD1 : ∀ l, first = true → b + 1 ≤ 1 → ¬D l) (hOw : ∀ l, l ∈ wv (blk h hρ r) nmO 0 ∨ l ∈ wd (blk h hρ r) 128 ∨ l ∈ wd (blk h hρ r) 256 → O l) (hrd : ∀ nm o, nm = nmR ∨ nm = nmO → ∀ l ∈ wv (blk h hρ r) nm o, rdU l)
    (hT : ∀ q < 1024, Ts q = ((ls0 (tb h hρ r q) F n g (cf q)).next []).next [])
    (next : ∀ M' Ts', (∀ l, O l → (M' l).plain) → (∀ l, l ∉ wv (blk h hρ r) nmO 0 → l ∉ wd (blk h hρ r) 128 → l ∉ wd (blk h hρ r) 256 → M' l = M l) → Holds4 M' (blk h hρ r) 128 0 → Holds4 M' (blk h hρ r) 256 0 →
      (∀ q < 1024, Ts' q = (ls2 (tb h hρ r q) F (cf q)).next []) → Cta (eb h hρ r) (mem0 k d) (Given k) rdU O D first (B + 11) Fin N (b + 2) M' Ts') :
    Cta (eb h hρ r) (mem0 k d) (Given k) rdU O D first (B + 11) Fin (N + 2) b M Ts := by
  have dv {nm : String} (hn : nm ≠ srVar.name) {o o' : Nat} : Disj (wv (blk h hρ r) nm o) (wd (blk h hρ r) o') := fun l h1 h2 => by
    obtain ⟨_, _, rfl⟩ := wv_mem.1 h1; obtain ⟨_, _, e⟩ := wd_mem.1 h2; simp only [sr, Loc.byte.injEq] at e; exact hn e.1
  have dRO {o : Nat} : Disj (wv (blk h hρ r) nmR o) (wv (blk h hρ r) nmO 0) := fun l h1 h2 => by
    obtain ⟨_, _, rfl⟩ := wv_mem.1 h1; obtain ⟨_, _, e⟩ := wv_mem.1 h2; simp only [Loc.byte.injEq] at e; exact nmR_ne.2.1 e.1
  have hne0 {q : Nat} (hq : q < 1024) : (AluOp.setp Cmp.ne 32 false).apply [q, 0] = ind (¬q = 0) := by rw [a_ne]; exact ind_iff (by omega)
  let Z (q : Nat) : Tree := ls1 (tb h hρ r q) F n g (cf q)
  have hZ {q : Nat} : ∃ K, Z q = .act (.bar 7923) K := ls1_bar _ _ _ _
  have hZr {q : Nat} : (Z q).rests ∧ (Z q).halts := by obtain ⟨K, e⟩ := hZ (q := q); rw [e]; exact ⟨rfl, rfl⟩
  have hZf {q : Nat} {R A : Loc → Prop} : Free (eb h hρ r q) (mem0 k d) (Given k) R A [] (0 + 1024 * 0) 0 (Z q) := by obtain ⟨K, e⟩ := hZ (q := q); rw [e]; exact .inl rfl
  let lg (q : Nat) : List Eff := if q = 0 then [.put (wv (blk h hρ r) nmO 0) 1] else []
  have mem {q : Nat} {e : Eff} (he : e ∈ lg q) : q = 0 ∧ e = .put (wv (blk h hρ r) nmO 0) 1 := by
    simp only [lg] at he; split at he
    · exact ⟨‹_›, List.mem_singleton.1 he⟩
    · cases he
  refine Cta.fixed (Z := Z) (lg := lg) (B := B + 10) (fun q l => q = 0 ∧ l ∈ wv (blk h hρ r) nmO 0) hO hD (fun q hq x hx => ?_) (fun q hq q' hq' x hx y hy => ?_) (fun q _ => hZr.2) (fun q hq => ?_) (fun q hq => ?_) fun M1 hO1 hs1 hput1 Ts1 hT1 => .inr ⟨⟨7923, fun q hq => by rw [hT1 q hq]; exact hZ⟩, fun Ts2 hT2 => ?_⟩
  · obtain ⟨_, rfl⟩ := mem hx; exact ⟨_, _, rfl, wv_nodup, fun l hl => hOw l (.inl hl)⟩
  · obtain ⟨_, rfl⟩ := mem hx; obtain ⟨_, rfl⟩ := mem hy; exact .inr ⟨rfl, rfl⟩
  · rw [hT q hq, ls0_next, show v2 k (tb h hρ r q) = q from th_val h hq, hne0 hq]
    refine Free.br' (fun hc => ?_) fun _ => hZf
    unfold an8
    refine Free.ldA fun _ => Free.ldA fun _ => Free.ldA fun _ => Free.ldA fun _ => Free.ldA fun _ => Free.ldA fun _ => Free.ldA fun _ => Free.ldA fun _ => Free.st' ?_ fun _ => hZf
    exact st_v h hρ (fun h1 h2 h3 => shLoc_O h1 h2 h3) (by omega) (by omega) fun l hl => ⟨not_not.1 (ind_eq.1 hc), hl⟩
  · rw [hT q hq, ls0_next, show v2 k (tb h hρ r q) = q from th_val h hq, hne0 hq]
    refine Lw.br' (fun hc => ?_) fun hc => ?_
    · have h0 := not_not.1 (ind_eq.1 hc)
      have hv (j : Nat) (hj : j < 8) : HoldsV M (blk h hρ r) nmR (4 * j) 1 ∧ 1 < 2 ^ 32 := ⟨hf j hj, by decide⟩
      have hr1 (o : Nat) (l : Loc) (hl : l ∈ wv (blk h hρ r) nmR o) : (rdU l ∧ (first = true → b ≤ 1 → ¬D l) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ q → ¬(t' = 0 ∧ l ∈ wv (blk h hρ r) nmO 0)) ∧ ∀ y ∈ ([] : List Eff), l ∉ y.locs :=
        ⟨⟨hrd _ _ (.inl rfl) l hl, hD l, id, by simp, fun _ _ _ h' => dRO l hl h'.2⟩, by simp⟩
      unfold an8
      refine Lw.ldV h hρ (n := B + 9) (a := 1064) (o := 4 * 0) (x := 1) (fun h1 h2 h3 => shLoc_R h1 h2 h3) (by omega) (by omega) (by omega) (hv 0 (by omega)) (hr1 _) ?_
      refine Lw.ldV h hρ (n := B + 8) (a := 1064) (o := 4 * 1) (x := 1) (fun h1 h2 h3 => shLoc_R h1 h2 h3) (by omega) (by omega) (by omega) (hv 1 (by omega)) (hr1 _) ?_
      refine Lw.ldV h hρ (n := B + 7) (a := 1064) (o := 4 * 2) (x := 1) (fun h1 h2 h3 => shLoc_R h1 h2 h3) (by omega) (by omega) (by omega) (hv 2 (by omega)) (hr1 _) ?_
      refine Lw.ldV h hρ (n := B + 6) (a := 1064) (o := 4 * 3) (x := 1) (fun h1 h2 h3 => shLoc_R h1 h2 h3) (by omega) (by omega) (by omega) (hv 3 (by omega)) (hr1 _) ?_
      refine Lw.ldV h hρ (n := B + 5) (a := 1064) (o := 4 * 4) (x := 1) (fun h1 h2 h3 => shLoc_R h1 h2 h3) (by omega) (by omega) (by omega) (hv 4 (by omega)) (hr1 _) ?_
      refine Lw.ldV h hρ (n := B + 4) (a := 1064) (o := 4 * 5) (x := 1) (fun h1 h2 h3 => shLoc_R h1 h2 h3) (by omega) (by omega) (by omega) (hv 5 (by omega)) (hr1 _) ?_
      refine Lw.ldV h hρ (n := B + 3) (a := 1064) (o := 4 * 6) (x := 1) (fun h1 h2 h3 => shLoc_R h1 h2 h3) (by omega) (by omega) (by omega) (hv 6 (by omega)) (hr1 _) ?_
      refine Lw.ldV h hρ (n := B + 2) (a := 1064) (o := 4 * 7) (x := 1) (fun h1 h2 h3 => shLoc_R h1 h2 h3) (by omega) (by omega) (by omega) (hv 7 (by omega)) (hr1 _) ?_
      simp only [List.getD_cons_zero, show AluOp.apply (.and 32) [1, 1] = 1 by decide]
      refine Lw.stV h hρ (n := B + 1) (a := 1096) (o := 0) (x := 1) (fun h1 h2 h3 => shLoc_O h1 h2 h3) (by omega) (by omega) (by omega) (by decide) (.stop ⟨?_, rfl⟩ hZr.1)
      simp only [lg]; rw [ite_eq_left h0]; rfl
    · exact .stop ⟨by simp only [lg]; rw [ite_eq_right (ind_ne.1 hc)], rfl⟩ hZr.1
  have hok : HoldsV M1 (blk h hρ r) nmO 0 1 := fun j hj => hput1 0 (by omega) (wv (blk h hρ r) nmO 0) 1 (by simp [lg]) j _ (by simp [wv, hj])
  -- the counters
  let Z2 (q : Nat) : Tree := ls2 (tb h hρ r q) F (cf q)
  have hY {q : Nat} : ∃ K, Z2 q = .act (.bar 7931) K := ls2_bar _ _
  have hYr {q : Nat} : (Z2 q).rests ∧ (Z2 q).halts := by obtain ⟨K, e⟩ := hY (q := q); rw [e]; exact ⟨rfl, rfl⟩
  have h12 {l : Loc} {o : Nat} (ho : o = 128 ∨ o = 256) (hl : l ∈ wd (blk h hρ r) o) : l ∈ wd (blk h hρ r) 128 ∨ l ∈ wd (blk h hρ r) 256 := by rcases ho with rfl | rfl <;> simp [hl]
  refine Cta.fixed (Z := Z2) (lg := z2 (blk h hρ r)) (B := B + 10) (fun q l => q = 0 ∧ (l ∈ wd (blk h hρ r) 128 ∨ l ∈ wd (blk h hρ r) 256)) hO1 hD1 (fun q hq x hx => ?_) (fun q hq q' hq' x hx y hy => ?_) (fun q _ => hYr.2) (fun q hq => ?_) (fun q hq => ?_) fun M2 hO2 hs2 hput2 Ts3 hT3 => .inr ⟨⟨7931, fun q hq => by rw [hT3 q hq]; exact hY⟩, fun Ts4 hT4 => ?_⟩
  · obtain ⟨_, o, ho, rfl⟩ := z2_mem hx; exact ⟨_, _, rfl, wd_nodup, fun l hl => hOw l (.inr (h12 ho hl))⟩
  · obtain ⟨_, o, ho, rfl⟩ := z2_mem hx; obtain ⟨_, o', ho', rfl⟩ := z2_mem hy
    by_cases e : o = o'
    · rw [e]; exact .inr ⟨rfl, rfl⟩
    · exact .inl (wd_disj (by omega))
  · rw [hT2 q hq, hT1 q hq, ls1_next, show v2 k (tb h hρ r q) = q from th_val h hq]
    refine Free.ldA fun a => Free.br' (fun _ => ?_) fun _ => ?_
    · refine Free.cl2 h hρ hq (fun h0 l hl => ⟨h0, hl⟩) ?_
      obtain ⟨K, e⟩ := hY (q := q); change Free _ _ _ _ _ _ _ _ (Z2 q); rw [e]; exact .inl rfl
    · rw [T15295_z, show v2 k (tb h hρ r q) = q from th_val h hq]
      refine Free.cl2 h hρ hq (fun h0 l hl => ⟨h0, hl⟩) ?_
      obtain ⟨K, e⟩ := T15299_bar (t := tb h hρ r q) (F := F) (s := (cf q).s) (n := n) (rm := (cf q).rm) (g := g) (pv := (cf q).pv); rw [e]; exact .inl rfl
  · rw [hT2 q hq, hT1 q hq, ls1_next, show v2 k (tb h hρ r q) = q from th_val h hq]
    refine Lw.ldV h hρ (n := B + 9) (a := 1096) (o := 0) (x := 1) (fun h1 h2 h3 => shLoc_O h1 h2 h3) (by omega) (by omega) (by omega) ⟨hok, by decide⟩ (fun l hl => ⟨⟨hrd _ _ (.inr rfl) l hl, hD1 l, id, by simp, fun _ _ _ h' => h'.2.elim (dv nmO_sr l hl) (dv nmO_sr l hl)⟩, by simp⟩) ?_
    beta_reduce
    rw [List.getD_cons_zero, br_zero (by decide)]
    exact (Lw.cl2 h hρ (n := 0) hq (.stop ⟨rfl, rfl⟩ hYr.1)).mono (by omega)
  refine next M2 Ts4 hO2 (fun l g1 g2 g3 => ?_) (fun j hj => hput2 0 (by omega) (wd (blk h hρ r) 128) 0 (by simp [z2]) j _ (by simp [wd, hj])) (fun j hj => hput2 0 (by omega) (wd (blk h hρ r) 256) 0 (by simp [z2]) j _ (by simp [wd, hj])) fun q hq => by rw [hT4 q hq, hT3 q hq]
  rw [hs2 l fun q _ x hx hl => ?_, hs1 l fun q _ x hx hl => ?_]
  · obtain ⟨_, rfl⟩ := mem hx; exact g1 hl
  · obtain ⟨_, o, rfl | rfl, rfl⟩ := z2_mem hx
    · exact g2 hl
    · exact g3 hl

/-- **The send**, the front list's count added to the back list's. -/
theorem Cta.sendL {F A na ne rm B N b : Nat} {cf : Nat → LsP} {Ts : Nat → Tree} (hr : r < 8) (hna : na + A ≤ 4096) (hne : ne < 2 ^ 32) (hrm : rm ≤ 2048) (h1 : Holds4 M (blk h hρ r) 128 na) (h2 : Holds4 M (blk h hρ r) 256 ne) (hcf : ∀ q < 1024, (cf q).A = A ∧ (cf q).rm = rm)
    {rdU O D : Loc → Prop} {first : Bool} {Fin : Mem → (Nat → Tree) → Prop} (hO : ∀ l, O l → (M l).plain) (hD : ∀ l, first = true → b ≤ 1 → ¬D l) (hOw : ∀ R < 8, ∀ l ∈ wv (blk h hρ R) nmK (4 * r), O l) (hrd : ∀ o, 32 ≤ o → rdU (sr (blk h hρ r) o))
    (hT : ∀ q < 1024, Ts q = (ls3 (tb h hρ r q) F (cf q)).next [])
    (fin : ∀ M' Ts', (∀ l, O l → (M' l).plain) → (∀ l, (∀ R < 8, l ∉ wv (blk h hρ R) nmK (4 * r)) → M' l = M l) → (∀ R < 8, HoldsV M' (blk h hρ R) nmK (4 * r) (na + A + 65536 * min ne rm)) → (∀ q < 1024, Ts' q = ls4 (tb h hρ r q) F (cf q)) → Fin M' Ts') :
    Cta (eb h hρ r) (mem0 k d) (Given k) rdU O D first (B + 6) Fin (N + 1) b M Ts := by
  have hw {q : Nat} : win k (tb h hρ r q) = r * 2 ^ 24 := win_r h hρ hr
  have hv0 {q : Nat} : v0 k (tb h hρ r q) = r := blk_rk h hρ hr
  let V : Nat := na + A + 65536 * min ne rm
  let lg (q : Nat) : List Eff := if q < 8 then [.put (wv (blk h hρ q) nmK (4 * r)) V] else []
  have mem {q : Nat} {e : Eff} (he : e ∈ lg q) : q < 8 ∧ e = .put (wv (blk h hρ q) nmK (4 * r)) V := by
    simp only [lg] at he; split at he
    · exact ⟨‹_›, List.mem_singleton.1 he⟩
    · cases he
  have hmp {q : Nat} (hq8 : q < 8) : (eb h hρ r q).mapa (win k (tb h hρ r q) + 1024) q = some (q * 2 ^ 24 + 1024) := by
    rw [h.mapa, hw]
    have g1 : (r * 2 ^ 24 + 1024) / W24 = r := by change _ / 2 ^ 24 = _; omega
    have g2 : (r * 2 ^ 24 + 1024) % W24 = 1024 := by change _ % 2 ^ 24 = _; omega
    rw [g1, g2, ite_eq_left ⟨hr, hq8⟩]
  have had {q : Nat} (hq8 : q < 8) : dis 32 ((AluOp.add 32).apply [q * 2 ^ 24 + 1024, (AluOp.shl 32).apply [r, 2]]) 0 = q * 2 ^ 24 + (1024 + 4 * r) := by
    rw [a_shl, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl, a_add]; exact (dis0 (by omega)).trans (by omega)
  have hval : (AluOp.or 32).apply [(AluOp.shl 32).apply [(AluOp.min 32 false).apply [ne, rm], 16], (AluOp.add 32).apply [na, A]] = V := by
    rw [show (AluOp.min 32 false).apply [ne, rm] = min ne rm from minU hne (by omega), a_shl, show Nat.min (16 % 2 ^ 32) 32 = 16 from rfl, a_add, a_or, Nat.mod_eq_of_lt (show min ne rm * 2 ^ 16 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show na + A < 2 ^ 32 by omega), or_add (by omega)]; omega
  have hV : V < 2 ^ 32 := by simp only [V]; omega
  have hbr {q : Nat} (hq : q < 1024) : (AluOp.setp Cmp.gt 32 false).apply [q, 7] = ind (7 < q) := by rw [a_gtu]; exact ind_iff (by omega)
  let Z (q : Nat) : Tree := ls4 (tb h hρ r q) F (cf q)
  have hZ {q : Nat} : ∃ K K', Z q = .act (.arr 8068) K ∧ K [] = .act (.await (8068 + 1)) K' := ls4_arr _ _
  have hZr {q : Nat} : (Z q).rests ∧ (Z q).halts := by obtain ⟨K, _, e, _⟩ := hZ (q := q); rw [e]; exact ⟨rfl, rfl⟩
  have hd {q o : Nat} {l : Loc} (hl : l ∈ wd (blk h hρ r) o) (hl' : l ∈ wv (blk h hρ q) nmK (4 * r)) : False := by
    obtain ⟨_, _, rfl⟩ := wd_mem.1 hl; obtain ⟨_, _, e⟩ := wv_mem.1 hl'
    simp only [sr, Loc.byte.injEq] at e; exact nmR_ne.2.2.1 e.1.symm
  refine Cta.fixed (Z := Z) (lg := lg) (B := B + 5) (fun q l => q < 8 ∧ l ∈ wv (blk h hρ q) nmK (4 * r)) hO hD (fun q hq x hx => ?_) (fun q hq q' hq' x hx y hy => ?_) (fun q _ => hZr.2) (fun q hq => ?_) (fun q hq => ?_) fun M' hpl hs hput Ts' hT' => .inl ⟨.inr ⟨8068, fun q hq => by rw [hT' q hq]; exact hZ⟩, fin M' Ts' hpl (fun l hl => hs l fun q hq x hx hl' => ?_) (fun R hR j hj => ?_) hT'⟩
  · obtain ⟨h8, rfl⟩ := mem hx; exact ⟨_, _, rfl, wv_nodup, fun l hl => hOw q h8 l hl⟩
  · obtain ⟨g1, rfl⟩ := mem hx; obtain ⟨g2, rfl⟩ := mem hy
    by_cases he : q = q'
    · subst he; exact .inr ⟨rfl, rfl⟩
    · refine .inl fun l h3 h5 => he ?_
      obtain ⟨_, _, rfl⟩ := wv_mem.1 h3; obtain ⟨_, _, e⟩ := wv_mem.1 h5
      simp only [Loc.byte.injEq, Option.some.injEq, Prod.mk.injEq] at e; exact blk_inj h hρ g1 g2 e.2.1.1
  · have hz : Free (eb h hρ r q) (mem0 k d) (Given k) (fun l => q < 8 ∧ l ∈ wv (blk h hρ q) nmK (4 * r)) (fun _ => False) [] (0 + 1024 * 0) 0 (Z q) := by obtain ⟨K, _, e, _⟩ := hZ (q := q); rw [e]; exact .inl rfl
    rw [hT q hq, ls3_next, show v2 k (tb h hρ r q) = q from th_val h hq]
    unfold snL
    rw [hbr hq]
    refine Free.br' (fun hc => ?_) fun _ => hz
    have hc := ind_eq.1 hc
    refine Free.ldA fun a => Free.ldA fun a1 => .inr (.inl ⟨trivial, fun as ha => ?_⟩)
    have := ha.2 _ (hmp (by omega)); subst this
    beta_reduce
    rw [List.getD_cons_zero, hv0, had (by omega)]
    refine Free.st' (fun fps he fp hf l hl => ?_) fun _ => hz
    replace he : (eb h hρ r q).elems .cluster 4 1 _ = some fps := he
    rw [elems_cvG h hρ (fun h1 h2 h3 => shLoc_K h1 h2 h3) (by omega) (by omega) (by omega) (by omega)] at he
    cases he; rw [List.mem_singleton.1 hf] at hl; exact ⟨by omega, hl⟩
  · obtain ⟨c1, c2⟩ := hcf q hq
    have hr1 {o : Nat} (ho : 32 ≤ o) {l : Loc} (hl : l ∈ wd (blk h hρ r) o) : (rdU l ∧ (first = true → b ≤ 1 → ¬D l) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ q → ¬(t' < 8 ∧ l ∈ wv (blk h hρ t') nmK (4 * r))) ∧ ∀ y ∈ ([] : List Eff), l ∉ y.locs := by
      refine ⟨⟨?_, hD l, id, by simp, fun t' _ _ h' => hd hl h'.2⟩, by simp⟩
      obtain ⟨j, _, rfl⟩ := wd_mem.1 hl; exact hrd _ (by omega)
    rw [hT q hq, ls3_next, show v2 k (tb h hρ r q) = q from th_val h hq]
    unfold snL
    rw [hbr hq, c1, c2]
    refine Lw.br' (fun hc => ?_) fun hc => ?_
    · have hc := ind_eq.1 hc
      refine Lw.ldR h hρ (n := B + 4) (o := 128) (m := 1) (x := fun _ => na) (by omega) (by omega) (by omega) (by omega) (fun i hi => by rw [Nat.lt_one_iff.1 hi]; exact ⟨h1, by omega⟩) (fun i hi l hl => hr1 (by omega) hl) ?_
      refine Lw.ldR h hρ (n := B + 3) (o := 256) (m := 1) (x := fun _ => ne) (by omega) (by omega) (by omega) (by omega) (fun i hi => by rw [Nat.lt_one_iff.1 hi]; exact ⟨h2, by omega⟩) (fun i hi l hl => hr1 (by omega) hl) ?_
      refine .mapa (n := B + 2) (hmp (by omega)) ?_
      simp only [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero, hval, hv0]
      rw [had (by omega)]
      refine .st (n := B + 1) (fps := [wv (blk h hρ q) nmK (4 * r)]) (elems_cvG h hρ (fun h1 h2 h3 => shLoc_K h1 h2 h3) (by omega) (by omega) (by omega) (by omega)) (List.pairwise_singleton _ _) (.stop ⟨?_, rfl⟩ hZr.1)
      simp only [lg]; rw [ite_eq_left (by omega)]
      simp only [List.nil_append, show ([V] : List Nat).length = 1 from rfl, show List.range 1 = [0] from rfl]
      simp [Nat.mod_eq_of_lt (show V < 4294967296 from hV)]
    · exact .stop ⟨by simp only [lg]; rw [ite_eq_right (by have := ind_ne.1 hc; omega)], rfl⟩ hZr.1
  · obtain ⟨h8, rfl⟩ := mem hx; exact hl q h8 hl'
  · exact hput R (by omega) (wv (blk h hρ R) nmK (4 * r)) V (by simp only [lg]; rw [ite_eq_left hR]; simp) j _ (by simp [wv, hj])
end

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

/-- **The step in which all lists are whole**: each block goes over its back list, and sends how many it has above the pivot and at it. -/
theorem counts_row {F L N B n lo pv rm : Nat} {M : Mem} {Ts : Nat → Nat → Tree} {G : Nat → Nat → Option (List Nat)} (hF : 2 ≤ F) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hpv : lo ≤ pv ∧ pv ≤ lo + 2047) (hpv2 : pv < 2 ^ 32) (hrm : rm ≤ 2048) (hfull : ∀ r < 8, aN k d ρ L lo r + eN k d ρ L lo r ≤ 2048)
    (hM : Grp k d h hρ L M) (hf : ∀ r < 8, ∀ j < 8, HoldsV M (blk h hρ r) nmR (4 * j) 1) (hB : ∀ r < 8, ∃ I J, Bk k d (blk h hρ r) ρ L lo r I J M)
    (hst : ∀ r < 8, ∀ q < 1024, Stay (eb h hρ r q) (mem0 k d) (Given k) (fun l => Shr (blk h hρ r) l ∨ Y6 k d h hρ r l) (G (q / 32)) [] (Ts r q))
    (hT : ∀ r < 8, ∀ q < 1024, Ts r q = ((ls0 (tb h hρ r q) F (ln L r) (sg L r) ⟨st L r, obase k (tb h hρ r q), sbase k ρ, rm, eN k d ρ L lo r, aN k d ρ L lo r, pv⟩).next []).next [])
    (next : ∀ M' Ts', Grp k d h hρ L M' → (∀ r < 8, ∀ j < 8, HoldsV M' (blk h hρ r) nmK (4 * j) (nA k d ρ L pv j + 65536 * tE k d ρ L pv rm j)) → (∀ r < 8, ∃ I J, Bk k d (blk h hρ r) ρ L lo r I J M') →
      (∀ r < 8, ∀ q < 1024, Ts' r q = ((ls4 (tb h hρ r q) F ⟨st L r, obase k (tb h hρ r q), sbase k ρ, rm, eN k d ρ L lo r, aN k d ρ L lo r, pv⟩).next []).next []) → Row h hρ (N + 4) (B + 11) false n M' Ts') :
    Row h hρ (N + 4) (B + 11) false (n + 1) M Ts := by
  let cf (r q : Nat) : LsP := ⟨st L r, obase k (tb h hρ r q), sbase k ρ, rm, eN k d ρ L lo r, aN k d ρ L lo r, pv⟩
  refine on_row h hρ nmR_ne.2.2.1 nmR_ne.2.2.2.1 (fun r M' T' => (∀ o v, 528 ≤ o → Holds4 M (blk h hρ r) o v → Holds4 M' (blk h hρ r) o v) ∧ (∀ o, 528 ≤ o → M' (sr (blk h hρ r) o) = M (sr (blk h hρ r) o)) ∧ (∀ R < 8, HoldsV M' (blk h hρ R) nmK (4 * r) (nA k d ρ L pv r + 65536 * tE k d ρ L pv rm r)) ∧
      ∀ q < 1024, T' q = ls4 (tb h hρ r q) F (cf r q)) hst (fun r hr => ?_) (fun r hr M' T' hF => ⟨8068, fun q hq => by rw [hF.2.2.2 q hq]; exact ls4_arr _ _⟩) fun Ms Ts' M' hFn h1 h2 Ts'' hT'' => ?_
  · obtain ⟨I, J, hIJ⟩ := hB r hr
    obtain ⟨e1, e2⟩ := hIJ.cnt hpv
    have hfu := hfull r hr
    have rs (o : Nat) : Rdn (d := d) h hρ nmK r (sr (blk h hρ r) o) := rdn_own h hρ hr (Ne.symm nmR_ne.2.2.1) o
    have hO := hM.on h hρ nmR_ne.2.2.1 hr
    have ow {o : Nat} (ho : 32 ≤ o) {l : Loc} (hl : l ∈ wd (blk h hρ r) o) : On h hρ nmK r l ∧ Rdn (d := d) h hρ nmK r l := by obtain ⟨_, _, rfl⟩ := wd_mem.1 hl; exact ⟨.inl ⟨_, by omega, rfl⟩, rs _⟩
    refine Cta.whole h hρ (B := B) (N := N + 2) (cf := cf r) (F := F) (n := ln L r) hr (hf r hr) hO (fun _ h => by cases h) (fun _ h => by cases h) (fun l hl => ?_) (fun nm o hn l hl => ?_) (hT r hr) fun M1 T1 hO1 hs1 z1 z2 hT1 => ?_
    · rcases hl with hl | hl | hl
      · exact .inr (.inl hl)
      · exact (ow (by omega) hl).1
      · exact (ow (by omega) hl).1
    · obtain ⟨_, _, rfl⟩ := wv_mem.1 hl
      exact rdn_own h hρ hr (by rcases hn with rfl | rfl; exacts [nmR_ne.2.2.2.2, Ne.symm nmR_ne.2.2.2.1]) _
    have k1 {o : Nat} (ho : 528 ≤ o) : M1 (sr (blk h hρ r) o) = M (sr (blk h hρ r) o) := hs1 _ (fun hl => by obtain ⟨_, _, e⟩ := wv_mem.1 hl; simp only [sr, Loc.byte.injEq] at e; exact nmO_sr e.1.symm) (fun hl => by obtain ⟨_, _, e⟩ := wd_mem.1 hl; have := sr_inj e; omega) fun hl => by obtain ⟨_, _, e⟩ := wd_mem.1 hl; have := sr_inj e; omega
    have k1' {o v : Nat} (ho : 528 ≤ o) (hv : Holds4 M (blk h hρ r) o v) : Holds4 M1 (blk h hρ r) o v := fun j hj => by rw [k1 (by omega)]; exact hv j hj
    refine Cta.back1 h hρ (B := B) (N := N + 1) (cf := cf r) (F := F) (J := J) (E := eN k d ρ L lo r) (pv := pv) (s := st L r) hF hr hL hL2 rfl hpv2 (by omega) (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) (fun l hl => ?_) z1 z2 (fun i hi => ⟨(hIJ.back i hi).1, k1' (by omega) (hIJ.back i hi).2⟩) hO1 (fun _ h => by cases h) (fun o ho l hl => ow ho hl) (fun l hl => rdn_given h hρ l hl) hT1 fun M2 T2 hO2 hs2 c1 c2 hT2 => ?_
    · have ng {v : String} {o : Nat} {u : Option Nat} (e : l = .byte v (some ((blk h hρ r : Nat), u)) o) : False := by subst e; exact not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩) hl
      rw [hs1 l (fun hl' => by obtain ⟨_, _, e⟩ := wv_mem.1 hl'; exact ng e) (fun hl' => by obtain ⟨_, _, e⟩ := wd_mem.1 hl'; exact ng e) fun hl' => by obtain ⟨_, _, e⟩ := wd_mem.1 hl'; exact ng e]
      exact hM.given l hl
    have k2 {o : Nat} (ho : 528 ≤ o) : M2 (sr (blk h hρ r) o) = M (sr (blk h hρ r) o) := (hs2 _ (fun hl => by obtain ⟨_, _, e⟩ := wd_mem.1 hl; have := sr_inj e; omega) fun hl => by obtain ⟨_, _, e⟩ := wd_mem.1 hl; have := sr_inj e; omega).trans (k1 ho)
    have l1 := TopK.num_le (eN k d ρ L lo r) fun i => pv < kp k d ρ L r (J i)
    have l2 := TopK.num_le (eN k d ρ L lo r) fun i => kp k d ρ L r (J i) = pv
    refine Cta.sendL h hρ (B := B + 5) (N := N) (cf := cf r) (F := F) (A := aN k d ρ L lo r) (rm := rm) hr (by omega) (by omega) hrm c1 c2 (fun _ _ => ⟨rfl, rfl⟩) hO2 (fun _ h => by cases h) (fun R hR l hl => .inr (.inr ⟨R, hR, hl⟩)) (fun o _ => rs o) hT2 fun M3 T3 hO3 hs3 hc3 hT3 => ⟨hO3, ?_⟩
    have k3 {o : Nat} (ho : 528 ≤ o) : M3 (sr (blk h hρ r) o) = M (sr (blk h hρ r) o) := (hs3 _ fun R _ => yn_sr h hρ nmR_ne.2.2.1).trans (k2 ho)
    refine ⟨fun o v ho hv j hj => by rw [k3 (by omega)]; exact hv j hj, fun o ho => k3 ho, fun R hR => ?_, hT3⟩
    have := hc3 R hR
    rw [← e1, ← e2] at this
    exact this
  · have own {r o v : Nat} (hr : r < 8) (ho : 528 ≤ o) (hv : Holds4 M (blk h hρ r) o v) : Holds4 M' (blk h hρ r) o v := fun j hj => by
      rw [(h1 r hr _ (.inl ⟨_, by omega, rfl⟩)).2]; exact (hFn r hr).1 o v ho hv j hj
    refine next M' Ts'' (hM.on_own h hρ hL2.2 (fun r hr p hp j hj => ?_) h1 h2) (fun r hr j hj i hi => ?_) (fun r hr => ?_) fun r hr q hq => by rw [hT'' r hr q hq, (hFn r hr).2.2.2 q hq]
    · rw [(hFn r hr).2.1 _ (by omega)]; exact hM.score r hr p hp j hj
    · rw [(h1 j hj _ (.inr (.inr ⟨r, hr, wv_mem.2 ⟨i, hi, rfl⟩⟩))).2]; exact (hFn j hj).2.2.1 r hr i hi
    · obtain ⟨I, J, hIJ⟩ := hB r hr
      exact ⟨I, J, hIJ.keep (hfull r hr) fun o v ho _ hv => own hr (by omega) hv⟩

/-- **The last step on the listed way.** -/
theorem endL_row {F L N B n lo pv rm : Nat} {M : Mem} {Ts : Nat → Nat → Tree} {G : Nat → Nat → Option (List Nat)} (hF : 2 ≤ F) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hpv : lo ≤ pv ∧ pv ≤ lo + 2047) (hpv2 : pv < 2 ^ 32) (hrm : rm ≤ 2048) (hsum : pre (nA k d ρ L pv) 8 + rm = 2048) (hge : rm ≤ pre (tE k d ρ L pv rm) 8) (hfull : ∀ r < 8, aN k d ρ L lo r + eN k d ρ L lo r ≤ 2048) (htot : pre (nA k d ρ L pv) 8 ≤ 2047)
    (hM : Grp k d h hρ L M) (hc : ∀ r < 8, ∀ j < 8, HoldsV M (blk h hρ r) nmK (4 * j) (nA k d ρ L pv j + 65536 * tE k d ρ L pv rm j)) (hB : ∀ r < 8, ∃ I J, Bk k d (blk h hρ r) ρ L lo r I J M)
    (hst : ∀ r < 8, ∀ q < 1024, Stay (eb h hρ r q) (mem0 k d) (Given k) (fun l => Shr (blk h hρ r) l ∨ Mine k ρ l) (G (q / 32)) [] (Ts r q))
    (hT : ∀ r < 8, ∀ q < 1024, Ts r q = ((ls4 (tb h hρ r q) F ⟨st L r, obase k (tb h hρ r q), sbase k ρ, rm, eN k d ρ L lo r, aN k d ρ L lo r, pv⟩).next []).next []) :
    Row h hρ (N + 3) (B + 40) false (n + 1) M Ts := by
  classical
  let na := nA k d ρ L pv
  let te := tE k d ρ L pv rm
  let O (r : Nat) (l : Loc) : Prop := l ∈ wv (blk h hρ r) nmQ 0 ∨ l ∈ wv (blk h hρ r) nmT 0 ∨ l ∈ wd (blk h hρ r) 128 ∨ l ∈ wd (blk h hρ r) 256 ∨ Own5 k ρ na te r l
  have nn := namesK; simp only [List.nodup_cons, List.mem_cons, not_or] at nn
  have hmh {l : Loc} (hm : Mine k ρ l) {v : String} {c : Nat} {u : Option Nat} {o : Nat} (e : l = .byte v (some (c, u)) o) : False := by obtain ⟨_, _, e'⟩ := mine_heap h hm; rw [e'] at e; cases e
  have hO {r : Nat} {l : Loc} (hl : O r l) : (∃ v o, l = .byte v (some ((blk h hρ r : Nat), none)) o ∧ ∀ i < 32, l ≠ sr (blk h hρ r) i) ∨ Own5 k ρ na te r l := by
    rcases hl with hl | hl | hl | hl | hl
    · obtain ⟨_, _, rfl⟩ := wv_mem.1 hl; exact .inl ⟨_, _, rfl, fun i _ e => by simp only [sr, Loc.byte.injEq] at e; exact nn.2.1.2.2.2.2.2.2.2.1 e.1⟩
    · obtain ⟨_, _, rfl⟩ := wv_mem.1 hl; exact .inl ⟨_, _, rfl, fun i _ e => by simp only [sr, Loc.byte.injEq] at e; exact nn.2.2.1.2.2.2.2.2.2.1 e.1⟩
    · obtain ⟨_, _, rfl⟩ := wd_mem.1 hl; exact .inl ⟨_, _, rfl, fun i _ e => by have := sr_inj e; omega⟩
    · obtain ⟨_, _, rfl⟩ := wd_mem.1 hl; exact .inl ⟨_, _, rfl, fun i _ e => by have := sr_inj e; omega⟩
    · exact .inr hl
  have ap : ∀ r < 8, ∀ r' < 8, r' ≠ r → ∀ l, O r l → ¬O r' l := fun r hr r' hr' hne l h1 h2 => by
    rcases hO h1 with ⟨_, _, e1, _⟩ | m1 <;> rcases hO h2 with ⟨_, _, e2, _⟩ | m2
    · rw [e1] at e2; simp only [Loc.byte.injEq, Option.some.injEq, Prod.mk.injEq] at e2; exact hne (blk_inj h hρ hr' hr e2.2.1.1.symm)
    · exact hmh (own5_mine h hρ m2) e1
    · exact hmh (own5_mine h hρ m1) e2
    · exact own5_apart h hρ hr hr' hne l m1 m2
  refine ⟨fun r l => Shr (blk h hρ r) l ∨ Mine k ρ l, O, fun _ => G, fun _ _ => [], false, fun r M' Ts' => (∀ q < 1024, Ts' q = .done) ∧ ∃ I' J' : Nat → Nat, ((∀ y < na r, I' y < ln L r ∧ pv < kp k d ρ L r (I' y)) ∧ ∀ y < na r, ∀ y' < na r, I' y = I' y' → y = y') ∧
      ((∀ y < te r, J' y < ln L r ∧ kp k d ρ L r (J' y) = pv) ∧ ∀ y < te r, ∀ y' < te r, J' y = J' y' → y = y') ∧ Out5 k ρ na te rm (st L r) r I' J' M', ⟨_, hst, .inl fun _ _ _ h => h⟩, .inr fun r _ l hl => ?_, fun r hr => ?_, ap, fun Ms Ts' hF => .inl ⟨rfl, fun r hr => (hF r hr).1, _, joined_ok O Ms M, ?_⟩⟩
  rotate_left 2
  · choose! I' J' g1 g2 g3 using fun r hr => (hF r hr).2
    exact won_pivot hL hL2.1 (fun _ _ => rfl) g1 g2 hsum hge fun r hr => out5_joined h hρ htot ap hr (fun _ hl => .inr (.inr (.inr (.inr hl)))) (g3 r hr)
  · intro v c' u o e
    rcases hO hl with ⟨_, _, e', _⟩ | hm
    · rw [e'] at e; exact (Prod.mk.inj (Option.some.inj (Loc.byte.inj e).2.1)).1.symm
    · exact (hmh (own5_mine h hρ hm) e).elim
  · obtain ⟨I, J, hIJ⟩ := hB r hr
    obtain ⟨e1, e2⟩ := hIJ.cnt hpv
    have hfu := hfull r hr
    refine Cta.endL h hρ (na := na) (te := te) (I := I) (J := J) (E := eN k d ρ L lo r) (A := aN k d ρ L lo r) (pv := pv) (rm := rm) (s := st L r) (F := F) (cf := fun q => ⟨st L r, obase k (tb h hρ r q), sbase k ρ, rm, eN k d ρ L lo r, aN k d ρ L lo r, pv⟩) hF hr hL hL2 rfl hpv2 hrm (by omega) (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) htot (fun j _ => Nat.min_le_right _ _ |>.trans hrm) (hc r hr) hM.given hIJ.front hIJ.back (fun i hi => by have := hIJ.fkey i hi; omega) hIJ.finj hIJ.inj (fun i hi j hj e => by have := hIJ.fkey i hi; have := hIJ.mem j hj; rw [e] at *; omega) e1 ?_
      (fun l hl => ?_) (fun _ h => by cases h) (fun _ h => by cases h) (fun l hl => hl) (fun l hl => ?_) (hT r hr)
    · change min _ _ = _; rw [← e2]; rfl
    · rcases hO hl with ⟨v, o, rfl, h32⟩ | hm
      · exact hM.plain r hr _ ⟨_, _, _, rfl⟩ h32
      · exact hM.mine l (own5_mine h hρ hm)
    · rcases hl with hl | hl
      · refine ⟨fun hm => hm.elim fun _ h2 => given_mine h hl h2.2, fun r' hr' hne hl' => ?_, .inr fun v' c' u' o' e => ?_⟩
        · rcases hl' with ⟨_, _, _, e⟩ | hm
          · subst e; exact not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩) hl
          · exact given_mine h hl hm
        · subst e; exact (not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩) hl).elim
      have hs : ∃ v o, l = .byte v (some ((blk h hρ r : Nat), none)) o := by
        rcases hl with ⟨_, _, hl⟩ | ⟨_, _, hl⟩
        · obtain ⟨_, _, rfl⟩ := wv_mem.1 hl; exact ⟨_, _, rfl⟩
        · obtain ⟨_, _, rfl⟩ := wd_mem.1 hl; exact ⟨_, _, rfl⟩
      obtain ⟨v, o, rfl⟩ := hs
      refine ⟨aw_shr h hρ ⟨_, _, _, rfl⟩, fun r' hr' hne hl' => ?_, .inr fun v' c' u' o' e => ?_⟩
      · rcases hl' with ⟨_, _, _, e⟩ | hm
        · exact hne (blk_inj h hρ hr' hr (Prod.mk.inj (Option.some.inj (Loc.byte.inj e).2.1)).1.symm)
        · exact hmh hm (v := v) (c := (blk h hρ r : Nat)) (u := none) (o := o) (Eq.refl _)
      · exact (Prod.mk.inj (Option.some.inj (Loc.byte.inj e).2.1)).1.symm
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.counts_row
#print axioms Lachesis.TopK.endL_row
