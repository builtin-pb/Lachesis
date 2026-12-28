import Kernels.TopK.R8
import Kernels.TopK.N7

/-! # The listed way's steps: the frame, and the blocks' flags sent round -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

section
variable {t : Thread k} {c : RsP}
/-- The send of a block's flag, whether its list is whole. -/
def flT (w q ro v : Nat) (X : Tree) : Tree := br ((AluOp.setp Cmp.gt 32 false).apply [q, 7]) (.act (.mapa (w + 1064) q) fun a => .act (.st .cluster 4 (dis 32 ((AluOp.add 32).apply [a.getD 0 0, (AluOp.shl 32).apply [ro, 2]]) 0) [v]) fun _ => X) X
omit [Behind] in
/-- **The way that has listed already**, after the last round. -/
theorem rsX_ls {F p rm c1 c2 ob sb : Nat} (hnl : c.nl = 0) : rsX t F c p rm c1 c2 =
    flT (win k t) (v2 k t) (v0 k t) (AluOp.selp.apply [1, 0, (AluOp.setp Cmp.lt 32 false).apply [(AluOp.add 32).apply [c1, c2], 2049]]) (ls0 t F c.n c.g ⟨c.s, ob, sb, rm, c1, c2, (AluOp.add 32).apply [p, AluOp.selp.apply [c.bz, 0, c.pb]]⟩) := by
  unfold rsX
  exact (br_zero hnl _ _).trans rfl
end

/-! ## The frame -/
omit [Behind] in
theorem nmO_sr : nmO ≠ srVar.name := by have nn := namesK; simp only [List.nodup_cons, List.mem_cons, not_or] at nn; exact nn.2.2.2.2.1.2.2.2.2.1
section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (nm : String)
/-- What block `r` sends round in variable `nm`; what it may write in such a step, its own `all_ok` too; what it may load. -/
def Yn (r : Nat) (l : Loc) : Prop := ∃ R < 8, l ∈ wv (blk h hρ R) nm (4 * r)
def On (r : Nat) (l : Loc) : Prop := (∃ o, 32 ≤ o ∧ l = sr (blk h hρ r) o) ∨ l ∈ wv (blk h hρ r) nmO 0 ∨ Yn h hρ nm r l
def Rdn (r : Nat) : Loc → Prop := RdX k d h hρ (fun r l => Shr (blk h hρ r) l ∨ Yn h hρ nm r l) r
variable {nm} (hS : nm ≠ srVar.name) (hN : nm ≠ nmO)
include hS

omit [Behind] in
theorem yn_sr {R c o i : Nat} : sr c i ∉ wv (blk h hρ R) nm o := fun hl => by
  obtain ⟨_, _, e⟩ := wv_mem.1 hl
  simp only [sr, Loc.byte.injEq] at e; exact hS e.1.symm
omit hS [Behind] in
theorem on_shr {r : Nat} (hr : r < 8) {l : Loc} (hl : On h hρ nm r l) : ∃ R < 8, Shr (blk h hρ R) l := by
  rcases hl with ⟨o, _, rfl⟩ | hl | ⟨R, hR, hl⟩
  · exact ⟨r, hr, _, _, _, rfl⟩
  · obtain ⟨_, _, rfl⟩ := wv_mem.1 hl; exact ⟨r, hr, _, _, _, rfl⟩
  · obtain ⟨_, _, rfl⟩ := wv_mem.1 hl; exact ⟨R, hR, _, _, _, rfl⟩
include hN in
theorem on_apart {r r' : Nat} (hr : r < 8) (hr' : r' < 8) (hne : r' ≠ r) (l : Loc) (h1 : On h hρ nm r l) (h2 : On h hρ nm r' l) : False := by
  have ne : (blk h hρ r : Nat) ≠ blk h hρ r' := fun e => hne (blk_inj h hρ hr hr' e).symm
  rcases h1 with ⟨o, _, rfl⟩ | h1 | ⟨R, hR, h1⟩ <;> rcases h2 with ⟨o', _, e⟩ | h2 | ⟨R', hR', h2⟩
  · simp only [sr, Loc.byte.injEq, Option.some.injEq, Prod.mk.injEq] at e; exact ne e.2.1.1
  · obtain ⟨_, _, e⟩ := wv_mem.1 h2; simp only [sr, Loc.byte.injEq] at e; exact nmO_sr e.1.symm
  · exact yn_sr h hρ hS h2
  · obtain ⟨_, _, rfl⟩ := wv_mem.1 h1; simp only [sr, Loc.byte.injEq] at e; exact nmO_sr e.1
  · obtain ⟨_, _, rfl⟩ := wv_mem.1 h1; obtain ⟨_, _, e⟩ := wv_mem.1 h2
    simp only [Loc.byte.injEq, Option.some.injEq, Prod.mk.injEq] at e; exact ne e.2.1.1
  · obtain ⟨_, _, rfl⟩ := wv_mem.1 h1; obtain ⟨_, _, e⟩ := wv_mem.1 h2
    simp only [Loc.byte.injEq] at e; exact hN e.1.symm
  · rw [e] at h1; exact yn_sr h hρ hS h1
  · obtain ⟨_, _, rfl⟩ := wv_mem.1 h1; obtain ⟨_, _, e⟩ := wv_mem.1 h2
    simp only [Loc.byte.injEq] at e; exact hN e.1
  · obtain ⟨_, _, rfl⟩ := wv_mem.1 h1; obtain ⟨_, _, e⟩ := wv_mem.1 h2
    simp only [Loc.byte.injEq] at e; have := e.2.2; omega
omit hS in
omit [Behind] in
/-- What a block may load: the input, and of its own variables all but `nm`. -/
theorem rdn_own {r : Nat} (hr : r < 8) {v : String} (hv : v ≠ nm) (o : Nat) : Rdn (d := d) h hρ nm r (.byte v (some ((blk h hρ r : Nat), none)) o) := by
  refine ⟨aw_shr h hρ ⟨_, _, _, rfl⟩, fun r' hr' hne hl' => ?_, .inl rfl⟩
  rcases hl' with ⟨v', u', o', e⟩ | ⟨R, _, h2⟩
  · simp only [Loc.byte.injEq, Option.some.injEq, Prod.mk.injEq] at e; exact hne (blk_inj h hρ hr' hr e.2.1.1.symm)
  · obtain ⟨_, _, e⟩ := wv_mem.1 h2; simp only [Loc.byte.injEq] at e; exact hv e.1
omit hS [Behind] in
theorem rdn_given {r : Nat} (l : Loc) (hl : Given k l) : Rdn (d := d) h hρ nm r l := by
  refine ⟨fun hm => hm.elim fun _ h2 => given_mine h hl h2.2, fun r' hr' hne hl' => ?_, .inl rfl⟩
  rcases hl' with ⟨v', u', o', e⟩ | ⟨R, _, h2⟩
  · subst e; exact not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩) hl
  · obtain ⟨_, _, rfl⟩ := wv_mem.1 h2; exact not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩) hl
theorem Grp.on {L r : Nat} {M : Mem} (hr : r < 8) (hM : Grp k d h hρ L M) (l : Loc) (hl : On h hρ nm r l) : (M l).plain := by
  have v {R o : Nat} {v : String} (hR : R < 8) (hv : v ≠ srVar.name) (hl : l ∈ wv (blk h hρ R) v o) : (M l).plain := by
    obtain ⟨_, _, rfl⟩ := wv_mem.1 hl
    exact hM.plain R hR _ ⟨_, _, _, rfl⟩ fun o' h' e => by simp only [sr, Loc.byte.injEq] at e; exact hv e.1
  rcases hl with ⟨o, ho, rfl⟩ | hl | ⟨R, hR, hl⟩
  · exact hM.plain r hr _ ⟨_, _, _, rfl⟩ fun o' h' e => by have := sr_inj e; omega
  · exact v hr nmO_sr hl
  · exact v hR hS hl

include hN in
/-- **The frame**, as `own_row`. -/
theorem on_row {N B n : Nat} {M : Mem} {Ts : Nat → Nat → Tree} {G : Nat → Nat → Option (List Nat)} (Fn : Nat → Mem → (Nat → Tree) → Prop)
    (hst : ∀ r < 8, ∀ q < 1024, Stay (eb h hρ r q) (mem0 k d) (Given k) (fun l => Shr (blk h hρ r) l ∨ Yn h hρ nm r l) (G (q / 32)) [] (Ts r q))
    (run : ∀ r < 8, Cta (eb h hρ r) (mem0 k d) (Given k) (Rdn (d := d) h hρ nm r) (On h hρ nm r) (Dl k (blk h hρ r)) false B (fun M' T' => (∀ l, On h hρ nm r l → (M' l).plain) ∧ Fn r M' T') N 0 M (Ts r))
    (arr : ∀ r < 8, ∀ M' T', Fn r M' T' → ∃ s, ∀ q < 1024, ∃ K K', T' q = .act (.arr s) K ∧ K [] = .act (.await (s + 1)) K')
    (next : ∀ (Ms : Nat → Mem) (Ts' : Nat → Nat → Tree) (M' : Mem), (∀ r < 8, Fn r (Ms r) (Ts' r)) → (∀ r < 8, ∀ l, On h hρ nm r l → (M' l).plain ∧ M' l = Ms r l) → (∀ l, (∀ r < 8, ¬On h hρ nm r l) → (M l).plain → M' l = M l) →
      ∀ Ts'' : Nat → Nat → Tree, (∀ r < 8, ∀ q < 1024, Ts'' r q = ((Ts' r q).next []).next []) → Row h hρ N B false n M' Ts'') :
    Row h hρ N B false (n + 1) M Ts := by
  have hap : ∀ r < 8, ∀ r' < 8, r' ≠ r → ∀ l, On h hρ nm r l → ¬On h hρ nm r' l := fun r hr r' hr' hne l h1 h2 => on_apart h hρ hS hN hr hr' hne l h1 h2
  refine ⟨fun r l => Shr (blk h hρ r) l ∨ Yn h hρ nm r l, On h hρ nm, fun _ => G, fun _ _ => [], true, _, ⟨_, hst, .inl fun _ _ _ h => h⟩, .inl rfl, run, hap, fun Ms Ts' hF => ?_⟩
  obtain ⟨M', k1, k2, k3⟩ := glue (O := On h hρ nm) hap Ms M
  refine .inr ⟨fun _ => rfl, fun r hr => arr r hr _ _ (hF r hr).2, M', k1, next Ms Ts' M' (fun r hr => (hF r hr).2) (fun r hr l hl => ?_) k3⟩
  have hp := (hF r hr).1 l hl
  have e := k2 r hr l hl hp
  exact ⟨by rw [e]; exact hp, e⟩
omit hS in
theorem Grp.on_own {L : Nat} {M M' : Mem} {Ms : Nat → Mem} (hL : L ≤ 2 ^ 19) (hM : Grp k d h hρ L M) (hSc : ∀ r < 8, ∀ p < 8 * ((ln L r + 7) / 8), ∀ j < 2, Ms r (sr (blk h hρ r) (17024 + 2 * p + j)) = .num (val k d ρ L (st L r + p) / 256 ^ j % 256))
    (h1 : ∀ r < 8, ∀ l, On h hρ nm r l → (M' l).plain ∧ M' l = Ms r l) (h2 : ∀ l, (∀ r < 8, ¬On h hρ nm r l) → (M l).plain → M' l = M l) : Grp k d h hρ L M' := by
  have hpl {l : Loc} (hl : (M l).plain) : (M' l).plain := by
    by_cases hx : ∃ r < 8, On h hρ nm r l
    · obtain ⟨r, hr, hx⟩ := hx; exact (h1 r hr l hx).1
    · rw [h2 l (fun r hr h => hx ⟨r, hr, h⟩) hl]; exact hl
  refine ⟨fun l hl => ?_, fun R hR l hl ho => hpl (hM.plain R hR l hl ho), fun R hR p hp j hj => ?_, fun l hl => hpl (hM.mine l hl)⟩
  · have hb := mem0_plain h hl
    rw [h2 l (fun r hr hx => by obtain ⟨_, _, _, _, _, rfl⟩ := on_shr h hρ hr hx; exact not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩) hl) (by rw [hM.given l hl]; exact hb), hM.given l hl]
  · have := ln_le (L := L) (r := R) hL
    rw [(h1 R hR _ (.inl ⟨_, by omega, rfl⟩)).2]; exact hSc R hR p hp j hj
end

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {M : Mem} {r : Nat}
include h hρ

/-- A block's flag. -/
def fl1 (c1 c2 : Nat) : Nat := if c1 + c2 < 2049 then 1 else 0

omit h hρ [Behind] in
theorem fl1_eq {c1 c2 : Nat} (h : c1 + c2 < 2 ^ 32) : AluOp.selp.apply [1, 0, (AluOp.setp Cmp.lt 32 false).apply [(AluOp.add 32).apply [c1, c2], 2049]] = fl1 c1 c2 := by
  rw [a_ltu, a_sel_ind, a_add]; unfold fl1; exact if_congr (by omega) rfl rfl

/-- **The flags' send**: the pivot takes its last digit, and the first eight threads store the block's flag in every block. -/
theorem Cta.flags {F m i p rm c1 c2 x B N b : Nat} {H ob sb : Nat → Nat} {cf : Nat → RsP} {Ts : Nat → Tree} (hr : r < 8) (hi : i + 1 = 2) (hcf : ∀ q < 1024, (cf q).pb = 1 ∧ (cf q).nl = 0) (hc12 : c1 + c2 < 2 ^ 32)
    (hx : x < 2048) (hs : cuH H 2048 ≤ 2 ^ 20) (hrm : rm ≤ 2 ^ 20) (hb : IsBin (cuH H) rm x) (hG : Mg2 (blk h hρ r) H x M)
    {rdU O D : Loc → Prop} {Fin : Mem → (Nat → Tree) → Prop} (hO : ∀ l, O l → (M l).plain) (hOw : ∀ R < 8, ∀ l ∈ wv (blk h hρ R) nmR (4 * r), O l) (hrd : ∀ o, 32 ≤ o → rdU (sr (blk h hρ r) o))
    (hT : ∀ q < 1024, Ts q = (rsA (tb h hρ r q) (cf q) i p rm c1 c2 (T14731 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F m)) (cf q).nl).next [])
    (fin : ∀ M' Ts', (∀ l, O l → (M' l).plain) → (∀ l, (∀ R < 8, l ∉ wv (blk h hρ R) nmR (4 * r)) → M' l = M l) → (∀ R < 8, HoldsV M' (blk h hρ R) nmR (4 * r) (fl1 c1 c2)) →
      (∀ q < 1024, Ts' q = ls0 (tb h hρ r q) F (cf q).n (cf q).g ⟨(cf q).s, ob q, sb q, rm - (cuH H 2048 - cuH H (x + 1)), c1, c2, (AluOp.add 32).apply [AluOp.apply (.or 32) [AluOp.apply (.shl 32) [x, shT 1 i], p], AluOp.selp.apply [(cf q).bz, 0, 1]]⟩) → Fin M' Ts') :
    Cta (eb h hρ r) (mem0 k d) (Given k) rdU O D false (B + 6) Fin (N + 1) b M Ts := by
  have hw {q : Nat} : win k (tb h hρ r q) = r * 2 ^ 24 := win_r h hρ hr
  have hv0 {q : Nat} : v0 k (tb h hρ r q) = r := blk_rk h hρ hr
  have hN {q p' r' : Nat} (hq : q < 1024) : rsN (tb h hρ r q) F m (cf q) i p' r' c1 c2 = flT (win k (tb h hρ r q)) q r (fl1 c1 c2) (ls0 (tb h hρ r q) F (cf q).n (cf q).g ⟨(cf q).s, ob q, sb q, r', c1, c2, (AluOp.add 32).apply [p', AluOp.selp.apply [(cf q).bz, 0, 1]]⟩) := by
    obtain ⟨g1, g2⟩ := hcf q hq
    unfold rsN; rw [ite_eq_left (by rw [ite_eq_left g1]; omega), rsX_ls (ob := ob q) (sb := sb q) g2, show v2 k (tb h hρ r q) = q from th_val h hq, hv0, fl1_eq hc12, g1]
  let Z (q : Nat) : Tree := ls0 (tb h hρ r q) F (cf q).n (cf q).g ⟨(cf q).s, ob q, sb q, rm - (cuH H 2048 - cuH H (x + 1)), c1, c2, (AluOp.add 32).apply [AluOp.apply (.or 32) [AluOp.apply (.shl 32) [x, shT 1 i], p], AluOp.selp.apply [(cf q).bz, 0, 1]]⟩
  have hZ {q n g : Nat} {c : LsP} : ∃ K K', ls0 (tb h hρ r q) F n g c = .act (.arr 7903) K ∧ K [] = .act (.await (7903 + 1)) K' := ls0_arr _ _ _ _
  have hZr {q n g : Nat} {c : LsP} : (ls0 (tb h hρ r q) F n g c).rests ∧ (ls0 (tb h hρ r q) F n g c).halts := by obtain ⟨K, _, e, _⟩ := hZ (q := q) (n := n) (g := g) (c := c); rw [e]; exact ⟨rfl, rfl⟩
  let lg (q : Nat) : List Eff := if q < 8 then [.put (wv (blk h hρ q) nmR (4 * r)) (fl1 c1 c2)] else []
  have mem {q : Nat} {e : Eff} (he : e ∈ lg q) : q < 8 ∧ e = .put (wv (blk h hρ q) nmR (4 * r)) (fl1 c1 c2) := by
    simp only [lg] at he; split at he
    · exact ⟨‹_›, List.mem_singleton.1 he⟩
    · cases he
  have hmp {q : Nat} (hq8 : q < 8) : (eb h hρ r q).mapa (win k (tb h hρ r q) + 1064) q = some (q * 2 ^ 24 + 1064) := by
    rw [h.mapa, hw]
    have g1 : (r * 2 ^ 24 + 1064) / W24 = r := by change _ / 2 ^ 24 = _; omega
    have g2 : (r * 2 ^ 24 + 1064) % W24 = 1064 := by change _ % 2 ^ 24 = _; omega
    rw [g1, g2, ite_eq_left ⟨hr, hq8⟩]
  have had {q : Nat} (hq8 : q < 8) : dis 32 ((AluOp.add 32).apply [q * 2 ^ 24 + 1064, (AluOp.shl 32).apply [r, 2]]) 0 = q * 2 ^ 24 + (1064 + 4 * r) := by
    rw [a_shl, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl, a_add]; exact (dis0 (by omega)).trans (by omega)
  have hbr {q : Nat} (hq : q < 1024) : (AluOp.setp Cmp.gt 32 false).apply [q, 7] = ind (7 < q) := by rw [a_gtu]; exact ind_iff (by omega)
  have hfl : fl1 c1 c2 < 2 ^ 32 := by unfold fl1; split <;> decide
  have hd {q o : Nat} {l : Loc} (hl : l ∈ wd (blk h hρ r) o) (hl' : l ∈ wv (blk h hρ q) nmR (4 * r)) : False := by
    obtain ⟨_, _, rfl⟩ := wd_mem.1 hl; obtain ⟨_, _, e⟩ := wv_mem.1 hl'
    simp only [sr, Loc.byte.injEq] at e
    have nn := namesK; simp only [List.nodup_cons, List.mem_cons, not_or] at nn; exact nn.2.2.2.1.2.2.2.2.2.1 e.1.symm
  refine Cta.fixed (Z := Z) (lg := lg) (B := B + 5) (fun q l => q < 8 ∧ l ∈ wv (blk h hρ q) nmR (4 * r)) hO (fun _ h => by cases h) (fun q hq x hx => ?_) (fun q hq q' hq' x hx y hy => ?_) (fun q _ => hZr.2) (fun q hq => ?_) (fun q hq => ?_) fun M' hpl hs' hput Ts' hT' => .inl ⟨.inr ⟨7903, fun q hq => by rw [hT' q hq]; exact hZ⟩, fin M' Ts' hpl (fun l hl => hs' l fun q hq x hx hl' => ?_) (fun R hR j hj => ?_) hT'⟩
  · obtain ⟨h8, rfl⟩ := mem hx; exact ⟨_, _, rfl, wv_nodup, fun l hl => hOw q h8 l hl⟩
  · obtain ⟨g1, rfl⟩ := mem hx; obtain ⟨g2, rfl⟩ := mem hy
    by_cases he : q = q'
    · subst he; exact .inr ⟨rfl, rfl⟩
    · refine .inl fun l h3 h5 => he ?_
      obtain ⟨_, _, rfl⟩ := wv_mem.1 h3; obtain ⟨_, _, e⟩ := wv_mem.1 h5
      simp only [Loc.byte.injEq, Option.some.injEq, Prod.mk.injEq] at e; exact blk_inj h hρ g1 g2 e.2.1.1
  · rw [hT q hq]
    refine Free.rsE (by rw [(hcf q hq).1]; decide) (by omega) fun p' r' => ?_
    rw [hN hq]
    have hz {c : LsP} : Free (eb h hρ r q) (mem0 k d) (Given k) (fun l => q < 8 ∧ l ∈ wv (blk h hρ q) nmR (4 * r)) (fun _ => False) [] (0 + 1024 * 0) 0 (ls0 (tb h hρ r q) F (cf q).n (cf q).g c) := by obtain ⟨K, _, e, _⟩ := hZ (q := q) (n := (cf q).n) (g := (cf q).g) (c := c); rw [e]; exact .inl rfl
    unfold flT
    rw [hbr hq]
    refine Free.br' (fun hc => ?_) fun _ => hz
    have hc := ind_eq.1 hc
    refine .inr (.inl ⟨trivial, fun as ha => ?_⟩)
    have := ha.2 _ (hmp (by omega)); subst this
    beta_reduce
    rw [List.getD_cons_zero, had (by omega)]
    refine .inr (.inl ⟨fun fps he fp hf l hl => ?_, fun _ _ => hz⟩)
    replace he : (eb h hρ r q).elems .cluster 4 1 _ = some fps := he
    rw [elems_cvG h hρ (fun h1 h2 h3 => shLoc_R h1 h2 h3) (by omega) (by omega) (by omega) (by omega)] at he
    cases he; rw [List.mem_singleton.1 hf] at hl; exact ⟨by omega, hl⟩
  · have hr1 : ∀ l, l ∈ wd (blk h hρ r) 384 ∨ l ∈ wd (blk h hρ r) 388 → rdU l := fun l hl => by rcases hl with hl | hl <;> (obtain ⟨_, _, rfl⟩ := wd_mem.1 hl; exact hrd _ (by omega))
    rw [hT q hq]
    refine (Lw.rsE h hρ (n := B + 2) (H := H) (x := x) hr (by rw [(hcf q hq).1]; decide) (by omega) hx hs hrm hb hG (fun l hl => ⟨⟨hr1 l hl, (fun h => by cases h), id, by simp, fun _ _ _ h' => hl.elim (fun hl => hd hl h'.2) fun hl => hd hl h'.2⟩, by simp⟩) ?_).mono (by omega)
    rw [hN hq, (hcf q hq).1]
    unfold flT
    rw [hbr hq]
    refine Lw.br' (fun hc => ?_) fun hc => ?_
    · have hc := ind_eq.1 hc
      refine .mapa (n := B + 1) (hmp (by omega)) ?_
      rw [List.getD_cons_zero, had (by omega)]
      refine .st (n := B) (fps := [wv (blk h hρ q) nmR (4 * r)]) (elems_cvG h hρ (fun h1 h2 h3 => shLoc_R h1 h2 h3) (by omega) (by omega) (by omega) (by omega)) (List.pairwise_singleton _ _) (.stop ⟨?_, rfl⟩ hZr.1)
      simp only [lg]; rw [ite_eq_left (by omega)]
      simp [Nat.mod_eq_of_lt (show fl1 c1 c2 < 4294967296 from hfl)]
    · exact .stop ⟨by simp only [lg]; rw [ite_eq_right (by have := ind_ne.1 hc; omega)], rfl⟩ hZr.1
  · obtain ⟨h8, rfl⟩ := mem hx; exact hl q h8 hl'
  · exact hput R (by omega) (wv (blk h hρ R) nmR (4 * r)) _ (by simp only [lg]; rw [ite_eq_left hR]; simp) j _ (by simp [wv, hj])
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.on_row
#print axioms Lachesis.TopK.Cta.flags
