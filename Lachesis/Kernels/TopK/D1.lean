import Kernels.TopK.C7

/-! # The second step: the cluster adds up its counts -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

theorem a_cvt32 (x : Nat) : AluOp.apply (.cvt 32 64 false) [x] = x % 2 ^ 32 := by simp [AluOp.apply]

theorem shfl_bfly {q δ s w : Nat} {arg : Nat → Nat} (hq : q < 32) (hδ : δ ∈ [4, 2, 1]) : shflF .bfly q δ 31 (offers s w arg) = some (arg (32 * w + (q ^^^ δ))) := by
  have h1 : ∀ q < 32, ∀ δ ∈ [4, 2, 1], (shflSrc .bfly q δ 31).1 % 32 = q ^^^ δ := by decide +kernel
  unfold shflF offers
  simp only [Option.map_some, h1 q hq δ hδ]

/-- One step of the exchange: the sum so far of the lane across is added. -/
def bf (site δ lane x : Nat) (K : Nat → Tree) : Tree := .act (.coll site (x % 2 ^ 32) (shflF .bfly lane δ 31)) fun a => K (AluOp.apply (.add 32) [a.getD 0 0, x])

theorem Ww.bfly {e : Nat → Env Reg Loc} {M : Mem} {rd : Nat → Loc → Prop} {w n site δ : Nat} {Q : (Nat → List Eff) → (Nat → Tree) → Prop} {es : Nat → List Eff} {Ts : Nat → Tree} {x : Nat → Nat} {K : Nat → Nat → Tree}
    (hδ : δ ∈ [4, 2, 1]) (hT : ∀ q < 32, Ts (32 * w + q) = bf site δ q (x q) (K q)) (hx : ∀ q < 32, x q + x (q ^^^ δ) < 2 ^ 32)
    (h : ∀ Ts', (∀ q < 32, Ts' (32 * w + q) = K q (x q + x (q ^^^ δ))) → Ww e M rd w Q n es Ts') : Ww e M rd w Q (n + 1) es Ts := by
  refine .coll (s := site) (arg := fun t => x (t - 32 * w) % 2 ^ 32) (f := fun q => shflF .bfly q δ 31) (K := fun t a => K (t - 32 * w) (AluOp.apply (.add 32) [a.getD 0 0, x (t - 32 * w)])) (x := fun t => x ((t - 32 * w) ^^^ δ) % 2 ^ 32)
    (fun q hq => by rw [hT q hq]; simp only [bf, Nat.add_sub_cancel_left]) (fun q hq => ?_) fun Ts' hT' => h Ts' fun q hq => ?_
  · rw [shfl_bfly hq hδ]; simp only [Nat.add_sub_cancel_left]
  · rw [hT' q hq]
    simp only [Nat.add_sub_cancel_left, List.getD_cons_zero]
    congr 1
    have := hx q hq
    rw [a_add, Nat.mod_eq_of_lt (show x (q ^^^ δ) < 2 ^ 32 by omega), Nat.mod_eq_of_lt (by omega), Nat.add_comm]

/-- What is divided when a place `a` of the cluster is taken into the generic window and back (`cvta.to.shared`): the address, by whether it lies in the window. -/
def cvD (a : Nat) : List Nat := [AluOp.apply (.add 64) [(AluOp.sub 64).apply [AluOp.selp.apply [AluOp.apply (.add 64) [(AluOp.sub 64).apply [a, 0], 1099511627776], 18446744073709551615, (AluOp.setp Cmp.lt 64 false).apply [(AluOp.sub 64).apply [a, 0], AluOp.apply (.mulLo 64) [8, 16777216]]], 1099511627776], 0], (AluOp.setp Cmp.lt 64 false).apply [(AluOp.sub 64).apply [AluOp.selp.apply [AluOp.apply (.add 64) [(AluOp.sub 64).apply [a, 0], 1099511627776], 18446744073709551615, (AluOp.setp Cmp.lt 64 false).apply [(AluOp.sub 64).apply [a, 0], AluOp.apply (.mulLo 64) [8, 16777216]]], 1099511627776], AluOp.apply (.mulLo 64) [8, 16777216]]]
theorem cvD_gives {a y : Nat} (ha : a < 2 ^ 27) : (AluOp.div 64 false).gives (cvD a) y = true ↔ y = a := by
  have e : cvD a = [a, 1] := by
    unfold cvD
    rw [mul27, a_sub64 _ _ (Nat.zero_le _) (by omega), Nat.sub_zero, a_lt64, a_sel_ind, ite_eq_left (by omega), a_add64 a 1099511627776, Nat.mod_eq_of_lt (show a + 1099511627776 < 2 ^ 64 by omega), a_sub64 (a + 1099511627776) _ (by omega) (by omega), Nat.add_sub_cancel, a_lt64, a_add64, show ind (a % 2 ^ 64 < 134217728 % 2 ^ 64) = 1 from ite_eq_left (by omega)]
    congr 1; omega
  rw [e]; simp [AluOp.gives, AluOp.unspec, AluOp.apply]; omega
/-- The way to a place in block `r` of the cluster: `K` goes on, told its address. -/
def told (a r : Nat) (K : Nat → Tree) : Tree := .act (.mapa a r) fun x => .act (.pick (.div 64 false) (cvD (x.getD 0 0))) fun y => K ((AluOp.cvt 32 64 false).apply [y.getD 0 0])
theorem told_cvt {m : Nat} (hm : m < 2 ^ 27) : (AluOp.cvt 32 64 false).apply [[m].getD 0 0] = m := by rw [List.getD_cons_zero, a_cvt32]; omega
theorem Free.told {e : Env Reg Loc} {M1 : Mem} {I1 R A : Loc → Prop} {x : Fp} {B r0 a r m : Nat} {K : Nat → Tree} (h1 : e.mapa a r = some m) (hm : m < 2 ^ 27) (hK : Free e M1 I1 R A x B r0 (K m)) : Free e M1 I1 R A x B r0 (TopK.told a r K) := by
  refine .inr (.inl ⟨trivial, fun as ha => ?_⟩)
  have := ha.2 _ h1; subst this
  refine .inr (.inl ⟨trivial, fun ys hy => ?_⟩)
  obtain ⟨y, rfl, hz⟩ : ∃ y, ys = [y] ∧ (AluOp.div 64 false).gives (cvD m) y = true := hy.2
  rw [(cvD_gives hm).1 hz]; beta_reduce; rw [told_cvt hm]; exact hK
theorem Stay.told {e : Env Reg Loc} {M0 : Mem} {Inp R : Loc → Prop} {G : Nat → Option (List Nat)} {L : List Nat} {a r m : Nat} {K : Nat → Tree} (h1 : e.mapa a r = some m) (hm : m < 2 ^ 27) (hK : Stay e M0 Inp R G L (K m)) : Stay e M0 Inp R G L (TopK.told a r K) := by
  refine ⟨trivial, fun as ha => ?_⟩
  have := ha.2 _ h1; subst this
  refine ⟨trivial, fun ys hy => ?_⟩
  obtain ⟨y, rfl, hz⟩ : ∃ y, ys = [y] ∧ (AluOp.div 64 false).gives (cvD m) y = true := hy.2
  rw [(cvD_gives hm).1 hz]; beta_reduce; rw [told_cvt hm]; exact hK
theorem Lw.told {e : Nat → Env Reg Loc} {M : Mem} {rd : Nat → Loc → Prop} {q n a r m : Nat} {Q : List Eff → Tree → Prop} {es : List Eff} {K : Nat → Tree} (h1 : (e q).mapa a r = some m) (hm : m < 2 ^ 27) (hK : Lw e M rd q Q n es (K m)) : Lw e M rd q Q (n + 2) es (TopK.told a r K) :=
  .mapa h1 (.pick ⟨m, (cvD_gives hm).2 rfl⟩ fun y hy => by rw [(cvD_gives hm).1 hy]; beta_reduce; rw [told_cvt hm]; exact hK)
/-- What follows the cluster's sum, from its second barrier on. -/
noncomputable def T2123 {t : Thread k} (F L s n g : Nat) : Tree := ((((((((((T2083 (t := t) F L s n g).next []).next []).next [0]).next [0]).next [0]).next [0]).next [0]).next [0]).next [])
set_option maxRecDepth 100000 in
theorem T2083_next {t : Thread k} (F L s n g : Nat) : ((T2083 (t := t) F L s n g).next []).next [] = told (v1615 k t) (v1613 k t) fun a => .act (.ld .cluster 4 1 (dis 32 a 0)) fun a1 =>
    bf 3768 4 (t.2.val % 32) (a1.getD 0 0) fun x => bf 3770 2 (t.2.val % 32) x fun x => bf 3772 1 (t.2.val % 32) x fun x => .act (.st .cluster 4 (dis 32 a 0) [x]) fun _ => T2123 (t := t) F L s n g := by
  unfold T2123 T2083; rfl
set_option maxRecDepth 100000 in
theorem T2123_arr {t : Thread k} {F L s n g : Nat} : ∃ K K', T2123 (t := t) F L s n g = .act (.arr 3775) K ∧ K [] = .act (.await 3776) K' := ⟨_, _, rfl, rfl⟩

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {r q : Nat}
include h hρ

set_option maxRecDepth 100000 in
/-- The word that thread `q` of block `r` adds up: in block `q % 8`, at the bin `128 r + q / 8`. -/
theorem s1615 (hr : r < 8) (hq : q < 1024) : v1615 k (tb h hρ r q) = win k (tb h hρ r q) + (1280 + (528 + 4 * (128 * r + q / 8))) ∧ v1613 k (tb h hρ r q) = q % 8 := by
  have hw := win_r h hρ (q := q) hr
  have h19 : v2 k (tb h hρ r q) = q := th_val h hq
  have h17 : v0 k (tb h hρ r q) = r := blk_rk h hρ hr
  have h3 : v3 k (tb h hρ r q) = 8 := rfl
  constructor
  · have e1 : AluOp.apply (.or 32) [r * 2 ^ 7 % 2 ^ 32, q % 2 ^ 32 / 2 ^ 3] = 128 * r + q / 8 := by
      rw [a_or, Nat.mod_eq_of_lt (show r * 2 ^ 7 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show q < 2 ^ 32 by omega), or_add (by omega)]; omega
    have e2 : v1604 k (tb h hρ r q) = 4 * (128 * r + q / 8) := by
      rw [v1604, v1603, v1601, v1602, h17, h19, a_shl, a_shr, show Nat.min (7 % 2 ^ 32) 32 = 7 from rfl, show Nat.min (3 % 2 ^ 32) 32 = 3 from rfl, Nat.shiftRight_eq_div_pow, e1, a_mulWide]; omega
    have e3 : v1607 k (tb h hρ r q) = 1280 := by
      rw [v1607, v1606, v50, a_cvt64, Nat.add_zero, Nat.mod_eq_of_lt (by omega), a_sub64 _ _ (by omega) (by omega)]; omega
    have e4 : v1612 k (tb h hρ r q) = win k (tb h hρ r q) + (1280 + (528 + 4 * (128 * r + q / 8))) + 1099511627776 := by
      rw [v1612, v1611, v1610, v1609, v1608, e3, a_lt64, a_sel_ind, ite_eq_left (by decide), e2, a_add64, a_add64, a_add64]; omega
    have e5 : v1618 k (tb h hρ r q) = win k (tb h hρ r q) + (1280 + (528 + 4 * (128 * r + q / 8))) := by rw [v1618, e4, a_sub64 _ _ (by omega) (by omega)]; omega
    rw [v1615, v1620, v1619, e5, show v1617 k (tb h hρ r q) = 134217728 from mul27, a_lt64, a_div_ind (by omega), a_add64]; omega
  · rw [v1613, h19, a_and, show 7 = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega

theorem elems_cl {R o : Nat} (hR : R < 8) (h2 : o + 4 ≤ 156416) (h4 : o % 4 = 0) : (eb h hρ r q).elems .cluster 4 1 (R * 2 ^ 24 + (1280 + o)) = some [wd (blk h hρ R) o] := by
  have loc {al o' : Nat} (h6 : o' < 156416) (h7 : 128 % al = 0) (h8 : o' % al = 0) : (eb h hρ r q).locate .cluster al (R * 2 ^ 24 + (1280 + o')) = some (sr (blk h hρ R) o') := by
    have g1 : (R * 2 ^ 24 + (1280 + o')) / W24 = R := by change _ / 2 ^ 24 = _; omega
    have g2 : (R * 2 ^ 24 + (1280 + o')) % W24 = 1280 + o' := by change _ % 2 ^ 24 = _; omega
    rw [h.locate_clu, g1, g2, ite_eq_left hR, shLoc_sr h6 h7 h8, show rw_ k (tb h hρ r q).1 = ρ from blk_row h hρ r]
    have : ctaOf k ρ R = blk h hρ R := by change _ = ctaOf k ρ (R % 8); rw [Nat.mod_eq_of_lt hR]
    rw [this]; rfl
  unfold Env.elems
  rw [loc (by omega) rfl (by omega)]
  have e : ∀ j ∈ List.range 4, (eb h hρ r q).locate .cluster 1 (R * 2 ^ 24 + (1280 + o) + 0 * 4 + j) = some (sr (blk h hρ R) (o + j)) := fun j hj => by
    have := List.mem_range.1 hj
    rw [show R * 2 ^ 24 + (1280 + o) + 0 * 4 + j = R * 2 ^ 24 + (1280 + (o + j)) by omega]; exact loc (by omega) (Nat.mod_one _) (Nat.mod_one _)
  simp only [Option.isSome_some, guard, Option.pure_def, ite_true, Option.bind_eq_bind, Option.bind_some, show List.range 1 = [0] from rfl, List.mapM_cons, List.mapM_nil, mapM_some e]
  rfl

end
end Lachesis.TopK
#print axioms Lachesis.TopK.elems_cl
