import Kernels.TopK.P2

/-! # RESCAN1's rounds: their arguments in one place; the prefix sums and the bin at the margin -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}

/-- What a round of RESCAN1 does not change: the part's start and length, the bin, the base of the bin's keys, whether the bin was probed, the part's first segment, the base of its scores, whether the bin's keys are not to be listed; and where the thread's two words of the cluster's sum lie. -/
structure RsP where
  (s n b0 bz pb g bs nl ca cb : Nat)
/-- The base of a part's scores. -/
def bsA (t : Thread k) (s : Nat) : Nat := (AluOp.add 64).apply [v43 k t, (AluOp.mulWide 32 false).apply [s, 2]]
/-- Whether a bin's keys are to be listed: the row is long, PROBE1 answered, the bin is a probed one. -/
def lgA (L st pb : Nat) : Nat := (AluOp.and 1).apply [(AluOp.and 1).apply [(AluOp.setp Cmp.gt 32 true).apply [L, 131071], st], pb]
/-- The arguments of the trees of a round, those of T12956 but the last, `c.nl`: `i` the round, `p` the pivot so far, `rm` how many are wanted, `c1` and `c2` the counts of the listed. -/
def rsA {α : Type} (t : Thread k) (c : RsP) (i p rm c1 c2 : Nat) (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α) : α :=
  f c.s c.n c.b0 c.bz c.pb i p rm c.bs ((AluOp.and 32).apply [c.n, 4294967292]) ((AluOp.add 32).apply [((AluOp.and 32).apply [c.n, 4294967292]), v2 k t]) c.g ((AluOp.add 32).apply [((AluOp.and 32).apply [c.n, 4294967292]), v2938 k t]) ((AluOp.sub 32).apply [(AluOp.add 32).apply [(AluOp.max 32 false).apply [(AluOp.add 32).apply [((AluOp.add 32).apply [((AluOp.and 32).apply [c.n, 4294967292]), v2 k t]), 1024], c.n], v2152 k t], ((AluOp.and 32).apply [c.n, 4294967292])]) ((AluOp.and 32).apply [((AluOp.add 32).apply [(AluOp.shr 32 false).apply [((AluOp.sub 32).apply [(AluOp.add 32).apply [(AluOp.max 32 false).apply [(AluOp.add 32).apply [((AluOp.add 32).apply [((AluOp.and 32).apply [c.n, 4294967292]), v2 k t]), 1024], c.n], v2152 k t], ((AluOp.and 32).apply [c.n, 4294967292])]), 10], 1]), 7]) ((AluOp.and 32).apply [((AluOp.add 32).apply [(AluOp.shr 32 false).apply [((AluOp.sub 32).apply [(AluOp.add 32).apply [(AluOp.max 32 false).apply [(AluOp.add 32).apply [((AluOp.add 32).apply [((AluOp.and 32).apply [c.n, 4294967292]), v2 k t]), 1024], c.n], v2152 k t], ((AluOp.and 32).apply [c.n, 4294967292])]), 10], 1]), 3]) ((AluOp.and 32).apply [((AluOp.add 32).apply [(AluOp.shr 32 false).apply [((AluOp.sub 32).apply [(AluOp.add 32).apply [(AluOp.max 32 false).apply [(AluOp.add 32).apply [((AluOp.add 32).apply [((AluOp.and 32).apply [c.n, 4294967292]), v2 k t]), 1024], c.n], v2152 k t], ((AluOp.and 32).apply [c.n, 4294967292])]), 10], 1]), 8388600]) ((AluOp.and 32).apply [((AluOp.add 32).apply [(AluOp.shr 32 false).apply [((AluOp.sub 32).apply [(AluOp.add 32).apply [(AluOp.max 32 false).apply [(AluOp.add 32).apply [((AluOp.add 32).apply [((AluOp.and 32).apply [c.n, 4294967292]), v2 k t]), 1024], c.n], v2152 k t], ((AluOp.and 32).apply [c.n, 4294967292])]), 10], 1]), 1]) c.ca c.cb c1 ((AluOp.not 1).apply [c.pb]) ((AluOp.add 64).apply [c.bs, v56 k t]) c2
/-- The same before the counts. -/
def rsD {α : Type} (t : Thread k) (c : RsP) (i p rm : Nat) (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α) : α :=
  f c.s c.n c.b0 c.bz c.pb i p rm c.bs ((AluOp.and 32).apply [c.n, 4294967292]) ((AluOp.add 32).apply [((AluOp.and 32).apply [c.n, 4294967292]), v2 k t]) c.g ((AluOp.add 32).apply [((AluOp.and 32).apply [c.n, 4294967292]), v2938 k t]) ((AluOp.sub 32).apply [(AluOp.add 32).apply [(AluOp.max 32 false).apply [(AluOp.add 32).apply [((AluOp.add 32).apply [((AluOp.and 32).apply [c.n, 4294967292]), v2 k t]), 1024], c.n], v2152 k t], ((AluOp.and 32).apply [c.n, 4294967292])]) ((AluOp.and 32).apply [((AluOp.add 32).apply [(AluOp.shr 32 false).apply [((AluOp.sub 32).apply [(AluOp.add 32).apply [(AluOp.max 32 false).apply [(AluOp.add 32).apply [((AluOp.add 32).apply [((AluOp.and 32).apply [c.n, 4294967292]), v2 k t]), 1024], c.n], v2152 k t], ((AluOp.and 32).apply [c.n, 4294967292])]), 10], 1]), 7]) ((AluOp.and 32).apply [((AluOp.add 32).apply [(AluOp.shr 32 false).apply [((AluOp.sub 32).apply [(AluOp.add 32).apply [(AluOp.max 32 false).apply [(AluOp.add 32).apply [((AluOp.add 32).apply [((AluOp.and 32).apply [c.n, 4294967292]), v2 k t]), 1024], c.n], v2152 k t], ((AluOp.and 32).apply [c.n, 4294967292])]), 10], 1]), 3]) ((AluOp.and 32).apply [((AluOp.add 32).apply [(AluOp.shr 32 false).apply [((AluOp.sub 32).apply [(AluOp.add 32).apply [(AluOp.max 32 false).apply [(AluOp.add 32).apply [((AluOp.add 32).apply [((AluOp.and 32).apply [c.n, 4294967292]), v2 k t]), 1024], c.n], v2152 k t], ((AluOp.and 32).apply [c.n, 4294967292])]), 10], 1]), 8388600]) ((AluOp.and 32).apply [((AluOp.add 32).apply [(AluOp.shr 32 false).apply [((AluOp.sub 32).apply [(AluOp.add 32).apply [(AluOp.max 32 false).apply [(AluOp.add 32).apply [((AluOp.add 32).apply [((AluOp.and 32).apply [c.n, 4294967292]), v2 k t]), 1024], c.n], v2152 k t], ((AluOp.and 32).apply [c.n, 4294967292])]), 10], 1]), 1]) c.ca c.cb ((AluOp.not 1).apply [c.pb]) ((AluOp.add 64).apply [c.bs, v56 k t])
section
variable {t : Thread k}
/-- After the last round. -/
def rsX (t : Thread k) (F : Nat) (c : RsP) (p rm c1 c2 : Nat) : Tree :=
  let pv := (AluOp.add 32).apply [p, AluOp.selp.apply [c.bz, 0, c.pb]]
  br c.nl (br (v2089 k t) (.act (.mapa (v6083 k t) (v2 k t)) fun a => .act (.st .cluster 4 (dis 32 ((AluOp.add 32).apply [a.getD 0 0, v2094 k t]) 0) [AluOp.selp.apply [1, 0, (AluOp.setp Cmp.lt 32 false).apply [(AluOp.add 32).apply [c1, c2], 2049]]]) fun _ => T14770 (t := t) F c.s c.n rm c.g c1 c2 pv)
    (T14770 (t := t) F c.s c.n rm c.g c1 c2 pv)) (T15295 (t := t) F c.s c.n rm c.g pv)

variable {c : RsP}
set_option maxRecDepth 100000 in
/-- **RESCAN1's first round begins with these arguments**, once it knows where its two words of the cluster's sum lie. -/
theorem T12855_eq (F s n b0 bz pb i p rm g lg bs : Nat) : T12855 (t := t) F s n b0 bz pb i p rm g lg bs =
    told (rA (AluOp.apply (.add 64) [v1610 k t, (AluOp.mulWide 32 false).apply [AluOp.apply (.or 32) [AluOp.apply (.shl 32) [v0 k t, 7], AluOp.apply (.shr 32 false) [v2 k t, 3]], 4]]) (AluOp.apply (.shl 32) [v0 k t, 7]) 528) (v1613 k t) fun a =>
    told (rA (v1610 k t) (AluOp.apply (.or 32) [AluOp.apply (.shl 32) [v0 k t, 8], AluOp.apply (.shr 32 false) [AluOp.apply (.or 32) [v2 k t, 1024], 3]]) 528) (v1613 k t) fun a1 =>
      rsA t ⟨s, n, b0, bz, pb, g, bs, AluOp.apply (.not 1) [lg], a, a1⟩ i p rm 0 0 (T12956 (t := t) F F) (AluOp.apply (.not 1) [lg]) := by
  unfold T12855 rsA; rfl

/-- What follows the cluster's sum of a round's table, from its second barrier on. -/
def rsS (t : Thread k) (F m : Nat) (c : RsP) (i p rm c1 c2 : Nat) : Tree := (((((((((((((rsA t c i p rm c1 c2 (T14632 (t := t) F (T12956 (t := t) F m)) c.nl).next []).next []).next []).next [0]).next [0]).next [0]).next [0]).next []).next [0]).next [0]).next [0]).next [0]).next []
theorem rs_arr0 {F m i p rm c1 c2 : Nat} : ∃ K, rsA t c i p rm c1 c2 (T14632 (t := t) F (T12956 (t := t) F m)) c.nl = .act (.bar 7784) K := ⟨_, rfl⟩
theorem rs_arr {F m i p rm c1 c2 : Nat} : ∃ K K', (rsA t c i p rm c1 c2 (T14632 (t := t) F (T12956 (t := t) F m)) c.nl).next [] = .act (.arr 7785) K ∧ K [] = .act (.await 7786) K' := ⟨_, _, rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem rsS_arr {F m i p rm c1 c2 : Nat} : ∃ K K', rsS t F m c i p rm c1 c2 = .act (.arr 7803) K ∧ K [] = .act (.await 7804) K' := ⟨_, _, rfl, rfl⟩
/-- The second of a round's two words of the cluster's sum. -/
def rsU (t : Thread k) (F m : Nat) (c : RsP) (i p rm c1 c2 : Nat) : Tree := sm1 7796 (dis 32 c.cb 0) (t.2.val % 32) (rsS t F m c i p rm c1 c2)
set_option maxRecDepth 100000 in
theorem T14632_next (F m i p rm c1 c2 : Nat) : (((rsA t c i p rm c1 c2 (T14632 (t := t) F (T12956 (t := t) F m)) c.nl).next []).next []).next [] = sm1 7788 (dis 32 c.ca 0) (t.2.val % 32) (rsU t F m c i p rm c1 c2) := by
  unfold rsU rsS rsA T14632; rfl
set_option maxRecDepth 100000 in
theorem rsS_next (F m i p rm c1 c2 : Nat) : ((rsS t F m c i p rm c1 c2).next []).next [] = pfT 7807 7810 7813 7816 7819 (t.2.val % 32) (v393 k t) (v398 k t) (v403 k t) (v408 k t) (v413 k t) (v416 k t)
    (dis 32 (v9521 k t) 528) (dis 32 (v418 k t) 400) fun a0 a1 x => rsA t c i p rm c1 c2 (T14681 (t := t) F (T12956 (t := t) F m)) a0 a1 x c.nl := by
  unfold rsS rsA T14632; rfl
set_option maxRecDepth 100000 in
theorem T14681_next (F m i p rm c1 c2 a0 a1 x : Nat) : (rsA t c i p rm c1 c2 (T14681 (t := t) F (T12956 (t := t) F m)) a0 a1 x c.nl).next [] = w0T 7833 7836 7839 7842 7845 (t.2.val % 32) (v393 k t) (v398 k t) (v403 k t) (v408 k t) (v413 k t) (v3548 k t)
    (dis 32 (v421 k t) 400) (rsA t c i p rm c1 c2 (T14709 (t := t) F (T12956 (t := t) F m)) a0 a1 x c.nl) := by
  unfold rsA T14681; rfl
set_option maxRecDepth 100000 in
theorem T14709_next (F m i p rm c1 c2 a0 a1 x : Nat) : (rsA t c i p rm c1 c2 (T14709 (t := t) F (T12956 (t := t) F m)) a0 a1 x c.nl).next [] = mgT (win k t) (v3578 k t) (dis 32 (v418 k t) 396) rm a0 a1 x
    (v3587 k t) (v1342 k t) (rsA t c i p rm c1 c2 (T14731 (t := t) F (T12956 (t := t) F m)) c.nl) := by
  unfold rsA T14709 T14715; rfl
/-- The place of a round's digit in the key. -/
def shT (pb i : Nat) : Nat := if AluOp.apply (.not 1) [pb] = 0 then AluOp.selp.apply [11, 0, AluOp.apply (.setp .eq 32 false) [i, 0]] else AluOp.selp.apply [21, AluOp.selp.apply [10, 0, AluOp.apply (.setp .eq 32 false) [i, 1]], AluOp.apply (.setp .eq 32 false) [i, 0]]
set_option maxRecDepth 100000 in
theorem T14741_next (F m i p rm c1 c2 u : Nat) : rsA t c i p rm c1 c2 (T14741 (t := t) F (T12956 (t := t) F m)) u c.nl = .act (.ld (.sp .shared) 4 2 (win k t + 1664)) fun a =>
    br (AluOp.apply (.setp .ne 32 false) [AluOp.apply (.add 32) [i, 1], AluOp.selp.apply [2, 3, c.pb]]) (rsX t F c (AluOp.apply (.or 32) [AluOp.apply (.shl 32) [a.getD 0 0, u], p]) (AluOp.apply (.sub 32) [rm, a.getD 1 0]) c1 c2)
      (rsA t c (AluOp.apply (.add 32) [i, 1]) (AluOp.apply (.or 32) [AluOp.apply (.shl 32) [a.getD 0 0, u], p]) (AluOp.apply (.sub 32) [rm, a.getD 1 0]) c1 c2 (T12956 (t := t) F m) c.nl) := by
  unfold rsX rsA T14741; rfl
set_option maxRecDepth 100000 in
/-- **A round ends**: the finder's words are read, the pivot takes its digit, and the round's number tells whether another follows. -/
theorem T14731_next (F m i p rm c1 c2 : Nat) : (rsA t c i p rm c1 c2 (T14731 (t := t) F (T12956 (t := t) F m)) c.nl).next [] = .act (.ld (.sp .shared) 4 2 (win k t + 1664)) fun a =>
    br (AluOp.apply (.setp .ne 32 false) [AluOp.apply (.add 32) [i, 1], AluOp.selp.apply [2, 3, c.pb]]) (rsX t F c (AluOp.apply (.or 32) [AluOp.apply (.shl 32) [a.getD 0 0, shT c.pb i], p]) (AluOp.apply (.sub 32) [rm, a.getD 1 0]) c1 c2)
      (rsA t c (AluOp.apply (.add 32) [i, 1]) (AluOp.apply (.or 32) [AluOp.apply (.shl 32) [a.getD 0 0, shT c.pb i], p]) (AluOp.apply (.sub 32) [rm, a.getD 1 0]) c1 c2 (T12956 (t := t) F m) c.nl) := by
  have e : (rsA t c i p rm c1 c2 (T14731 (t := t) F (T12956 (t := t) F m)) c.nl).next [] = br (AluOp.apply (.not 1) [c.pb]) (rsA t c i p rm c1 c2 (T14741 (t := t) F (T12956 (t := t) F m)) (AluOp.selp.apply [11, 0, AluOp.apply (.setp .eq 32 false) [i, 0]]) c.nl)
      (rsA t c i p rm c1 c2 (T14741 (t := t) F (T12956 (t := t) F m)) (AluOp.selp.apply [21, AluOp.selp.apply [10, 0, AluOp.apply (.setp .eq 32 false) [i, 1]], AluOp.apply (.setp .eq 32 false) [i, 0]]) c.nl) := by
    unfold rsA T14731; rfl
  rw [e]; unfold br shT; split <;> rw [T14741_next] <;> rfl
end

/-- Another round follows but after the last, the second or the third. -/
theorem rs_last {pb i : Nat} (hpb : pb < 2) (hi : i < 3) : AluOp.apply (.setp .ne 32 false) [AluOp.apply (.add 32) [i, 1], AluOp.selp.apply [2, 3, pb]] = ind (¬i + 1 = if pb = 1 then 2 else 3) := by
  interval_cases pb <;> interval_cases i <;> decide +kernel

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {r q : Nat} {c : RsP}
include h hρ

/-- Thread `q`'s two words of the cluster's sum of RESCAN1's table. -/
def rsc (r q s n b0 bz pb g bs nl : Nat) : RsP := ⟨s, n, b0, bz, pb, g, bs, nl, q % 8 * 2 ^ 24 + (1280 + (528 + 4 * (256 * r + q / 8))), q % 8 * 2 ^ 24 + (1280 + (528 + 4 * (256 * r + 128 + q / 8)))⟩

theorem T12855_mp {F s n b0 bz pb i p rm g lg bs : Nat} (hr : r < 8) (hq : q < 1024) : ∃ U, Mp (eb h hρ r q) (T12855 (t := tb h hρ r q) F s n b0 bz pb i p rm g lg bs) U ∧
    Mp (eb h hρ r q) U (rsA (tb h hρ r q) (rsc r q s n b0 bz pb g bs (AluOp.apply (.not 1) [lg])) i p rm 0 0 (T12956 (t := tb h hρ r q) F F) (AluOp.apply (.not 1) [lg])) := by
  have hw := win_r h hρ (q := q) hr
  have x2 := (half_ix hr hq).2
  have h2 : v2 k (tb h hρ r q) = q := th_val h hq
  have e7 : v1613 k (tb h hρ r q) = q % 8 := by rw [v1613, h2, a_and, show 7 = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hv0 : v0 k (tb h hρ r q) = r := blk_rk h hρ hr
  have g0 : v1610 k (tb h hρ r q) = win k (tb h hρ r q) + 1280 + 1099511627776 := win_gen (by omega)
  refine ⟨_, .inr ⟨_, _, _, q % 8 * 2 ^ 24 + (1280 + (528 + 4 * (256 * r + q / 8))), T12855_eq .., ?_, by omega, rfl⟩, .inr ⟨_, _, _, q % 8 * 2 ^ 24 + (1280 + (528 + 4 * (256 * r + 128 + q / 8))), rfl, ?_, by omega, rfl⟩⟩
  · rw [hv0, h2, e7, rA_half g0 (by omega) hr hq (by omega)]; exact mapa_own h hρ hr (by omega) (by omega)
  · rw [hv0, h2, x2, rA_eq g0 (by omega) (by omega) (by omega), e7]; exact mapa_own h hρ hr (by omega) (by omega)
/-- A round's two words, as `sum2` has them (`o = 528`, lines 7788 and 7796). -/
theorem rs_sum {F m s n b0 bz pb g bs nl i p rm c1 c2 : Nat} (hr : r < 8) (hq : q < 1024) : Mp (eb h hρ r q) ((((rsA (tb h hρ r q) (rsc r q s n b0 bz pb g bs nl) i p rm c1 c2 (T14632 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F m)) nl).next []).next []).next [])
      (sm1 7788 (q % 8 * 2 ^ 24 + (1280 + (528 + 4 * (256 * r + q / 8)))) (q % 32) (rsU (tb h hρ r q) F m (rsc r q s n b0 bz pb g bs nl) i p rm c1 c2)) ∧
    Mp (eb h hρ r q) (rsU (tb h hρ r q) F m (rsc r q s n b0 bz pb g bs nl) i p rm c1 c2) (sm1 7796 (q % 8 * 2 ^ 24 + (1280 + (528 + 4 * (256 * r + 128 + q / 8)))) (q % 32) (rsS (tb h hρ r q) F m (rsc r q s n b0 bz pb g bs nl) i p rm c1 c2)) := by
  have hl : (tb h hρ r q).2.val % 32 = q % 32 := by rw [show (tb h hρ r q).2.val = q from th_val h hq]
  constructor
  · refine .inl ?_
    refine (T14632_next (c := rsc r q s n b0 bz pb g bs nl) ..).trans ?_
    rw [hl]; unfold rsc; dsimp only; rw [dis0 (by omega)]
  · refine .inl ?_
    unfold rsU; rw [hl]; unfold rsc; dsimp only; rw [dis0 (by omega)]

/-- Thread `q`'s two bins of the table. -/
theorem tab_adr (hr : r < 8) (hq : q < 1024) : dis 32 (v9521 k (tb h hρ r q)) 528 = win k (tb h hρ r q) + (1280 + (528 + 4 * (2 * q))) := by
  have hw := win_r h hρ (q := q) hr
  have h2 : v2 k (tb h hρ r q) = q := th_val h hq
  have e : v9521 k (tb h hρ r q) = win k (tb h hρ r q) + 1280 + 8 * q := by rw [v9521, v1291, v1274, v1090, v50, v54, h2, a_shl, a_shl, show Nat.min (3 % 2 ^ 32) 32 = 3 from rfl, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl, a_add (x := win k _ + 1280), show ∀ x y, AluOp.apply (.sub 32) [x, y] = sb x y from fun _ _ => rfl, sb_eq (by omega) (by omega), a_add]; omega
  rw [e]; exact (disp (j := 528) (by omega)).trans (by omega)

set_option maxRecDepth 100000 in
/-- **A round of RESCAN1 after the cluster's sum**: three phases, to the barrier after which each thread reads the finder's words. -/
theorem rnd2 {F m' m i p rm c1 c2 x B b : Nat} {cf : Nat → RsP} {rd O D : Loc → Prop} {Fin : Mem → (Nat → Tree) → Prop} {H : Nat → Nat} {M : Mem} {Ts : Nat → Tree} (hr : r < 8) (Fr : Fr2 (blk h hρ r) 528 rd O) (hpl : ∀ l, O l → (M l).plain) (hs : cuH H 2048 ≤ 2 ^ 20) (hrm : rm ≤ 2 ^ 20) (hx : x < 2048) (hb : IsBin (cuH H) rm x)
    (hH : ∀ t < 2048, Holds4 M (blk h hρ r) (528 + 4 * t) (H t)) (hT : ∀ q < 1024, Ts q = ((rsS (tb h hρ r q) F m' (cf q) i p rm c1 c2).next []).next [])
    (next : ∀ M' Ts, (∀ l, O l → (M' l).plain) → Off2 (blk h hρ r) M M' → Mg2 (blk h hρ r) H x M' → (∀ q < 1024, Ts q = (rsA (tb h hρ r q) (cf q) i p rm c1 c2 (T14731 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F m')) (cf q).nl).next []) → Cta (eb h hρ r) (mem0 k d) (Given k) rd O D false (B + 9) Fin m (b + 3) M' Ts) :
    Cta (eb h hρ r) (mem0 k d) (Given k) rd O D false (B + 9) Fin (m + 3) b M Ts := by
  have hl (q : Nat) (hq : q < 1024) : (tb h hρ r q).2.val % 32 = q % 32 := by rw [show (tb h hρ r q).2.val = q from th_val h hq]
  have rg (q : Nat) (hq : q < 1024) := prb_regs h hρ hr hq
  refine pre2k h hρ (b := b) (n := m + 2) (B := B) (site := 7825) (o := 528) (H := H) (v1 := fun q => v393 k (tb h hρ r q)) (v2 := fun q => v398 k (tb h hρ r q)) (v3 := fun q => v403 k (tb h hρ r q)) (v4 := fun q => v408 k (tb h hρ r q)) (v5 := fun q => v413 k (tb h hρ r q)) (v6 := fun q => v416 k (tb h hρ r q))
    (Nx := fun q a0 a1 x => rsA (tb h hρ r q) (cf q) i p rm c1 c2 (T14681 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F m')) a0 a1 x (cf q).nl) hr Fr hpl hs hH
    (lnc_of (l := fun q => v47 k (tb h hρ r q)) (fun q hq => (rg q hq).1) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) (fun q hq => ?_) (fun q hq => tab_adr h hρ hr hq) (fun q hq => (rg q hq).2.2.2.1) (fun q hq => by rw [hT q hq, rsS_next, hl q hq]) (fun q _ a0 a1 x => ⟨_, rfl⟩) fun M1 T1 hp1 hf1 hw1 hT1 => ?_
  · beta_reduce; rw [v416, (rg q hq).1, a_ne]; exact ind_iff (by omega)
  refine pre2k0 h hρ (b := b + 1) (n := m + 1) (B := B) (site := 7850) (o := 528) (H := H) (v1 := fun q => v393 k (tb h hρ r q)) (v2 := fun q => v398 k (tb h hρ r q)) (v3 := fun q => v403 k (tb h hρ r q)) (v4 := fun q => v408 k (tb h hρ r q)) (v5 := fun q => v413 k (tb h hρ r q)) (v6 := fun q => v3548 k (tb h hρ r q))
    (Nx := fun q => rsA (tb h hρ r q) (cf q) i p rm c1 c2 (T14709 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F m')) (H (2 * q)) (H (2 * q + 1)) (cuH H (2 * q + 2) - cuH H (64 * (q / 32))) (cf q).nl) hr Fr hp1 hs hw1
    (lnc_of (l := fun q => v47 k (tb h hρ r q)) (fun q hq => (rg q hq).1) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) (fun q hq => ?_) (fun q hq => (rg q hq).2.2.2.2.1) (fun q hq => by rw [hT1 q hq, T14681_next, hl q hq]) (fun q _ => ⟨_, rfl⟩) fun M2 T2 hp2 hf2 hw2 hT2 => ?_
  · beta_reduce; rw [v3548, (rg q hq).2.1, a_ne]; exact ind_iff (by omega)
  refine mgn2k h hρ (b := b + 1 + 1) (n := m) (B := B + 5) (site := 7871) (o := 528) (H := H) (x := x) (rm := rm) (v6 := fun q => v3578 k (tb h hρ r q)) (ad := fun q => dis 32 (v418 k (tb h hρ r q)) 396) (i1 := fun q => v3587 k (tb h hρ r q)) (i0 := fun q => v1342 k (tb h hρ r q))
    (Nx := fun q => rsA (tb h hρ r q) (cf q) i p rm c1 c2 (T14731 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F m')) (cf q).nl) hr Fr hp2 hs hrm hx hb hw2 (fun q hq => ?_) (fun q hq _ => (rg q hq).2.2.2.2.2.1) (fun q hq => (rg q hq).2.2.2.2.2.2) (fun q hq => by rw [hT2 q hq, T14709_next]) (fun q _ => ⟨_, rfl⟩) fun M3 T3 hp3 hf3 hw3 hT3 => next M3 T3 hp3 ((hf1.trans hf2).trans hf3) hw3 hT3
  beta_reduce; rw [v3578, (rg q hq).2.1, a_eq]; exact ind_iff (by omega)

omit h hρ in
/-- What a thread goes on with when a round has ended, the pivot being `p'` and `rm'` still wanted. -/
def rsN (t : Thread k) (F m : Nat) (c : RsP) (i p' rm' c1 c2 : Nat) : Tree := if i + 1 = (if c.pb = 1 then 2 else 3) then rsX t F c p' rm' c1 c2 else rsA t c (i + 1) p' rm' c1 c2 (T12956 (t := t) F m) c.nl
omit h hρ in
theorem rsN_eq {t : Thread k} {F m i p rm c1 c2 : Nat} (hpb : c.pb < 2) (hi : i < 3) : (rsA t c i p rm c1 c2 (T14731 (t := t) F (T12956 (t := t) F m)) c.nl).next [] = .act (.ld (.sp .shared) 4 2 (win k t + 1664)) fun a =>
    rsN t F m c i (AluOp.apply (.or 32) [AluOp.apply (.shl 32) [a.getD 0 0, shT c.pb i], p]) (AluOp.apply (.sub 32) [rm, a.getD 1 0]) c1 c2 := by
  rw [T14731_next, rs_last hpb hi]
  refine congrArg (Tree.act _) (funext fun a => ?_)
  rw [show AluOp.apply (.add 32) [i, 1] = i + 1 by rw [a_add]; omega]
  unfold rsN
  by_cases hc : i + 1 = if c.pb = 1 then 2 else 3
  · rw [ite_eq_left hc]; exact br_not (not_not.2 hc) _ _
  · rw [ite_eq_right hc]; exact br_yes hc _ _

/-- **Each thread takes the digit.** -/
theorem Lw.rsE {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {n F m i p rm c1 c2 x : Nat} {H : Nat → Nat} {es : List Eff} (hr : r < 8) (hpb : c.pb < 2) (hi : i < 3) (hx : x < 2048) (hs : cuH H 2048 ≤ 2 ^ 20) (hrm : rm ≤ 2 ^ 20) (hb : IsBin (cuH H) rm x) (hM : Mg2 (blk h hρ r) H x M)
    (hrd : ∀ l, l ∈ wd (blk h hρ r) 384 ∨ l ∈ wd (blk h hρ r) 388 → rd q l ∧ ∀ y ∈ es, l ∉ y.locs)
    (hK : Lw (eb h hρ r) M rd q Q n es (rsN (tb h hρ r q) F m c i (AluOp.apply (.or 32) [AluOp.apply (.shl 32) [x, shT c.pb i], p]) (rm - (cuH H 2048 - cuH H (x + 1))) c1 c2)) :
    Lw (eb h hρ r) M rd q Q (n + 1) es ((rsA (tb h hρ r q) c i p rm c1 c2 (T14731 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F m)) c.nl).next []) := by
  have hw := win_r h hρ (q := q) hr
  unfold IsBin at hb
  rw [rsN_eq hpb hi]
  refine Lw.ldR h hρ (o := 384) (m := 2) (x := fun i => if i = 0 then x else cuH H 2048 - cuH H (x + 1)) (by omega) (by omega) (by omega) (by omega) (fun i hi => ?_) (fun i hi l hl => ?_) ?_
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact ⟨hM.w0, by simp; omega⟩
    · exact ⟨hM.w1, by simp; omega⟩
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact hrd l (.inl hl)
    · exact hrd l (.inr hl)
  · have e2 : AluOp.apply (.sub 32) [rm, cuH H 2048 - cuH H (x + 1)] = rm - (cuH H 2048 - cuH H (x + 1)) := sb_eq (by omega) (by omega)
    simp only [show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, ite_true, one_ne_zero, ite_false, e2]
    exact hK
omit h hρ in
/-- Whatever the digit. -/
theorem Free.rsE {e : Env Reg Loc} {M1 : Mem} {I1 R A : Loc → Prop} {y : Fp} {B0 r0 : Nat} {t : Thread k} {F m i p rm c1 c2 : Nat} (hpb : c.pb < 2) (hi : i < 3) (hK : ∀ p' rm', Free e M1 I1 R A y B0 r0 (rsN t F m c i p' rm' c1 c2)) :
    Free e M1 I1 R A y B0 r0 ((rsA t c i p rm c1 c2 (T14731 (t := t) F (T12956 (t := t) F m)) c.nl).next []) := by
  rw [rsN_eq hpb hi]; exact .inr (.inl ⟨trivial, fun _ _ => hK _ _⟩)
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.rnd2
