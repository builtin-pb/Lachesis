import Kernels.TopK.H5

/-! # The loops over the staged scores, in one form -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}

abbrev cvS : AluOp := .fcvt (CvtSrc.flt Float.f32) Float.f16 1 1 Float.Mode.rn false false false
/-- The bin as the text computes it, of the half `y`. -/
def scB (y : Nat) : Nat := (AluOp.cvt 32 16 false).apply [(AluOp.shr 16 false).apply [AluOp.selp.apply [(AluOp.not 16).apply [nan1 y], (AluOp.or 16).apply [nan1 y, 32768], (AluOp.setp Cmp.lt 16 true).apply [nan1 y, 0]], 6]]
/-- The exact key of the score `u`. -/
def k16 (u : Nat) : Nat := kx ((AluOp.shl 32).apply [u, 16])

theorem disI {x y : Nat} {i : Int} (h : (x : Int) + i = y) (hy : y < 2 ^ 32) : dis 32 x i = y := by
  unfold dis; rw [h]; exact ofInt_nat hy

section
variable {t : Thread k}
/-- A round of such a loop, one visit put before the others. -/
theorem vstep {E : Nat → Nat → Tree → Tree} {A : Nat → Nat} {q m n j tst adr : Nat} {Er : List Nat → Tree → Tree} {X Y : Tree} (h1 : tst = ind (m ≤ q + 1024 * j)) (h2 : adr = A j) (h3 : ∀ a K, Er a K = E j (a.getD 0 0) K) (hX : X = vT E A q m Y n (j + 1)) :
    br tst (.act (.ld (.sp .shared) 2 1 adr) fun a => Er a X) Y = vT E A q m Y (n + 1) j := by
  rw [vT, h1, h2, ← hX]; exact congrArg₂ (br _) (congrArg (Tree.act _) (funext fun a => h3 a X)) rfl
theorem tst0 {q n1 v : Nat} (h2 : v = q) (hn : n1 < 2 ^ 32) (hq : q < 1024) : (AluOp.setp Cmp.le 32 false).apply [n1, v] = ind (min n1 16384 ≤ q + 1024 * 0) := by
  subst h2; rw [a_leu]; exact ind_iff (by omega)
theorem minU {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : (AluOp.min 32 false).apply [x, y] = min x y := by
  simp only [AluOp.apply, Cmp.on, Cmp.test, Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, decide_eq_true_eq]
  split <;> omega
theorem tstj {q n1 v v0 i j : Nat} (h2 : v0 = q) (hn : n1 < 2 ^ 32) (hq : q < 1024) (hv : v = (AluOp.or 32).apply [v0, i]) (hi : i = 1024 * j) (hj : j < 16) (_ : 0 < j) : (AluOp.setp Cmp.ge 32 false).apply [v, (AluOp.min 32 false).apply [n1, 16384]] = ind (min n1 16384 ≤ q + 1024 * j) := by
  subst h2 hi
  have e : v = v0 + 1024 * j := by
    rw [hv, a_or, Nat.or_comm, Nat.mul_comm 1024 j, show 1024 = 2 ^ 10 from rfl, or_add (by omega)]; omega
  rw [e, minU hn (by decide), show (AluOp.setp Cmp.ge 32 false).apply [v0 + 1024 * j, min n1 16384] = ind (min n1 16384 % 2 ^ 32 ≤ (v0 + 1024 * j) % 2 ^ 32) from a_geu ..]; exact ind_iff (by omega)
/-- PROBE1's turn: a score of the bin is counted in its sub-bin. -/
def pbE (z b1 bz : Nat) (_ u : Nat) (K : Tree) : Tree := .act (.pick cvS [(AluOp.shl 32).apply [u, 16]]) fun y => br ((AluOp.setp Cmp.ne 32 false).apply [b1, scB (y.getD 0 0)]) (.act (.atom (.alu (.add 32)) (dis 32 ((AluOp.add 32).apply [z, (AluOp.and 32).apply [(AluOp.shr 32 false).apply [(AluOp.sub 32).apply [k16 u, bz], 9], 8388604]]) 148096) 1) fun _ => K) K
set_option maxRecDepth 100000 in
theorem T10934_eq {F m L s n b0 rm bz g i n1 q p0 : Nat} (h2 : v2 k t = q) (hq : q < 1024) (hn1 : n1 = ((AluOp.sub 32).apply [n, (AluOp.shl 32).apply [i, 14]])) (hn : n1 < 2 ^ 32) (hp : p0 = ((AluOp.add 32).apply [(AluOp.add 32).apply [win k t + 1280, (AluOp.shl 32).apply [i, 15]], v1342 k t]) + 17024) (hp0 : p0 + 65536 < 2 ^ 32) :
    T10934 (t := t) F (m + 1) L s n b0 rm bz g i = .tau (vT (pbE (win k t + 1280) b0 bz) (fun j => p0 + 2048 * j) q (min n1 16384) (T11367 (t := t) F (T10934 (t := t) F m) L s n b0 rm bz g i) 16 0) := by
  subst hn1 hp
  let Er (a : List Nat) (K : Tree) : Tree := .act (.pick cvS [(AluOp.shl 32).apply [a.getD 0 0, 16]]) fun a1 => br ((AluOp.setp Cmp.ne 32 false).apply [b0, scB (a1.getD 0 0)]) (.act (.atom (.alu (.add 32)) (dis 32 ((AluOp.add 32).apply [win k t + 1280, (AluOp.and 32).apply [(AluOp.shr 32 false).apply [(AluOp.sub 32).apply [k16 (a.getD 0 0), bz], 9], 8388604]]) 148096) 1) fun _ => K) K
  let Y := T11367 (t := t) F (T10934 (t := t) F m) L s n b0 rm bz g i
  refine congrArg Tree.tau ?_
  refine vstep (n := 15) (j := 0) (tst := (AluOp.setp Cmp.le 32 false).apply [((AluOp.sub 32).apply [n, (AluOp.shl 32).apply [i, 14]]), v2 k t]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [win k t + 1280, (AluOp.shl 32).apply [i, 15]], v1342 k t]) 17024) (Er := Er) (X := T10962 (t := t) F (T10934 (t := t) F m) L s n b0 rm bz ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [n, (AluOp.shl 32).apply [i, 14]]), 16384]) g i) (Y := Y) (tst0 h2 hn hq) (disI (by push_cast; omega) (by omega)) (fun _ _ => rfl) ?_
  refine vstep (n := 14) (j := 1) (tst := (AluOp.setp Cmp.ge 32 false).apply [v1104 k t, (AluOp.min 32 false).apply [((AluOp.sub 32).apply [n, (AluOp.shl 32).apply [i, 14]]), 16384]]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [win k t + 1280, (AluOp.shl 32).apply [i, 15]], v1342 k t]) 19072) (Er := Er) (X := T10989 (t := t) F (T10934 (t := t) F m) L s n b0 rm bz ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [n, (AluOp.shl 32).apply [i, 14]]), 16384]) g i) (Y := Y) (tstj (i := 1024) h2 hn hq rfl (by omega) (by omega) (by omega)) (disI (by push_cast; omega) (by omega)) (fun _ _ => rfl) ?_
  refine vstep (n := 13) (j := 2) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9022 k t, (AluOp.min 32 false).apply [((AluOp.sub 32).apply [n, (AluOp.shl 32).apply [i, 14]]), 16384]]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [win k t + 1280, (AluOp.shl 32).apply [i, 15]], v1342 k t]) 21120) (Er := Er) (X := T11016 (t := t) F (T10934 (t := t) F m) L s n b0 rm bz ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [n, (AluOp.shl 32).apply [i, 14]]), 16384]) g i) (Y := Y) (tstj (i := 2048) h2 hn hq rfl (by omega) (by omega) (by omega)) (disI (by push_cast; omega) (by omega)) (fun _ _ => rfl) ?_
  refine vstep (n := 12) (j := 3) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9023 k t, (AluOp.min 32 false).apply [((AluOp.sub 32).apply [n, (AluOp.shl 32).apply [i, 14]]), 16384]]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [win k t + 1280, (AluOp.shl 32).apply [i, 15]], v1342 k t]) 23168) (Er := Er) (X := T11043 (t := t) F (T10934 (t := t) F m) L s n b0 rm bz ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [n, (AluOp.shl 32).apply [i, 14]]), 16384]) g i) (Y := Y) (tstj (i := 3072) h2 hn hq rfl (by omega) (by omega) (by omega)) (disI (by push_cast; omega) (by omega)) (fun _ _ => rfl) ?_
  refine vstep (n := 11) (j := 4) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9024 k t, (AluOp.min 32 false).apply [((AluOp.sub 32).apply [n, (AluOp.shl 32).apply [i, 14]]), 16384]]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [win k t + 1280, (AluOp.shl 32).apply [i, 15]], v1342 k t]) 25216) (Er := Er) (X := T11070 (t := t) F (T10934 (t := t) F m) L s n b0 rm bz ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [n, (AluOp.shl 32).apply [i, 14]]), 16384]) g i) (Y := Y) (tstj (i := 4096) h2 hn hq rfl (by omega) (by omega) (by omega)) (disI (by push_cast; omega) (by omega)) (fun _ _ => rfl) ?_
  refine vstep (n := 10) (j := 5) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9025 k t, (AluOp.min 32 false).apply [((AluOp.sub 32).apply [n, (AluOp.shl 32).apply [i, 14]]), 16384]]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [win k t + 1280, (AluOp.shl 32).apply [i, 15]], v1342 k t]) 27264) (Er := Er) (X := T11097 (t := t) F (T10934 (t := t) F m) L s n b0 rm bz ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [n, (AluOp.shl 32).apply [i, 14]]), 16384]) g i) (Y := Y) (tstj (i := 5120) h2 hn hq rfl (by omega) (by omega) (by omega)) (disI (by push_cast; omega) (by omega)) (fun _ _ => rfl) ?_
  refine vstep (n := 9) (j := 6) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9026 k t, (AluOp.min 32 false).apply [((AluOp.sub 32).apply [n, (AluOp.shl 32).apply [i, 14]]), 16384]]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [win k t + 1280, (AluOp.shl 32).apply [i, 15]], v1342 k t]) 29312) (Er := Er) (X := T11124 (t := t) F (T10934 (t := t) F m) L s n b0 rm bz ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [n, (AluOp.shl 32).apply [i, 14]]), 16384]) g i) (Y := Y) (tstj (i := 6144) h2 hn hq rfl (by omega) (by omega) (by omega)) (disI (by push_cast; omega) (by omega)) (fun _ _ => rfl) ?_
  refine vstep (n := 8) (j := 7) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9027 k t, (AluOp.min 32 false).apply [((AluOp.sub 32).apply [n, (AluOp.shl 32).apply [i, 14]]), 16384]]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [win k t + 1280, (AluOp.shl 32).apply [i, 15]], v1342 k t]) 31360) (Er := Er) (X := T11151 (t := t) F (T10934 (t := t) F m) L s n b0 rm bz ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [n, (AluOp.shl 32).apply [i, 14]]), 16384]) g i) (Y := Y) (tstj (i := 7168) h2 hn hq rfl (by omega) (by omega) (by omega)) (disI (by push_cast; omega) (by omega)) (fun _ _ => rfl) ?_
  refine vstep (n := 7) (j := 8) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9028 k t, (AluOp.min 32 false).apply [((AluOp.sub 32).apply [n, (AluOp.shl 32).apply [i, 14]]), 16384]]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [win k t + 1280, (AluOp.shl 32).apply [i, 15]], v1342 k t]) 33408) (Er := Er) (X := T11178 (t := t) F (T10934 (t := t) F m) L s n b0 rm bz ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [n, (AluOp.shl 32).apply [i, 14]]), 16384]) g i) (Y := Y) (tstj (i := 8192) h2 hn hq rfl (by omega) (by omega) (by omega)) (disI (by push_cast; omega) (by omega)) (fun _ _ => rfl) ?_
  refine vstep (n := 6) (j := 9) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9029 k t, (AluOp.min 32 false).apply [((AluOp.sub 32).apply [n, (AluOp.shl 32).apply [i, 14]]), 16384]]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [win k t + 1280, (AluOp.shl 32).apply [i, 15]], v1342 k t]) 35456) (Er := Er) (X := T11205 (t := t) F (T10934 (t := t) F m) L s n b0 rm bz ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [n, (AluOp.shl 32).apply [i, 14]]), 16384]) g i) (Y := Y) (tstj (i := 9216) h2 hn hq rfl (by omega) (by omega) (by omega)) (disI (by push_cast; omega) (by omega)) (fun _ _ => rfl) ?_
  refine vstep (n := 5) (j := 10) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9030 k t, (AluOp.min 32 false).apply [((AluOp.sub 32).apply [n, (AluOp.shl 32).apply [i, 14]]), 16384]]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [win k t + 1280, (AluOp.shl 32).apply [i, 15]], v1342 k t]) 37504) (Er := Er) (X := T11232 (t := t) F (T10934 (t := t) F m) L s n b0 rm bz ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [n, (AluOp.shl 32).apply [i, 14]]), 16384]) g i) (Y := Y) (tstj (i := 10240) h2 hn hq rfl (by omega) (by omega) (by omega)) (disI (by push_cast; omega) (by omega)) (fun _ _ => rfl) ?_
  refine vstep (n := 4) (j := 11) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9031 k t, (AluOp.min 32 false).apply [((AluOp.sub 32).apply [n, (AluOp.shl 32).apply [i, 14]]), 16384]]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [win k t + 1280, (AluOp.shl 32).apply [i, 15]], v1342 k t]) 39552) (Er := Er) (X := T11259 (t := t) F (T10934 (t := t) F m) L s n b0 rm bz ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [n, (AluOp.shl 32).apply [i, 14]]), 16384]) g i) (Y := Y) (tstj (i := 11264) h2 hn hq rfl (by omega) (by omega) (by omega)) (disI (by push_cast; omega) (by omega)) (fun _ _ => rfl) ?_
  refine vstep (n := 3) (j := 12) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9032 k t, (AluOp.min 32 false).apply [((AluOp.sub 32).apply [n, (AluOp.shl 32).apply [i, 14]]), 16384]]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [win k t + 1280, (AluOp.shl 32).apply [i, 15]], v1342 k t]) 41600) (Er := Er) (X := T11286 (t := t) F (T10934 (t := t) F m) L s n b0 rm bz ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [n, (AluOp.shl 32).apply [i, 14]]), 16384]) g i) (Y := Y) (tstj (i := 12288) h2 hn hq rfl (by omega) (by omega) (by omega)) (disI (by push_cast; omega) (by omega)) (fun _ _ => rfl) ?_
  refine vstep (n := 2) (j := 13) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9033 k t, (AluOp.min 32 false).apply [((AluOp.sub 32).apply [n, (AluOp.shl 32).apply [i, 14]]), 16384]]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [win k t + 1280, (AluOp.shl 32).apply [i, 15]], v1342 k t]) 43648) (Er := Er) (X := T11313 (t := t) F (T10934 (t := t) F m) L s n b0 rm bz ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [n, (AluOp.shl 32).apply [i, 14]]), 16384]) g i) (Y := Y) (tstj (i := 13312) h2 hn hq rfl (by omega) (by omega) (by omega)) (disI (by push_cast; omega) (by omega)) (fun _ _ => rfl) ?_
  refine vstep (n := 1) (j := 14) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9034 k t, (AluOp.min 32 false).apply [((AluOp.sub 32).apply [n, (AluOp.shl 32).apply [i, 14]]), 16384]]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [win k t + 1280, (AluOp.shl 32).apply [i, 15]], v1342 k t]) 45696) (Er := Er) (X := T11340 (t := t) F (T10934 (t := t) F m) L s n b0 rm bz ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [n, (AluOp.shl 32).apply [i, 14]]), 16384]) g i) (Y := Y) (tstj (i := 14336) h2 hn hq rfl (by omega) (by omega) (by omega)) (disI (by push_cast; omega) (by omega)) (fun _ _ => rfl) ?_
  refine vstep (n := 0) (j := 15) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9035 k t, (AluOp.min 32 false).apply [((AluOp.sub 32).apply [n, (AluOp.shl 32).apply [i, 14]]), 16384]]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [win k t + 1280, (AluOp.shl 32).apply [i, 15]], v1342 k t]) 47744) (Er := Er) (X := Y) (Y := Y) (tstj (i := 15360) h2 hn hq rfl (by omega) (by omega) (by omega)) (disI (by push_cast; omega) (by omega)) (fun _ _ => rfl) ?_
  rfl
end

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {r q : Nat}
include h hρ

/-- A loop over the stages, each sixteen visits, run. -/
theorem Lw.vloop {lp : Nat → Nat → Tree} {Z : Tree} {E : Nat → Nat → Nat → Tree → Tree} {g : Nat → Nat → List Eff} {Pd : List Eff → Prop} {L c0 n0 : Nat} (hq : q < 1024) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19)
    (hlp : ∀ m, ∀ i < sg L r, lp (m + 1) i = .tau (TopK.vT (E i) (fun j => win k (tb h hρ r q) + (1280 + (17024 + 2 * (16384 * i + q))) + 2048 * j) q (min (ln L r - 16384 * i) 16384) (if i + 1 = sg L r then Z else lp m (i + 1)) 16 0))
    (hM : S3 k d h hρ L r M) (hPd : ∀ es p x, p < ln L r → Pd es → Pd (es ++ g p x)) (hrd : ∀ l, Ixs k d h hρ L r l → rd q l ∧ ∀ es, Pd es → ∀ x ∈ es, l ∉ x.locs)
    (hE : ∀ i < 4, ∀ j < 16, 16384 * i + 1024 * j + q < ln L r → ∀ n' es X, Pd es → (∀ x < 2 ^ 32, Lw (eb h hρ r) M rd q Q n' (es ++ g (16384 * i + 1024 * j + q) x) X) → Lw (eb h hρ r) M rd q Q (n' + c0) es (E i j (val k d ρ L (TopK.st L r + (16384 * i + 1024 * j + q))) X))
    (hZ : ∀ es, Pd es → Vs g (vz (sg L r) (ln L r) q) es → Lw (eb h hρ r) M rd q Q n0 es Z) :
    ∀ (m' i : Nat) (l : List Nat) (es : List Eff) (F : Nat), i + (m' + 1) = sg L r → m' + 1 ≤ F → Pd es → Vs g l es → l = vz i (ln L r) q → Lw (eb h hρ r) M rd q Q (n0 + (16 * c0 + 17) * (m' + 1)) es (lp F i) := by
  have h4 := sg_le (r := r) hL2.2
  intro m'
  induction m' with
  | zero => ?_
  | succ m' ih => ?_
  all_goals
    intro i l es F hm hF hP hs hl
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rw [hlp F i (by omega)]
    have e1 : vz (i + 1) (ln L r) q = l ++ sg1 (ln L r) i q 0 := by rw [hl]; unfold vz; rw [List.range_succ, List.flatMap_append]; simp
    have hno : ∀ p ∈ l, p ∉ sg1 (ln L r) i q 0 := fun p hp h3 => by
      rw [hl] at hp; obtain ⟨_, _, _, _, _, h1⟩ := vz_mem.1 hp; obtain ⟨_, _, _, h2⟩ := sg1_mem.1 h3; omega
    have rt {n1 : Nat} {X : Tree} (hX : ∀ es, Pd es → Vs g (vz (i + 1) (ln L r) q) es → Lw (eb h hρ r) M rd q Q n1 es X) : Lw (eb h hρ r) M rd q Q (n1 + (16 * c0 + 17)) es (.tau (TopK.vT (E i) (fun j => win k (tb h hρ r q) + (1280 + (17024 + 2 * (16384 * i + q))) + 2048 * j) q (min (ln L r - 16384 * i) 16384) X 16 0)) := by
      refine .tau (n := n1 + (16 * c0 + 16)) ((Lw.vT h hρ (c0 := c0) (n0 := n1) hq (by omega) (fun j _ => by ring) rfl hM hPd hrd (hE i (by omega)) 16 0 l es rfl hP hs hno fun es' hP' hs' => hX es' hP' (by rw [e1]; exact hs')).mono (by ring_nf; omega))
  · rw [ite_eq_left (by omega)]
    exact (rt (n1 := n0) fun es' hP' hs' => hZ es' hP' (by rwa [show sg L r = i + 1 by omega])).mono (by omega)
  · rw [ite_eq_right (by omega)]
    exact (rt (n1 := n0 + (16 * c0 + 17) * (m' + 1)) fun es' hP' hs' => ih (i + 1) _ es' F (by omega) (by omega) hP' hs' rfl).mono (by ring_nf; omega)

/-- And whatever its thread is told: each turn takes `c1` at most of what it may add to the counted word. -/
theorem Free.vloop {M1 : Mem} {I1 R A : Loc → Prop} {x : Fp} {B c1 r0 : Nat} {L : Nat} {lp : Nat → Nat → Tree} {Z : Tree} {E : Nat → Nat → Nat → Tree → Tree}
    (hlp : ∀ m, ∀ i < sg L r, lp (m + 1) i = .tau (TopK.vT (E i) (fun j => win k (tb h hρ r q) + (1280 + (17024 + 2 * (16384 * i + q))) + 2048 * j) q (min (ln L r - 16384 * i) 16384) (if i + 1 = sg L r then Z else lp m (i + 1)) 16 0)) (h0 : ∀ i, lp 0 i = .more)
    (hE : ∀ i j u r' X, Free (eb h hρ r q) M1 I1 R A x B r' X → Free (eb h hρ r q) M1 I1 R A x B (r' + c1) (E i j u X)) (hZ : Free (eb h hρ r q) M1 I1 R A x B r0 Z) :
    ∀ m i, i < sg L r → Free (eb h hρ r q) M1 I1 R A x B (r0 + 16 * c1 * (sg L r - i)) (lp m i) := by
  have hv {i : Nat} {a : Nat → Nat} {m r1 : Nat} {X : Tree} (hX : Free (eb h hρ r q) M1 I1 R A x B r1 X) : ∀ n j, Free (eb h hρ r q) M1 I1 R A x B (r1 + n * c1) (TopK.vT (E i) a q m X n j) := by
    intro n
    induction n with
    | zero => exact fun _ => hX.up (by omega)
    | succ n ih => exact fun j => Free.br' (fun _ => .inr (.inl ⟨trivial, fun _ _ => (hE _ _ _ _ _ (ih _)).up (by rw [Nat.succ_mul]; omega)⟩)) fun _ => hX.up (by omega)
  intro m
  induction m with
  | zero => intro i _; rw [h0]; trivial
  | succ m ih =>
    intro i hi
    rw [hlp m i hi]
    obtain ⟨w, hw⟩ : ∃ w, sg L r - i = w + 1 := ⟨sg L r - i - 1, by omega⟩
    refine Free.up ?_ (hv (r1 := r0 + 16 * c1 * w) (m := min (ln L r - 16384 * i) 16384) (a := fun j => win k (tb h hρ r q) + (1280 + (17024 + 2 * (16384 * i + q))) + 2048 * j) ?_ 16 0 : Free _ _ _ _ _ _ _ _ (.tau _))
    · rw [hw]; ring_nf; omega
    · split
      · exact hZ.up (by omega)
      · have := ih (i + 1) (by omega)
        rwa [show sg L r - (i + 1) = w by omega] at this

/-- The visits from stage `i` on. -/
def vzR (s n q i : Nat) : List Nat := (List.range (s - i)).flatMap fun e => sg1 n (i + e) q 0
omit h hρ in
theorem vzR_zero {s n q : Nat} : vzR s n q 0 = vz s n q := by unfold vzR vz; simp
omit h hρ in
theorem vzR_step {s n q i : Nat} (hi : i < s) : vzR s n q i = sg1 n i q 0 ++ vzR s n q (i + 1) := by
  unfold vzR
  rw [show s - i = (s - (i + 1)) + 1 by omega, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  congr 1
  refine List.flatMap_congr fun e _ => ?_
  rw [show i + e.succ = i + 1 + e by omega]

/-- And where the threads are told the scores that they load: the turn at place `p` takes `w p` of what the thread may add. -/
theorem Free.vloopK {I1 R A : Loc → Prop} {x : Fp} {B r0 : Nat} {L : Nat} {w : Nat → Nat} {lp : Nat → Nat → Tree} {Z : Tree} {E : Nat → Nat → Nat → Tree → Tree} (hq : q < 1024) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19)
    (hlp : ∀ m, ∀ i < sg L r, lp (m + 1) i = .tau (TopK.vT (E i) (fun j => win k (tb h hρ r q) + (1280 + (17024 + 2 * (16384 * i + q))) + 2048 * j) q (min (ln L r - 16384 * i) 16384) (if i + 1 = sg L r then Z else lp m (i + 1)) 16 0)) (h0 : ∀ i, lp 0 i = .more)
    (hM : S3 k d h hρ L r M) (hI : ∀ l, Ixs k d h hρ L r l → I1 l)
    (hE : ∀ i < 4, ∀ j < 16, ∀ r' X, 16384 * i + 1024 * j + q < ln L r → Free (eb h hρ r q) M I1 R A x B r' X → Free (eb h hρ r q) M I1 R A x B (r' + w (16384 * i + 1024 * j + q)) (E i j (val k d ρ L (TopK.st L r + (16384 * i + 1024 * j + q))) X)) (hZ : Free (eb h hρ r q) M I1 R A x B r0 Z) :
    ∀ m i, i < sg L r → Free (eb h hρ r q) M I1 R A x B (r0 + ((vzR (sg L r) (ln L r) q i).map w).sum) (lp m i) := by
  have h4 := sg_le (r := r) hL2.2
  have hv {i r1 : Nat} {X : Tree} (hi : i < sg L r) (hX : Free (eb h hρ r q) M I1 R A x B r1 X) : ∀ n j, n + j = 16 → Free (eb h hρ r q) M I1 R A x B (r1 + ((sg1 (ln L r) i q j).map w).sum) (TopK.vT (E i) (fun j => win k (tb h hρ r q) + (1280 + (17024 + 2 * (16384 * i + q))) + 2048 * j) q (min (ln L r - 16384 * i) 16384) X n j) := by
    intro n
    induction n with
    | zero => exact fun _ _ => hX.up (by omega)
    | succ n ih =>
      intro j hj
      refine Free.br' (fun hc => .inr (.inl ⟨trivial, fun as ha => ?_⟩)) fun _ => hX.up (by omega)
      have hc := ind_eq.1 hc
      have hp1 : 16384 * i + 1024 * j + q < ln L r := by omega
      obtain ⟨g1, g2⟩ := staged1 h hρ (ps := []) hM (p := 16384 * i + 1024 * j + q) (by omega)
      have he : (eb h hρ r q).elems (.sp .shared) 2 1 (win k (tb h hρ r q) + (1280 + (17024 + 2 * (16384 * i + q))) + 2048 * j) = some [hw (blk h hρ r) (17024 + 2 * (16384 * i + 1024 * j + q))] := by
        rw [h.elems_sr _ (o := 17024 + 2 * (16384 * i + 1024 * j + q)) (by omega) (by omega) rfl (by omega) (by omega)]; simp only [hw, Nat.mul_zero, Nat.add_zero, List.range_one, List.map_cons, List.map_nil]; try simp
        try exact fun _ _ => rfl
      have e := ha.2 _ he fun fp hf l hl => by rw [List.mem_singleton.1 hf] at hl; exact hI l (g2 l hl)
      rw [List.mapM_cons, List.mapM_nil, g1] at e
      obtain rfl : [val k d ρ L (TopK.st L r + (16384 * i + 1024 * j + q))] = as := by simpa using e
      rw [sg1_step (show j < 16 by omega) hp1, List.map_cons, List.sum_cons]
      exact (hE i (by omega) j (by omega) _ _ hp1 (ih (j + 1) (by omega))).up (by omega)
  intro m
  induction m with
  | zero => intro i _; rw [h0]; trivial
  | succ m ih =>
    intro i hi
    rw [hlp m i hi]
    refine Free.up ?_ (hv (r1 := r0 + ((vzR (sg L r) (ln L r) q (i + 1)).map w).sum) hi ?_ 16 0 rfl : Free _ _ _ _ _ _ _ _ (.tau _))
    · rw [vzR_step hi, List.map_append, List.sum_append]; omega
    · split
      · exact hZ.up (by omega)
      · exact ih (i + 1) (by omega)
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.Free.vloopK
#print axioms Lachesis.TopK.Lw.vloop
#print axioms Lachesis.TopK.T10934_eq
