import Kernels.TopK.R6

/-! # The turns over the back list, run -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

/-- The places of the back list that thread `q` goes to. -/
def bkl (E q : Nat) : List Nat := (if q < E then [q] else []) ++ if q + 1024 < E then [q + 1024] else []
theorem bkl_cover {E : Nat} (hE : E ≤ 2048) : Cover E (bkl E) := by
  have nil {j q : Nat} (hj : E ≤ 16384 * 0 + 1024 * j + q) : sg1 E 0 q j = [] := List.filter_eq_nil_iff.2 fun p hp => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp; have := List.mem_range.1 he; simp; omega
  have : bkl E = vz 1 E := funext fun q => by
    have e : vz 1 E q = sg1 E 0 q 0 := by unfold vz; simp
    rw [e]; unfold bkl
    by_cases h1 : q < E
    · rw [ite_eq_left h1, sg1_step (by omega) (by omega), show 16384 * 0 + 1024 * 0 + q = q by omega]
      by_cases h2 : q + 1024 < E
      · rw [ite_eq_left h2, sg1_step (by omega) (by omega), nil (by omega), show 16384 * 0 + 1024 * (0 + 1) + q = q + 1024 by omega]; rfl
      · rw [ite_eq_right h2, nil (by omega)]; rfl
    · rw [ite_eq_right h1, ite_eq_right (by omega), nil (by omega)]; rfl
  rw [this]; exact vz_cover (by omega)

set_option maxRecDepth 100000 in
omit [Behind] in
/-- A thread's way over the list: at most two turns. -/
theorem bkN_eq {F w q E : Nat} {E1 : Nat → Tree → Tree} {Md : Nat → Tree} {X : Tree} (hF : 2 ≤ F) (hq : q < 1024) (hE : E ≤ 2048) (hw : w + 2 ^ 24 ≤ 2 ^ 32) (hMd : q < E → ∀ i, Md i = X) :
    bkN F w q E E1 Md X = if q < E then .tau (E1 (w + (1280 + (156284 - 4 * q))) (if q + 1024 < E then .tau (E1 (w + (1280 + (156284 - 4 * (q + 1024)))) X) else X)) else X := by
  obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 + 1 := ⟨F - 2, by omega⟩
  unfold bkN
  dsimp only
  rw [a_geu, Nat.mod_eq_of_lt (show E < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show q < 2 ^ 32 by omega)]
  by_cases h1 : q < E
  swap
  · rw [ite_eq_right h1, br_pos (by rw [ind_ne]; omega)]
  have ey : AluOp.apply (.add 32) [E, AluOp.apply (.not 32) [q]] = E - 1 - q := by
    simp only [AluOp.apply]; rw [Nat.mod_eq_of_lt (show q < 2 ^ 32 by omega)]
    change (E + (2 ^ 32 - 1 - q)) % 2 ^ 32 = _; omega
  have e2 : AluOp.apply (.shr 32 false) [E - 1 - q, 10] = (E - 1 - q) / 1024 := by rw [a_shr, show Nat.min (10 % 2 ^ 32) 32 = 10 from rfl, Nat.shiftRight_eq_div_pow]; omega
  have e3 : AluOp.apply (.and 32) [E - 1 - q, 3072] = (E - 1 - q) / 1024 % 4 * 1024 := by rw [a_and, show 3072 = (2 ^ 2 - 1) * 2 ^ 10 from rfl, and_mid]; omega
  have e4 : AluOp.apply (.setp .eq 32 false) [(E - 1 - q) / 1024 % 4 * 1024, 3072] = 0 := by rw [a_eq, ind_eq]; omega
  have e7 : AluOp.apply (.and 32) [AluOp.apply (.add 32) [(E - 1 - q) / 1024, 1], 3] = (E - 1 - q) / 1024 + 1 := by
    rw [a_add, a_and, show 3 = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hneg (m : Nat) (h : 0 < m ∧ m ≤ 2) : AluOp.apply (.neg 32) [m] = 2 ^ 32 - m := by obtain ⟨h1, h2⟩ := h; interval_cases m <;> rfl
  have e8 : AluOp.apply (.add 32) [AluOp.apply (.sub 32) [w + 1280, AluOp.apply (.shl 32) [q, 2]], 156284] = w + (1280 + (156284 - 4 * q)) := by
    rw [a_shl, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl, a_sub, a_add]; unfold ofInt; omega
  rw [ite_eq_left h1, br_zero (by rw [ind_eq]; omega), ey, e3, e4, br_zero rfl, e2, e7, hneg _ ⟨by omega, by omega⟩, e8, hMd h1, lpB]
  refine congrArg Tree.tau (congrArg (E1 _) ?_)
  by_cases h2 : q + 1024 < E
  · rw [show (E - 1 - q) / 1024 = 1 by omega, ite_eq_left h2, br_pos (by rw [a_add, a_ne, ind_ne]; omega), lpB, br_zero (by rw [a_add, a_add, a_ne, ind_eq]; omega), show AluOp.apply (.add 32) [w + (1280 + (156284 - 4 * q)), 4294963200] = w + (1280 + (156284 - 4 * (q + 1024))) by rw [a_add]; omega]
  · rw [show (E - 1 - q) / 1024 = 0 by omega, ite_eq_right h2, br_zero (by rw [a_add, a_ne, ind_eq]; omega)]

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {r q : Nat} {c : LsP}
include h hρ

omit [Behind] in
/-- A store to the output, at a place below 2,048 whatever it is. -/
theorem st_outM {R : Loc → Prop} {x v : Nat} (hR : ∀ g < 2048, ∀ l ∈ outw k ρ g, R l) (hx : x % 2 ^ 32 < 2048) :
    (Act.st (.sp .global) 4 (dis 64 (AluOp.apply (.add 64) [obase k (tb h hρ r q), AluOp.apply (.mulWide 32 false) [x, 4]]) 0) [v]).into (eb h hρ r q) R := by
  have e : AluOp.apply (.mulWide 32 false) [x, 4] = AluOp.apply (.mulWide 32 false) [x % 2 ^ 32, 4] := by rw [a_mulWide, a_mulWide, Nat.mod_mod]
  intro fps he fp hf l hl
  rw [← s41 h, e, out_adrR h hρ hx, show [v].length = 1 from rfl, out_elems h _ hρ hx rfl] at he
  cases he
  rw [List.mem_singleton.1 hf] at hl; exact hR _ hx l hl

/-- The places that a ticket is good for: of one above the pivot, after `lb`; of one at it, after `hb` unless `rm` are there. -/
def plA (lb y : Nat) : Option Nat := if (lb + y) % 2 ^ 32 < 2048 then some ((lb + y) % 2 ^ 32) else none
noncomputable def plT (rm H hb y : Nat) : Option Nat := if (y + H) % 2 ^ 32 < rm ∧ (hb + y) % 2 ^ 32 < 2048 then some ((hb + y) % 2 ^ 32) else none

omit h hρ [Behind] in
theorem a_add_comm (x y : Nat) : AluOp.apply (.add 32) [x, y] = AluOp.apply (.add 32) [y, x] := by rw [a_add, a_add, Nat.add_comm]
/-- The turn's two loads. -/
theorem Lw.ldK {L p n a : Nat} {es : List Eff} {K : Nat → Nat → Tree} (hr : r < 8) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hs : c.s = TopK.st L r) (hsb : c.sb = sbase k ρ) (hM : ∀ l, Given k l → M l = mem0 k d l) {o : Nat} (ha : a = win k (tb h hρ r q) + (1280 + o)) (ho : o + 4 ≤ 156416) (ho4 : o % 4 = 0)
    (hp : p < ln L r) (hv : Holds4 M (blk h hρ r) o p) (hrd : ∀ l, Given k l ∨ l ∈ wd (blk h hρ r) o → rd q l ∧ ∀ x ∈ es, l ∉ x.locs) (hK : Lw (eb h hρ r) M rd q Q n es (K p (val k d ρ L (TopK.st L r + p)))) :
    Lw (eb h hρ r) M rd q Q (n + 2) es (.act (.ld (.sp .shared) 4 1 (dis 32 a 0)) fun u => .act (.ld (.sp .global) 2 1 (dis 64 (AluOp.apply (.add 64) [c.sb, AluOp.apply (.mulWide 32 false) [AluOp.apply (.add 32) [u.getD 0 0, c.s], 2]]) 0)) fun v => K (u.getD 0 0) (v.getD 0 0)) := by
  have hw := win_r h hρ (q := q) hr
  have hln := ln_le (r := r) hL2.2
  have hst := st_le hr hL2.1
  have hle := (len_le h hρ).1
  have hse := scores_end h hρ
  obtain ⟨v1, v2⟩ := val_st h hρ (d := d) (r := r) (i := p) hr hL2.1 hp
  rw [ha, dis0 (by omega)]
  refine Lw.ldR h hρ (n := n + 1) (o := o) (m := 1) (x := fun _ => p) rfl (by omega) (by omega) (by omega) (fun i hi => by rw [Nat.lt_one_iff.1 hi]; exact ⟨hv, by omega⟩) (fun i hi l hl => by rw [Nat.lt_one_iff.1 hi] at hl; exact hrd l (.inr hl)) ?_
  simp only [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero]
  have e1 : AluOp.apply (.add 32) [p, c.s] = TopK.st L r + p := by rw [hs, a_add]; omega
  rw [e1, hsb, a_mulWide, a_add64, dis0 (by omega)]
  refine Lw.sco1 h hρ (n := n) (c := blk h hρ r) (i := TopK.st L r + p) hM (fun l hl => hrd l (.inl hl)) (by omega) (by omega) ?_
  beta_reduce
  rw [List.getD_cons_zero, ← v1]; exact hK

/-- **The turn of the count**, run. -/
theorem Lw.ctE {L a i n o : Nat} {J : Nat → Nat} {es : List Eff} {X : Tree} (hr : r < 8) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hs : c.s = TopK.st L r) (hsb : c.sb = sbase k ρ) (hpv : c.pv < 2 ^ 32) (hM : ∀ l, Given k l → M l = mem0 k d l) (ha : a = win k (tb h hρ r q) + (1280 + o)) (ho : o + 4 ≤ 156416) (ho4 : o % 4 = 0)
    (hp : J i < ln L r) (hv : Holds4 M (blk h hρ r) o (J i)) (h1 : Holds4 M (blk h hρ r) 128 0) (h2 : Holds4 M (blk h hρ r) 256 0) (hrd : ∀ l, Given k l ∨ l ∈ wd (blk h hρ r) o → rd q l ∧ ∀ x ∈ es, l ∉ x.locs)
    (hX : ∀ y < 2 ^ 32, Lw (eb h hρ r) M rd q Q n (es ++ gL k ρ (blk h hρ r) (fun i => c.pv < kp k d ρ L r (J i)) (fun i => kp k d ρ L r (J i) = c.pv) (fun _ => none) (fun _ => none) (fun i => J i + c.s) i y) X) :
    Lw (eb h hρ r) M rd q Q (n + 3) es (TopK.ctE (win k (tb h hρ r q)) c a X) := by
  have hK := kp_lt h hρ (d := d) (r := r) (L := L) (p := J i)
  unfold TopK.ctE
  simp only [a_add_comm c.s]
  refine Lw.ldK h hρ (c := c) (n := n + 1) (p := J i) (K := fun u v => br (AluOp.apply (.setp .gt 32 false) [k16 v, c.pv]) (br (AluOp.apply (.setp .ne 32 false) [k16 v, c.pv]) (.act (.atom (.alu (.add 32)) (win k (tb h hρ r q) + 1536) 1) fun _ => X) X) (.act (.atom (.alu (.add 32)) (win k (tb h hρ r q) + 1408) 1) fun _ => X)) hr hL hL2 hs hsb hM ha ho ho4 hp hv hrd ?_
  beta_reduce
  rw [k16_eq val_lt, show ek (val k d ρ L (TopK.st L r + J i)) = kp k d ρ L r (J i) from rfl, a_gtu, a_ne, Nat.mod_eq_of_lt hK, Nat.mod_eq_of_lt hpv]
  unfold gL at hX
  refine Lw.br' (fun hc => ?_) fun hc => ?_
  · have hc := ind_eq.1 hc
    simp only [ite_eq_right hc] at hX
    refine Lw.br' (fun hc2 => ?_) fun hc2 => ?_
    · have hc2 := not_not.1 (ind_eq.1 hc2)
      simp only [ite_eq_left hc2, puG] at hX
      exact Lw.atomR h hρ (o := 256) (by omega) (by omega) (by omega) ⟨0, by decide, h2⟩ hX
    · simp only [ite_eq_right (ind_ne.1 hc2), List.append_nil] at hX
      exact (hX 0 (by decide)).mono (by omega)
  · simp only [ite_eq_left (ind_ne.1 hc), puG] at hX
    exact Lw.atomR h hρ (o := 128) (by omega) (by omega) (by omega) ⟨0, by decide, h1⟩ hX

omit [Behind] in
/-- The guarded store of a ticket's place, `x` the place reckoned. -/
theorem Lw.pu1 {x p n : Nat} {b : Prop} [Decidable b] {w : Nat} {es : List Eff} {X : Tree} (hob : c.ob = obase k (tb h hρ r q)) (hx : x < 2 ^ 32) (hp : p + c.s < 2 ^ 32) (hw : w = ind (¬(b ∧ x < 2048)))
    (hX : Lw (eb h hρ r) M rd q Q n (es ++ puG k ρ (p + c.s) (if b ∧ x < 2048 then some x else none)) X) :
    Lw (eb h hρ r) M rd q Q (n + 1) es (br w (.act (.st (.sp .global) 4 (dis 64 (AluOp.apply (.add 64) [c.ob, AluOp.apply (.mulWide 32 false) [x, 4]]) 0) [AluOp.apply (.add 32) [p, c.s]]) fun _ => X) X) := by
  rw [hw]
  refine Lw.br' (fun hc => ?_) fun hc => ?_
  · have hc := not_not.1 (ind_eq.1 hc)
    rw [ite_eq_left hc] at hX
    rw [hob, ← s41 h, out_adrR h hρ hc.2, show AluOp.apply (.add 32) [p, c.s] = p + c.s from ad_eq hp]
    refine .st (fps := [outw k ρ x]) (out_elems h _ hρ hc.2 rfl) (List.pairwise_singleton _ _) ?_
    have e : (p + c.s) % 4294967296 = p + c.s := Nat.mod_eq_of_lt hp
    simpa [e, puG] using hX
  · rw [ite_eq_right (ind_ne.1 hc)] at hX
    simp only [puG, List.append_nil] at hX
    exact hX.mono (by omega)

/-- **The turn of the end**, run. -/
theorem Lw.tkE {L a i n o H hb lb : Nat} {J : Nat → Nat} {es : List Eff} {X : Tree} (hr : r < 8) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hs : c.s = TopK.st L r) (hsb : c.sb = sbase k ρ) (hob : c.ob = obase k (tb h hρ r q)) (hpv : c.pv < 2 ^ 32) (hrm : c.rm ≤ 2048)
    (hM : ∀ l, Given k l → M l = mem0 k d l) (ha : a = win k (tb h hρ r q) + (1280 + o)) (ho : o + 4 ≤ 156416) (ho4 : o % 4 = 0) (hp : J i < ln L r) (hv : Holds4 M (blk h hρ r) o (J i)) (h1 : Holds4 M (blk h hρ r) 128 0) (h2 : Holds4 M (blk h hρ r) 256 0) (hrd : ∀ l, Given k l ∨ l ∈ wd (blk h hρ r) o → rd q l ∧ ∀ x ∈ es, l ∉ x.locs)
    (hX : ∀ y < 2 ^ 32, Lw (eb h hρ r) M rd q Q n (es ++ gL k ρ (blk h hρ r) (fun i => c.pv < kp k d ρ L r (J i)) (fun i => kp k d ρ L r (J i) = c.pv) (plA lb) (plT c.rm H hb) (fun i => J i + c.s) i y) X) :
    Lw (eb h hρ r) M rd q Q (n + 4) es (TopK.tkE (win k (tb h hρ r q)) c H hb lb a X) := by
  have hK := kp_lt h hρ (d := d) (r := r) (L := L) (p := J i)
  have hst := st_le hr hL2.1
  have hln := ln_le (r := r) hL2.2
  have hps : J i + c.s < 2 ^ 32 := by omega
  unfold TopK.tkE
  refine Lw.ldK h hρ (c := c) (n := n + 2) (p := J i) (K := fun u v => br (AluOp.apply (.setp .gt 32 false) [k16 v, c.pv]) (br (AluOp.apply (.setp .ne 32 false) [k16 v, c.pv]) (.act (.atom (.alu (.add 32)) (win k (tb h hρ r q) + 1536) 1) fun y =>
      br (AluOp.apply (.or 1) [AluOp.apply (.setp .ge 32 false) [AluOp.apply (.add 32) [y.getD 0 0, H], c.rm], AluOp.apply (.setp .gt 32 false) [AluOp.apply (.add 32) [hb, y.getD 0 0], 2047]])
        (.act (.st (.sp .global) 4 (dis 64 (AluOp.apply (.add 64) [c.ob, AluOp.apply (.mulWide 32 false) [AluOp.apply (.add 32) [hb, y.getD 0 0], 4]]) 0) [AluOp.apply (.add 32) [u, c.s]]) fun _ => X) X) X)
    (.act (.atom (.alu (.add 32)) (win k (tb h hρ r q) + 1408) 1) fun y => br (AluOp.apply (.setp .gt 32 false) [AluOp.apply (.add 32) [lb, y.getD 0 0], 2047])
        (.act (.st (.sp .global) 4 (dis 64 (AluOp.apply (.add 64) [c.ob, AluOp.apply (.mulWide 32 false) [AluOp.apply (.add 32) [lb, y.getD 0 0], 4]]) 0) [AluOp.apply (.add 32) [u, c.s]]) fun _ => X) X)) hr hL hL2 hs hsb hM ha ho ho4 hp hv hrd ?_
  beta_reduce
  rw [k16_eq val_lt, show ek (val k d ρ L (TopK.st L r + J i)) = kp k d ρ L r (J i) from rfl, a_gtu, a_ne, Nat.mod_eq_of_lt hK, Nat.mod_eq_of_lt hpv]
  unfold gL at hX
  refine Lw.br' (fun hc => ?_) fun hc => ?_
  · have hc := ind_eq.1 hc
    simp only [ite_eq_right hc] at hX
    refine Lw.br' (fun hc2 => ?_) fun hc2 => ?_
    · have hc2 := not_not.1 (ind_eq.1 hc2)
      simp only [ite_eq_left hc2] at hX
      refine Lw.atomR h hρ (n := n + 1) (o := 256) (by omega) (by omega) (by omega) ⟨0, by decide, h2⟩ fun y hy => ?_
      have := hX y hy
      unfold plT at this
      beta_reduce
      rw [List.getD_cons_zero, a_add, a_add, a_geu, a_gtu]
      refine Lw.pu1 h hρ hob (Nat.mod_lt _ (by decide)) hps ?_ (by rw [List.append_assoc]; exact this)
      have or1 {x y : Prop} [Decidable x] [Decidable y] : AluOp.apply (.or 1) [ind x, ind y] = ind (x ∨ y) := by by_cases hx : x <;> by_cases hy : y <;> simp only [hx, hy, ind] <;> decide
      rw [or1]; exact ind_iff (by omega)
    · simp only [ite_eq_right (ind_ne.1 hc2), List.append_nil] at hX
      exact (hX 0 (by decide)).mono (by omega)
  · simp only [ite_eq_left (ind_ne.1 hc)] at hX
    refine Lw.atomR h hρ (n := n + 1) (o := 128) (by omega) (by omega) (by omega) ⟨0, by decide, h1⟩ fun y hy => ?_
    have := hX y hy
    unfold plA at this
    beta_reduce
    rw [List.getD_cons_zero, a_add, a_gtu]
    refine Lw.pu1 h hρ (b := True) hob (Nat.mod_lt _ (by decide)) hps (ind_iff (by simp only [true_and]; omega)) ?_
    simp only [true_and]; rw [List.append_assoc]; exact this

/-! ## Value-free -/
omit h hρ [Behind] in
theorem Free.ldA {e : Env Reg Loc} {M1 : Mem} {I1 R A : Loc → Prop} {x : Fp} {B r' : Nat} {sp : Win} {w m a : Nat} {K : List Nat → Tree} (hK : ∀ as, Free e M1 I1 R A x B r' (K as)) : Free e M1 I1 R A x B r' (.act (.ld sp w m a) K) := .inr (.inl ⟨trivial, fun as _ => hK as⟩)
section
variable {A : Loc → Prop} (hA : ∀ l, l ∈ wd (blk h hρ r) 128 ∨ l ∈ wd (blk h hρ r) 256 → A l)
include hA
omit [Behind] in
theorem Free.at2 {o a : Nat} {K : List Nat → Tree} (ho : o = 128 ∨ o = 256) (ha : a = win k (tb h hρ r q) + (1280 + o)) (hK : ∀ y, Free (eb h hρ r q) (mem0 k d) (Given k) (Mine k ρ) A [] (0 + 1024 * 0) 0 (K y)) :
    Free (eb h hρ r q) (mem0 k d) (Given k) (Mine k ρ) A [] (0 + 1024 * 0) 0 (.act (.atom (.alu (.add 32)) a 1) K) :=
  .inr (.inl ⟨atom_intoR h hρ (o := o) ha (by omega) (by omega) fun l hl => ⟨hA l (by rcases ho with rfl | rfl <;> simp [hl]), by simp⟩, fun y _ => hK y⟩)
theorem Free.ctE {a : Nat} {X : Tree} (hX : Free (eb h hρ r q) (mem0 k d) (Given k) (Mine k ρ) A [] (0 + 1024 * 0) 0 X) :
    Free (eb h hρ r q) (mem0 k d) (Given k) (Mine k ρ) A [] (0 + 1024 * 0) 0 (TopK.ctE (win k (tb h hρ r q)) c a X) := by
  unfold TopK.ctE
  refine Free.ldA fun u => Free.ldA fun v => ?_
  generalize k16 (v.getD 0 0) = K
  refine Free.br' (fun _ => Free.br' (fun _ => ?_) fun _ => hX) fun _ => ?_
  · exact Free.at2 h hρ hA (.inr rfl) (by omega) fun _ => hX
  · exact Free.at2 h hρ hA (.inl rfl) (by omega) fun _ => hX
theorem Free.tkE {a H hb lb : Nat} {X : Tree} (hob : c.ob = obase k (tb h hρ r q)) (hX : Free (eb h hρ r q) (mem0 k d) (Given k) (Mine k ρ) A [] (0 + 1024 * 0) 0 X) :
    Free (eb h hρ r q) (mem0 k d) (Given k) (Mine k ρ) A [] (0 + 1024 * 0) 0 (TopK.tkE (win k (tb h hρ r q)) c H hb lb a X) := by
  have st1 {x v : Nat} (hx : x % 2 ^ 32 < 2048) : Free (eb h hρ r q) (mem0 k d) (Given k) (Mine k ρ) A [] (0 + 1024 * 0) 0 (.act (.st (.sp .global) 4 (dis 64 (AluOp.apply (.add 64) [c.ob, AluOp.apply (.mulWide 32 false) [x, 4]]) 0) [v]) fun _ => X) :=
    Free.st' (by rw [hob]; exact st_outM h hρ (fun g hg l hl => outw_mine h hρ hg l hl) hx) fun _ => hX
  unfold TopK.tkE
  refine Free.ldA fun u => Free.ldA fun v => ?_
  generalize k16 (v.getD 0 0) = K
  refine Free.br' (fun _ => Free.br' (fun _ => ?_) fun _ => hX) fun _ => ?_
  · refine Free.at2 h hρ hA (.inr rfl) (by omega) fun y => Free.br' (fun hc => st1 ?_) fun _ => hX
    have := (or1_zero.1 hc).2
    rw [a_gtu, ind_mod] at this; omega
  · refine Free.at2 h hρ hA (.inl rfl) (by omega) fun y => Free.br' (fun hc => st1 ?_) fun _ => hX
    rw [a_gtu, ind_eq] at hc; omega
theorem Free.bkN {F E : Nat} {E1 : Nat → Tree → Tree} {Md : Nat → Tree} {X : Tree} (hr : r < 8) (hF : 2 ≤ F) (hq : q < 1024) (hE : E ≤ 2048) (hMd : q < E → ∀ i, Md i = X)
    (h1 : ∀ a X, Free (eb h hρ r q) (mem0 k d) (Given k) (Mine k ρ) A [] (0 + 1024 * 0) 0 X → Free (eb h hρ r q) (mem0 k d) (Given k) (Mine k ρ) A [] (0 + 1024 * 0) 0 (E1 a X)) (hX : Free (eb h hρ r q) (mem0 k d) (Given k) (Mine k ρ) A [] (0 + 1024 * 0) 0 X) :
    Free (eb h hρ r q) (mem0 k d) (Given k) (Mine k ρ) A [] (0 + 1024 * 0) 0 (TopK.bkN F (win k (tb h hρ r q)) q E E1 Md X) := by
  have hw := win_r h hρ (q := q) hr
  rw [bkN_eq hF hq hE (by omega) hMd]
  split
  · refine h1 _ _ ?_
    split
    · exact h1 _ _ hX
    · exact hX
  · exact hX
end

/-- **A thread's way over the back list**, run: `J i` lies at its `i`-th place. -/
theorem Lw.bkN {F E n L : Nat} {J : Nat → Nat} {g : Nat → Nat → List Eff} {E1 : Nat → Tree → Tree} {Md : Nat → Tree} {X : Tree} (hr : r < 8) (hF : 2 ≤ F) (hq : q < 1024) (hE : E ≤ 2048) (hMd : q < E → ∀ i, Md i = X) (hJ : ∀ i < E, J i < ln L r ∧ Holds4 M (blk h hρ r) (156284 - 4 * i) (J i))
    (hg : ∀ i y, ∀ e ∈ g i y, ∀ l ∈ e.locs, l ∈ wd (blk h hρ r) 128 ∨ l ∈ wd (blk h hρ r) 256 ∨ Mine k ρ l) (hrd : ∀ l, (Given k l ∨ ∃ o, 528 ≤ o ∧ l ∈ wd (blk h hρ r) o) → rd q l)
    (h1 : ∀ i < E, ∀ n es X, (∀ l, Given k l ∨ l ∈ wd (blk h hρ r) (156284 - 4 * i) → rd q l ∧ ∀ x ∈ es, l ∉ x.locs) → (∀ y < 2 ^ 32, Lw (eb h hρ r) M rd q Q n (es ++ g i y) X) → Lw (eb h hρ r) M rd q Q (n + 4) es (E1 (win k (tb h hρ r q) + (1280 + (156284 - 4 * i))) X))
    (hX : ∀ es, Vs g (bkl E q) es → Lw (eb h hρ r) M rd q Q n es X) : Lw (eb h hρ r) M rd q Q (n + 10) [] (TopK.bkN F (win k (tb h hρ r q)) q E E1 Md X) := by
  have hw := win_r h hρ (q := q) hr
  have off {i : Nat} (hi : i < 2048) {es : List Eff} {l0 : List Nat} (hs : Vs g l0 es) : ∀ l, Given k l ∨ l ∈ wd (blk h hρ r) (156284 - 4 * i) → rd q l ∧ ∀ x ∈ es, l ∉ x.locs := fun l hl => by
    refine ⟨hrd l (hl.imp id fun hl => ⟨_, by omega, hl⟩), fun x hx hl' => ?_⟩
    obtain ⟨y, _, rfl⟩ := hs
    obtain ⟨p, _, hx⟩ := List.mem_flatMap.1 hx
    have nw {o : Nat} (hl : l ∈ wd (blk h hρ r) o) : ¬Given k l := by obtain ⟨_, _, rfl⟩ := wd_mem.1 hl; exact not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩)
    rcases hg _ _ _ hx l hl' with g1 | g1 | g1 <;> rcases hl with hl | hl
    · exact nw g1 hl
    · exact wd_disj (o := 128) (o' := 156284 - 4 * i) (by omega) l g1 hl
    · exact nw g1 hl
    · exact wd_disj (o := 256) (o' := 156284 - 4 * i) (by omega) l g1 hl
    · exact given_mine h hl g1
    · exact mine_off h hρ hl g1
  rw [bkN_eq hF hq hE (by omega) hMd]
  unfold bkl at hX
  split
  · rename_i h2
    rw [ite_eq_left h2] at hX
    refine Lw.tau (n := n + 9) (Lw.mono (n := n + 5 + 4) (h1 q h2 (n + 5) [] _ (off (by omega) Vs.nil) fun y hy => ?_) (by omega))
    have s1 := (Vs.nil (g := g)).step (i := q) (by simp) hy
    split
    · rename_i h3
      rw [ite_eq_left h3] at hX
      exact Lw.tau (n := n + 4) (h1 _ h3 n _ _ (off (by omega) s1) fun y' hy' => hX _ (s1.step (i := q + 1024) (by simp) hy'))
    · rename_i h3
      rw [ite_eq_right h3] at hX
      exact (hX _ s1).mono (by omega)
  · rename_i h2
    rw [ite_eq_right h2, ite_eq_right (by omega)] at hX
    exact (hX _ Vs.nil).mono (by omega)

omit h hρ in
theorem gL_locs {C T : Nat → Prop} [DecidablePred C] [DecidablePred T] {wA wT : Nat → Option Nat} {J : Nat → Nat} (h : Setup k d) (hρ : ρ < rows k) (hA : ∀ y g, wA y = some g → g < 2048) (hT : ∀ y g, wT y = some g → g < 2048) (i y : Nat) :
    ∀ e ∈ gL k ρ (blk h hρ r) C T wA wT J i y, ∀ l ∈ e.locs, l ∈ wd (blk h hρ r) 128 ∨ l ∈ wd (blk h hρ r) 256 ∨ Mine k ρ l := fun e he l hl => by
  rcases gL_mem he with ⟨_, rfl | ⟨g, hg, rfl⟩⟩ | ⟨_, rfl | ⟨g, hg, rfl⟩⟩
  · exact .inl hl
  · exact .inr (.inr (outw_mine h hρ (hA _ _ hg) l hl))
  · exact .inr (.inl hl)
  · exact .inr (.inr (outw_mine h hρ (hT _ _ hg) l hl))

/-- **The first way over the back list**: how many of it are above the pivot, and how many at it. -/
theorem Cta.back1 {F L B N b : Nat} {cf : Nat → LsP} {J : Nat → Nat} {E pv s : Nat} (hF : 2 ≤ F) (hr : r < 8) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hs : s = TopK.st L r) (hpv : pv < 2 ^ 32) (hE : E ≤ 2048) (hc : ∀ q < 1024, (cf q).s = s ∧ (cf q).sb = sbase k ρ ∧ (cf q).pv = pv ∧ (cf q).E = E)
    (hM : ∀ l, Given k l → M l = mem0 k d l) (h1 : Holds4 M (blk h hρ r) 128 0) (h2 : Holds4 M (blk h hρ r) 256 0) (hJ : ∀ i < E, J i < ln L r ∧ Holds4 M (blk h hρ r) (156284 - 4 * i) (J i))
    {rdU O D : Loc → Prop} {first : Bool} {Fin : Mem → (Nat → Tree) → Prop} {Ts : Nat → Tree} (hO : ∀ l, O l → (M l).plain) (hD : ∀ l, first = true → b ≤ 1 → ¬D l) (hOw : ∀ o, 32 ≤ o → ∀ l ∈ wd (blk h hρ r) o, O l ∧ rdU l) (hrd : ∀ l, Given k l → rdU l)
    (hT : ∀ q < 1024, Ts q = (ls2 (tb h hρ r q) F (cf q)).next [])
    (next : ∀ M' Ts', (∀ l, O l → (M' l).plain) → (∀ l, l ∉ wd (blk h hρ r) 128 → l ∉ wd (blk h hρ r) 256 → M' l = M l) → Holds4 M' (blk h hρ r) 128 (num E fun i => pv < kp k d ρ L r (J i)) → Holds4 M' (blk h hρ r) 256 (num E fun i => kp k d ρ L r (J i) = pv) →
      (∀ q < 1024, Ts' q = (ls3 (tb h hρ r q) F (cf q)).next []) → Cta (eb h hρ r) (mem0 k d) (Given k) rdU O D first (B + 11) Fin N (b + 1) M' Ts') :
    Cta (eb h hρ r) (mem0 k d) (Given k) rdU O D first (B + 11) Fin (N + 1) b M Ts := by
  have hst0 : 0 < stride k := by have := len_le h hρ; omega
  have hbar {q : Nat} : ∃ K, ls3 (tb h hρ r q) F (cf q) = .act (.bar 8054) K := ls3_bar _ _
  have hMd {q : Nat} (hq : q < 1024) (hq2 : q < (cf q).E) (i : Nat) : T14839 (t := tb h hρ r q) F (cf q).s (cf q).rm (cf q).E (cf q).A (cf q).pv (AluOp.apply (.add 32) [(cf q).E, AluOp.apply (.not 32) [q]]) i = ls3 (tb h hρ r q) F (cf q) := by
    obtain ⟨-, -, -, c4⟩ := hc q hq
    refine md14 _ _ ?_
    rw [c4] at hq2 ⊢
    rw [show AluOp.apply (.not 32) [q] = 2 ^ 32 - 1 - q % 2 ^ 32 from rfl, a_add]; omega
  refine Cta.tick2 h hρ (B := B + 10) (V := bkl E) (C := fun i => pv < kp k d ρ L r (J i)) (T := fun i => kp k d ρ L r (J i) = pv) (wA := fun _ => none) (wT := fun _ => none) (J := fun i => J i + s) (Z := fun q => ls3 (tb h hρ r q) F (cf q)) (bkl_cover hE) (by omega) (fun p h1 h2 => by omega) h1 h2 hO hD
    (fun l hl => hl.elim (hOw _ (by omega) l) (hOw _ (by omega) l)) (fun _ _ _ e => by cases e) (fun _ _ _ e => by cases e) (fun q _ => by obtain ⟨K, e⟩ := hbar (q := q); rw [e]; exact rfl) (fun q hq => ?_) (fun q hq rd' hrd' => ?_) fun M' Ts' hpl _ hs' g1 g2 hT' _ => ?_
  · obtain ⟨c1, c2, c3, c4⟩ := hc q hq
    rw [hT q hq, ls2_next _ _ (c2.trans (sb43 h hρ hst0).symm), show v2 k (tb h hρ r q) = q from th_val h hq, c4]
    exact Free.bkN h hρ (fun _ hl => hl) hr hF hq hE (c4 ▸ hMd hq) (fun a X hX => Free.ctE h hρ (fun _ hl => hl) hX) (by obtain ⟨K, e⟩ := hbar (q := q); rw [e]; exact Free.bar)
  · obtain ⟨c1, c2, c3, c4⟩ := hc q hq
    rw [hT q hq, ls2_next _ _ (c2.trans (sb43 h hρ hst0).symm), show v2 k (tb h hρ r q) = q from th_val h hq, c4]
    have hrd2 : ∀ l, (Given k l ∨ ∃ o, 528 ≤ o ∧ l ∈ wd (blk h hρ r) o) → rd' q l := fun l hl => by
      rcases hl with hl | ⟨o, ho, hl⟩
      · have nw {o : Nat} (hl' : l ∈ wd (blk h hρ r) o) : False := by obtain ⟨_, _, rfl⟩ := wd_mem.1 hl'; exact not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩) hl
        exact hrd' l (hrd l hl) nw nw (given_mine h hl)
      · exact hrd' l (hOw o (by omega) l hl).2 (wd_disj (o := o) (o' := 128) (by omega) l hl) (wd_disj (o := o) (o' := 256) (by omega) l hl) (mine_off h hρ hl)
    refine (Lw.bkN h hρ (n := 0) (J := J) (g := gL k ρ (blk h hρ r) (fun i => pv < kp k d ρ L r (J i)) (fun i => kp k d ρ L r (J i) = pv) (fun _ => none) (fun _ => none) (fun i => J i + s)) hr hF hq hE (c4 ▸ hMd hq) hJ (gL_locs h hρ (fun _ _ e => by cases e) fun _ _ e => by cases e) hrd2 (fun i hi n es X hr1 hX => ?_) fun es hes => .stop ⟨hes, rfl⟩ (by obtain ⟨K, e⟩ := hbar (q := q); rw [e]; exact rfl)).mono (by omega)
    have := Lw.ctE h hρ (c := cf q) (n := n) (i := i) (J := J) (es := es) (X := X) (a := win k (tb h hρ r q) + (1280 + (156284 - 4 * i))) hr hL hL2 (c1.trans hs) c2 (c3 ▸ hpv) hM rfl (by omega) (by omega) (hJ i hi).1 (hJ i hi).2 h1 h2 hr1 (by rw [c1, c3]; exact hX)
    exact this.mono (by omega)
  · exact .inr ⟨⟨8054, fun q hq => by rw [hT' q hq]; exact hbar⟩, fun Ts'' hT'' => next M' Ts'' hpl (fun l => hs' l (fun _ => rfl) fun _ => rfl) g1 g2 fun q hq => by rw [hT'' q hq, hT' q hq]⟩
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.Cta.back1
#print axioms Lachesis.TopK.Lw.tkE
#print axioms Lachesis.TopK.Free.tkE
