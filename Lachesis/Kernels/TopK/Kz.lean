import Kernels.TopK.G3

/-! # A long row's key: each score rounded twice, as it is and with its sign turned, and both stopped at zero -/

namespace Lachesis.TopK
open Front Lachesis.Float

/-- The change of a score's sign. -/
abbrev ngF : AluOp := .flt .neg f32 1 .rn false false
/-- The key of two scores, from the halves `p` stopped at zero and `q`, those of the turned ones. -/
def kz (p q : Nat) : Nat := AluOp.apply (.or 32) [AluOp.apply (.sub 32) [AluOp.apply (.or 32) [p, 2147516416], q], p]
/-- The key of one. -/
def kz1 (m n : Nat) : Nat := (m + 32768 - n) ||| m

theorem pos1_lt (x : Nat) : pos1 x < 32768 := by unfold pos1; split <;> [omega; (split <;> omega)]
theorem pos1_nan1 (x : Nat) : pos1 (nan1 x) = pos1 x := by unfold pos1 nan1; split <;> split_ifs <;> omega
theorem kz1_lt {m n : Nat} (hm : m < 32768) : kz1 m n < 65536 := Nat.or_lt_two_pow (n := 16) (by omega) (by omega)

/-- The halves of a word are turned each on its own. -/
theorem or_halves {a b c d : Nat} (ha : a < 65536) (hc : c < 65536) : a + 65536 * b ||| c + 65536 * d = (a ||| c) + 65536 * (b ||| d) := by
  have h1 : (a + 65536 * b ||| c + 65536 * d) % 2 ^ 16 = a ||| c := by
    rw [Nat.or_mod_two_pow, show (a + 65536 * b) % 2 ^ 16 = a by omega, show (c + 65536 * d) % 2 ^ 16 = c by omega]
  have h2 : (a + 65536 * b ||| c + 65536 * d) / 2 ^ 16 = b ||| d := by
    rw [Nat.or_div_two_pow, show (a + 65536 * b) / 2 ^ 16 = b by omega, show (c + 65536 * d) / 2 ^ 16 = d by omega]
  omega
theorem or_top {m : Nat} (hm : m < 32768) : m ||| 32768 = m + 32768 := by
  rw [Nat.or_comm, show 32768 = 1 * 2 ^ 15 from rfl, or_add (by omega)]; omega
theorem kz_eq {m0 m1 n0 n1 : Nat} (hm0 : m0 < 32768) (hm1 : m1 < 32768) (hn0 : n0 < 32768) (hn1 : n1 < 32768) : kz (m0 + 65536 * m1) (n0 + 65536 * n1) = kz1 m0 n0 + 65536 * kz1 m1 n1 := by
  have e1 : AluOp.apply (.or 32) [m0 + 65536 * m1, 2147516416] = m0 + 32768 + 65536 * (m1 + 32768) := by
    rw [a_or, show 2147516416 = 32768 + 65536 * 32768 from rfl, or_halves (by omega) (by omega), or_top hm0, or_top hm1]; omega
  have l0 := kz1_lt (n := n0) hm0; have l1 := kz1_lt (n := n1) hm1
  unfold kz
  rw [e1, show AluOp.apply (.sub 32) [m0 + 32768 + 65536 * (m1 + 32768), n0 + 65536 * n1] = m0 + 32768 - n0 + 65536 * (m1 + 32768 - n1) by rw [a_sub]; unfold ofInt; omega, a_or, or_halves (by omega) (by omega)]
  exact Nat.mod_eq_of_lt (by unfold kz1 at l0 l1; omega)

theorem half_isNaN {n : Nat} (h : (f32.model n).isNaN = true) : half n = none := by
  unfold half Fmt.ex Fmt.decode
  simp only [h, Bool.true_or, ite_true]
  decide +kernel
/-- A score with its sign turned, rounded. -/
theorem ng_half {v z : Nat} (hv : v < 65536) (hz : ngF.gives [v * 65536] z = true) : ngv v < 65536 ∧ half z = half (ngv v * 65536) := by
  have l : ngv v < 65536 := by unfold ngv; split <;> omega
  have h := ng_all hv
  unfold ngOk at h
  refine ⟨l, ?_⟩
  split at h
  · rename_i y e
    rw [Bool.and_eq_true, beq_iff_eq] at h
    rw [(AluOp.gives_flt_some e).1 hz, h.2]
  · rename_i e
    have h := of_decide_eq_true h
    have hn := (AluOp.gives_flt_none e).1 hz
    rw [half_nan l (by unfold ngv; split <;> omega)]
    exact half_isNaN hn.2
/-- What the two stops leave of a score, with its key. -/
theorem kz_one {v : Nat} (hv : v < 65536) : kz1 (pos1 (fixed (half (v * 65536)))) (pos1 (fixed (half (ngv v * 65536)))) = hkz (rk16 v) := by
  have l : ngv v < 65536 := by unfold ngv; split <;> omega
  have hf1 := of_decide_eq_true (allB_all hf_all (v % 32768) (Nat.zero_le _) (by omega))
  have val {w : Nat} (hw : w < 65536) (h1 : hf (w % 32768) ≤ 31744) (hn : w % 32768 ≤ 32640) : pos1 (fixed (half (w * 65536))) = if w < 32768 then hf (w % 32768) else 0 := by
    rw [half_eq hw hn, show fixed (some (hs w)) = nan1 (hs w) from rfl, pos1_nan1]
    unfold pos1 hs; rw [ite_eq_right (by omega)]; split_ifs <;> omega
  have em : ngv v % 32768 = v % 32768 := by unfold ngv; split <;> omega
  by_cases hn : 32640 < v % 32768
  · rw [half_nan hv hn, half_nan l (by omega)]
    have : rk16 v > 65408 := by unfold rk16; split_ifs <;> omega
    unfold hkz; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; decide +kernel
  · rw [val hv hf1 (by omega), val l (by rw [em]; exact hf1) (by omega), em]
    by_cases h1 : v < 32768
    · have e : rk16 v = v + 32768 := by unfold rk16; rw [ite_eq_left h1]
      have e' : ngv v = v + 32768 := by unfold ngv; rw [ite_eq_left h1]
      have hv : v % 32768 = v := by omega
      rw [hv] at hf1 hn ⊢
      unfold hkz kz1; rw [e, e', ite_eq_left h1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), Nat.sub_zero, Nat.add_sub_cancel, ← or_top (by omega), Nat.or_right_comm, Nat.or_self]
    · have e : rk16 v = 65535 - v := by unfold rk16; rw [ite_eq_right h1, ite_eq_left (by omega)]
      have e' : ngv v = v - 32768 := by unfold ngv; rw [ite_eq_right h1]
      unfold hkz kz1; rw [e, e', ite_eq_right h1, ite_eq_left (by omega), ite_eq_left (by omega), Nat.or_zero, show 32767 - (65535 - v) = v % 32768 by omega]

/-- What the conversion of two numbers gives that round as two scores do. -/
theorem cv_pair {a b v0 v1 x : Nat} (h0 : v0 < 65536) (h1 : v1 < 65536) (ha : half a = half (v0 * 65536)) (hb : half b = half (v1 * 65536)) (hx : cvF.gives [b, a] x = true) :
    nan1 x = fixed (half (v0 * 65536)) ∧ nan1 (x / 65536) = fixed (half (v1 * 65536)) := by
  have lt {v v0 : Nat} (h0 : v0 < 65536) (e0 : half (v0 * 65536) = some v) : v < 65536 := by
    by_cases n0 : v0 % 32768 ≤ 32640
    · rw [half_eq h0 n0] at e0; cases e0; exact hs_lt h0
    · rw [half_nan h0 (by omega)] at e0; cases e0
  rcases cv_form hx ha hb with ⟨v, w, e0, e1, rfl⟩ | ⟨-, h⟩
  · have l0 := lt h0 e0; have l1 := lt h1 e1
    rw [e0, e1, ← nan1_mod, show (v + 65536 * w) % 65536 = v by omega, show (v + 65536 * w) / 65536 = w by omega]; exact ⟨rfl, rfl⟩
  · exact h

theorem lo_w {u : Nat} : AluOp.apply (.shl 32) [u, 16] = u % 65536 * 65536 := by rw [a_shl, show Nat.min (16 % 2 ^ 32) 32 = 16 from rfl]; omega
theorem hi_w {u : Nat} : AluOp.apply (.and 32) [u, 4294901760] = u / 65536 % 65536 * 65536 := by
  rw [a_and, show 4294901760 = (2 ^ 16 - 1) * 2 ^ 16 from rfl, and_high]; omega
/-- **The key of two scores is each one's own**, whatever NaN a NaN is turned into. -/
theorem kz_pair {u x z0 z1 y : Nat} (hx : cvF.gives [AluOp.apply (.and 32) [u, 4294901760], AluOp.apply (.shl 32) [u, 16]] x = true) (h1 : ngF.gives [AluOp.apply (.and 32) [u, 4294901760]] z1 = true)
    (h0 : ngF.gives [AluOp.apply (.shl 32) [u, 16]] z0 = true) (hy : cvF.gives [z1, z0] y = true) : kz (pos2 x) (pos2 y) = hkz (rk16 (u % 65536)) + 65536 * hkz (rk16 (u / 65536 % 65536)) := by
  have l0 : u % 65536 < 65536 := Nat.mod_lt _ (by decide)
  have l1 : u / 65536 % 65536 < 65536 := Nat.mod_lt _ (by decide)
  rw [lo_w] at hx h0; rw [hi_w] at hx h1
  obtain ⟨m0, g0⟩ := ng_half l0 h0; obtain ⟨m1, g1⟩ := ng_half l1 h1
  obtain ⟨a0, a1⟩ := cv_pair l0 l1 rfl rfl hx
  obtain ⟨b0, b1⟩ := cv_pair m0 m1 g0 g1 hy
  unfold pos2
  rw [kz_eq (pos1_lt _) (pos1_lt _) (pos1_lt _) (pos1_lt _), ← pos1_nan1 x, ← pos1_nan1 (x / 65536), ← pos1_nan1 y, ← pos1_nan1 (y / 65536), a0, a1, b0, b1, kz_one l0, kz_one l1]
theorem kz_lt (p q : Nat) : kz p q < 2 ^ 32 := by unfold kz; rw [a_or]; exact Nat.mod_lt _ (by decide)
theorem hkz_lt {x : Nat} (hx : x < 65536) : hkz (rk16 x) < 65536 := (hkz_mono (Nat.le_of_lt_succ (rk_lt hx)) (by decide : 65535 ≤ 65536)).trans_lt (by decide +kernel)
/-- **A pair's key**, half by half. -/
def kyz (u : Nat) : Nat := hkz (rk16 (u % 65536)) + 65536 * hkz (rk16 (u / 65536 % 65536))
theorem kyz_lt (u : Nat) : kyz u < 2 ^ 32 := by
  have := hkz_lt (Nat.mod_lt u (by decide : 0 < 65536)); have := hkz_lt (Nat.mod_lt (u / 65536) (by decide : 0 < 65536)); unfold kyz; omega
/-- What needs the key `K` of the word `u`: the four roundings, and then it. -/
def kT (u : Nat) (X : Nat → Tree) : Tree := .act (.pick cvF (cvI u)) fun x => .act (.pick ngF [AluOp.apply (.and 32) [u, 4294901760]]) fun z1 => .act (.pick ngF [AluOp.apply (.shl 32) [u, 16]]) fun z0 =>
  .act (.pick cvF [z1.getD 0 0, z0.getD 0 0]) fun y => X (kz (pos2 (x.getD 0 0)) (pos2 (y.getD 0 0)))
theorem kT_congr {u : Nat} {X Y : Nat → Tree} (h : ∀ K < 2 ^ 32, X K = Y K) : kT u X = kT u Y :=
  congrArg (Tree.act _) (funext fun _ => congrArg (Tree.act _) (funext fun _ => congrArg (Tree.act _) (funext fun _ => congrArg (Tree.act _) (funext fun _ => h _ (kz_lt _ _)))))
theorem Lw.kT {e : Nat → Env Reg Loc} {M : Mem} {rd : Nat → Loc → Prop} {t n : Nat} {Q : List Eff → Tree → Prop} {es : List Eff} {u : Nat} {X : Nat → Tree} (h : Lw e M rd t Q n es (X (kyz u))) : Lw e M rd t Q (n + 4) es (kT u X) :=
  .pick (cv_some _) fun _ hx => .pick (AluOp.gives_total _ (by decide) _) fun _ h1 => .pick (AluOp.gives_total _ (by decide) _) fun _ h0 => .pick (AluOp.gives_total _ (by decide) _) fun _ hy => by
    beta_reduce; simp only [List.getD_cons_zero]; rw [kz_pair hx h1 h0 hy]; exact h
theorem Free.kT {e : Env Reg Loc} {M0 : Mem} {Inp R A : Loc → Prop} {x : Fp} {B r u : Nat} {X : Nat → Tree} (h : Free e M0 Inp R A x B r (X (kyz u))) : Free e M0 Inp R A x B r (kT u X) :=
  .inr (.inl ⟨trivial, fun _ hx => .inr (.inl ⟨trivial, fun _ h1 => .inr (.inl ⟨trivial, fun _ h0 => .inr (.inl ⟨trivial, fun _ hy => by
    obtain ⟨_, rfl, x1⟩ := hx.2; obtain ⟨_, rfl, x2⟩ := h1.2; obtain ⟨_, rfl, x3⟩ := h0.2; obtain ⟨_, rfl, x4⟩ := hy.2
    simp only [List.getD_cons_zero] at x4 ⊢; rw [kz_pair x1 x2 x3 x4]; exact h⟩)⟩)⟩)⟩)
theorem Stay.kT {e : Env Reg Loc} {M0 : Mem} {Inp R : Loc → Prop} {G : Nat → Option (List Nat)} {L : List Nat} {u : Nat} {X : Nat → Tree} (h : Stay e M0 Inp R G L (X (kyz u))) : Stay e M0 Inp R G L (kT u X) :=
  ⟨trivial, fun _ hx => ⟨trivial, fun _ h1 => ⟨trivial, fun _ h0 => ⟨trivial, fun _ hy => by
    obtain ⟨_, rfl, x1⟩ := hx.2; obtain ⟨_, rfl, x2⟩ := h1.2; obtain ⟨_, rfl, x3⟩ := h0.2; obtain ⟨_, rfl, x4⟩ := hy.2
    simp only [List.getD_cons_zero] at x4 ⊢; rw [kz_pair x1 x2 x3 x4]; exact h⟩⟩⟩⟩

/-! ## One score's -/

/-- What an operation with one lane, that is a number, gives. -/
theorem one_gives {s : CvtSrc} {f f' : Fmt} {ftz : Bool} {xs : List Nat} {y h : Nat} (hl : (AluOp.fcvt s f 1 1 .rn ftz false false).lanes xs = some (f', [some h])) (hy : (AluOp.fcvt s f 1 1 .rn ftz false false).gives xs y = true) : y = h := by
  have hu : (AluOp.fcvt s f 1 1 .rn ftz false false).unspec xs = match (AluOp.fcvt s f 1 1 .rn ftz false false).lanes xs with
    | some (f, es) => if es.all (·.isSome) then none else some fun n =>
      decide (n < 2 ^ (f.bits * es.length)) && es.zipIdx.all fun (e, i) =>
        let b := bits n (i * f.bits) f.bits
        match e with
        | some v => b == v
        | none => (f.model b).isNaN
    | none => none := rfl
  have ha : (AluOp.fcvt s f 1 1 .rn ftz false false).apply xs = match (AluOp.fcvt s f 1 1 .rn ftz false false).lanes xs with | some (f, es) => es.foldr (fun e acc => e.getD (f.canon * 2 ^ f.low) + 2 ^ f.bits * acc) 0 | none => 0 := rfl
  unfold AluOp.gives at hy
  rw [hl] at hu ha
  rw [hu] at hy
  simp [ha] at hy
  exact hy

/-- The conversion of one score. -/
abbrev cvS : AluOp := .fcvt (.flt f32) f16 1 1 .rn false false false
/-- The conversion of one score, any NaN made the one. -/
theorem cv1_fixed {z y : Nat} (hy : cvS.gives [z] y = true) : nan1 y = fixed (half z) := by
  have hl : cvS.lanes [z] = some (f16, [half z]) := by
    simp only [AluOp.lanes, List.reverse_cons, List.reverse_nil, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, Nat.zero_mul, Nat.pow_zero, Nat.div_one]
    rfl
  cases h : half z with
  | some v => rw [h] at hl; rw [one_gives hl hy]; rfl
  | none =>
    have hu : cvS.unspec [z] = match cvS.lanes [z] with
      | some (f, es) => if es.all (·.isSome) then none else some fun n =>
        decide (n < 2 ^ (f.bits * es.length)) && es.zipIdx.all fun (e, i) =>
          let b := bits n (i * f.bits) f.bits
          match e with
          | some v => b == v
          | none => (f.model b).isNaN
      | none => none := rfl
    unfold AluOp.gives at hy
    rw [hu, hl, h] at hy
    simp [show f16.bits = 16 from rfl, bits] at hy
    rw [Nat.mod_eq_of_lt hy.1] at hy
    exact nan_half hy.1 hy.2

/-- The bin as the text computes it, of the half `p` and that of the turned score, `q`. -/
def scB (p q : Nat) : Nat := AluOp.apply (.shr 32 false) [AluOp.apply (.or 32) [AluOp.apply (.sub 32) [AluOp.apply (.cvt 32 16 false) [AluOp.apply (.or 16) [pos1 p, 32768]], AluOp.apply (.cvt 32 16 false) [pos1 q]], AluOp.apply (.cvt 32 16 false) [pos1 p]], 6]
theorem scB_eq (p q : Nat) : scB p q = kz1 (pos1 p) (pos1 q) / 64 := by
  have h1 := pos1_lt p; have h2 := pos1_lt q; have h3 := kz1_lt (n := pos1 q) h1
  have c : ∀ z, AluOp.apply (.cvt 32 16 false) [z] = z % 2 ^ 16 % 2 ^ 32 := fun _ => rfl
  unfold scB
  rw [show AluOp.apply (.or 16) [pos1 p, 32768] = (pos1 p ||| 32768) % 2 ^ 16 from rfl, or_top h1, c, c, c, show (pos1 p + 32768) % 2 ^ 16 % 2 ^ 16 % 2 ^ 32 = pos1 p + 32768 by omega, show pos1 q % 2 ^ 16 % 2 ^ 32 = pos1 q by omega, show pos1 p % 2 ^ 16 % 2 ^ 32 = pos1 p by omega,
    show AluOp.apply (.sub 32) [pos1 p + 32768, pos1 q] = pos1 p + 32768 - pos1 q by rw [a_sub]; unfold ofInt; omega, a_or, a_shr, show Nat.min (6 % 2 ^ 32) 32 = 6 from rfl, Nat.shiftRight_eq_div_pow]
  change ((pos1 p + 32768 - pos1 q ||| pos1 p) % 2 ^ 32 % 2 ^ 32) / 2 ^ 6 = _
  unfold kz1 at h3 ⊢; omega
/-- The turned number rounds to one half, whatever NaN it may be. -/
theorem ng_det {z n n' : Nat} (h : ngF.gives [z] n = true) (h' : ngF.gives [z] n' = true) : half n = half n' := by
  cases e : f32.round .rn false false (Arith.neg.eval .rn ([z].map (f32.ex false))) with
  | some y => rw [(AluOp.gives_flt_some e).1 h, (AluOp.gives_flt_some e).1 h']
  | none => rw [half_isNaN ((AluOp.gives_flt_none e).1 h).2, half_isNaN ((AluOp.gives_flt_none e).1 h').2]
/-- The three roundings give one bin. -/
theorem bS_ex (z : Nat) : ∃ b, ∀ x n y, cvS.gives [z] x = true → ngF.gives [z] n = true → cvS.gives [n] y = true → scB x y = b := by
  obtain ⟨x0, hx0⟩ := AluOp.gives_total cvS (by decide) [z]; obtain ⟨n0, hn0⟩ := AluOp.gives_total ngF (by decide) [z]; obtain ⟨y0, hy0⟩ := AluOp.gives_total cvS (by decide) [n0]
  refine ⟨scB x0 y0, fun x n y hx hn hy => ?_⟩
  rw [scB_eq, scB_eq, ← pos1_nan1 x, ← pos1_nan1 y, ← pos1_nan1 x0, ← pos1_nan1 y0, cv1_fixed hx, cv1_fixed hy, cv1_fixed hx0, cv1_fixed hy0, ng_det hn hn0]
/-- **A number's bin.** -/
noncomputable def bS (z : Nat) : Nat := (bS_ex z).choose
theorem bS_of {z x n y : Nat} (hx : cvS.gives [z] x = true) (hn : ngF.gives [z] n = true) (hy : cvS.gives [n] y = true) : scB x y = bS z := (bS_ex z).choose_spec x n y hx hn hy
theorem bS_lt (z : Nat) : bS z < 1024 := by
  obtain ⟨x0, hx0⟩ := AluOp.gives_total cvS (by decide) [z]; obtain ⟨n0, hn0⟩ := AluOp.gives_total ngF (by decide) [z]; obtain ⟨y0, hy0⟩ := AluOp.gives_total cvS (by decide) [n0]
  rw [← bS_of hx0 hn0 hy0, scB_eq]; have := kz1_lt (n := pos1 y0) (pos1_lt x0); omega
/-- A score's is its own. -/
theorem bS_val {x : Nat} (hx : x < 65536) : bS (x * 65536) = sbn x := by
  obtain ⟨x0, hx0⟩ := AluOp.gives_total cvS (by decide) [x * 65536]; obtain ⟨n0, hn0⟩ := AluOp.gives_total ngF (by decide) [x * 65536]; obtain ⟨y0, hy0⟩ := AluOp.gives_total cvS (by decide) [n0]
  rw [← bS_of hx0 hn0 hy0, scB_eq, ← pos1_nan1 x0, ← pos1_nan1 y0, cv1_fixed hx0, cv1_fixed hy0, (ng_half hx hn0).2, kz_one hx]; rfl
theorem bS_lo {u : Nat} : bS (AluOp.apply (.shl 32) [u, 16]) = sbn (u % 65536) := by rw [lo_w]; exact bS_val (Nat.mod_lt _ (by decide))
theorem bS_hi {u : Nat} : bS (AluOp.apply (.and 32) [u, 4294901760]) = sbn (u / 65536 % 65536) := by rw [hi_w]; exact bS_val (Nat.mod_lt _ (by decide))
theorem bS_16 {u : Nat} (hu : u < 65536) : bS (AluOp.apply (.shl 32) [u, 16]) = sbn u := by rw [bS_lo, Nat.mod_eq_of_lt hu]
/-- What needs the bin of the number `z`: the three roundings, and then it. -/
def kS (z : Nat) (X : Nat → Tree) : Tree := .act (.pick cvS [z]) fun x => .act (.pick ngF [z]) fun n => .act (.pick cvS [n.getD 0 0]) fun y => X (scB (x.getD 0 0) (y.getD 0 0))
theorem Lw.kS {e : Nat → Env Reg Loc} {M : Mem} {rd : Nat → Loc → Prop} {t n : Nat} {Q : List Eff → Tree → Prop} {es : List Eff} {z : Nat} {X : Nat → Tree} (h : Lw e M rd t Q n es (X (bS z))) : Lw e M rd t Q (n + 3) es (kS z X) :=
  .pick (AluOp.gives_total _ (by decide) _) fun _ hx => .pick (AluOp.gives_total _ (by decide) _) fun _ hn => .pick (AluOp.gives_total _ (by decide) _) fun _ hy => by
    beta_reduce; simp only [List.getD_cons_zero]; rw [bS_of hx hn hy]; exact h
theorem Free.kS {e : Env Reg Loc} {M0 : Mem} {Inp R A : Loc → Prop} {x : Fp} {B r z : Nat} {X : Nat → Tree} (h : Free e M0 Inp R A x B r (X (bS z))) : Free e M0 Inp R A x B r (kS z X) :=
  .inr (.inl ⟨trivial, fun _ hx => .inr (.inl ⟨trivial, fun _ hn => .inr (.inl ⟨trivial, fun _ hy => by
    obtain ⟨_, rfl, x1⟩ := hx.2; obtain ⟨_, rfl, x2⟩ := hn.2; obtain ⟨_, rfl, x3⟩ := hy.2
    simp only [List.getD_cons_zero] at x3 ⊢; rw [bS_of x1 x2 x3]; exact h⟩)⟩)⟩)
end Lachesis.TopK
#print axioms Lachesis.TopK.kz_pair
#print axioms Lachesis.TopK.Lw.kT
