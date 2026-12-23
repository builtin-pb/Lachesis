import Proofs.Snapshot.Sampling.Global
import Proofs.Snapshot.Sampling.Carry
import Proofs.Snapshot.Sampling.Scan.Basic
import Proofs.Snapshot.Sampling.Trees.Fixed

/-!
# The drawn token's weighing: a thread's four tokens of a chunk

The row is read a second time, whole, with two thresholds: the drawn token's probability and the midpoint of it and `high`. The
code for a chunk occurs three times, with other registers: twice in the loop's body (lines 1012 to 1078 and 1079 to 1143) and
once for an odd last chunk (1155 to 1220). Each loads the thread's four tokens (`row_quad`) and adds the weight and the number of
those above either threshold to the thread's sums (`take_chunk`).
-/

namespace Lachesis.Samp
open Front Lockstep Lockstep.Read
open Targets.FiTopkToppSampling hiding text V arg

variable {ℓ : KLaunch} {c : Fin ℓ.nctas} {C : Nat → Cfg ℓ.nthreads} {r : Nat → Fin ℓ.nthreads → StepOut Loc} {b e : Nat}

/-! ## A thread's four tokens, once -/

/-- One token against one threshold, from its lines: its weight and its number, each 0 if not above. -/
theorem token_of {P : Nat → Nat} {n x j p m l a w : Nat} (hx : Pos x) (hP : ∀ j < n, P j < 2 ^ 32) (hj : j < 2 ^ 32) (hn : n < 2 ^ 32)
    (hl : l = if j % 4294967296 < n % 4294967296 then 1 else 0)
    (hp : p = if (⟨false, false, true, false⟩ : Float.Rel).holds ((Float.f32.ex true (Samp.row P n j)).cmp (Float.f32.ex true x)) = true then 1 else 0)
    (hm : m = if p = 0 then 0 else Samp.row P n j) (ha : a = (p &&& l) % 2) (hw : w = if a = 0 then 0 else 1) :
    m = adds (Samp.row P n) x j ∧ Tally (Samp.row P n) x {j} w := by
  rw [keep32 hj, keep32 hn] at hl
  have hp := gt_eq hp
  have ha := candidate hx rfl hp hl ha
  subst hw ha hm hp
  have h2 : Tally (Samp.row P n) x {j} _ := Tally.one
  unfold adds
  cases h : Less x (Samp.row P n j) <;> simp only [h] at h2 ⊢ <;> exact ⟨rfl, h2⟩

/-- A thread's sums over the chunks below `i` take in its four tokens of chunk `i`: the weight by `ran`, the number by `Sums.four`. -/
theorem quad_sums {P : Nat → Nat} {x i t v₁ v₂ v₃ v₄ n₁ n₂ n₃ n₄ m₀ m₁ m₂ m₃ w₀ w₁ w₂ w₃ : Nat} (floats : ∀ j, P j < 2 ^ 32) (hx : Pos x) (ht : t < 1024)
    (h₀ : m₀ = adds P x (4096 * i + 4 * t) ∧ Tally P x {4096 * i + 4 * t} w₀)
    (h₁ : m₁ = adds P x (4096 * i + 4 * t + 1) ∧ Tally P x {4096 * i + 4 * t + 1} w₁)
    (h₂ : m₂ = adds P x (4096 * i + 4 * t + 2) ∧ Tally P x {4096 * i + 4 * t + 2} w₂)
    (h₃ : m₃ = adds P x (4096 * i + 4 * t + 3) ∧ Tally P x {4096 * i + 4 * t + 3} w₃)
    (a₀ : (AluOp.flt .add Float.f32 1 .rn true false).gives [ran P x t i, m₀] v₁ = true)
    (b₀ : n₁ = ((over P x (share (Finset.range (4096 * i)) t (t + 1))).card % 2 ^ 32 + w₀) % 4294967296)
    (a₁ : (AluOp.flt .add Float.f32 1 .rn true false).gives [v₁, m₁] v₂ = true) (b₁ : n₂ = (n₁ + w₁) % 4294967296)
    (a₂ : (AluOp.flt .add Float.f32 1 .rn true false).gives [v₂, m₂] v₃ = true) (b₂ : n₃ = (n₂ + w₂) % 4294967296)
    (a₃ : (AluOp.flt .add Float.f32 1 .rn true false).gives [v₃, m₃] v₄ = true) (b₃ : n₄ = (n₃ + w₃) % 4294967296) :
    v₄ = ran P x t (i + 1) ∧ Tally P x (share (Finset.range (4096 * (i + 1))) t (t + 1)) n₄ :=
  ⟨ran_next floats hx rfl h₀.1 h₁.1 h₂.1 h₃.1 (.of a₀) (.of a₁) (.of a₂) (.of a₃), tallies.four ht rfl h₀.2 h₁.2 h₂.2 h₃.2 b₀ b₁ b₂ b₃⟩

/-! ## A pass of the loop -/

/-- **A chunk's lines** take the thread's sums to the next chunk's, given what `hs` says of the registers they read: the four tokens and
their numbers, the vocabulary, the two thresholds `x` and `x'`, and the sums so far. Each token has its comparison with the first threshold
at line `f`, with the vocabulary at `l`, and both taken together from `a` on, the second threshold's lines after. -/
local macro "take_chunk " K:term:max S:term:max on:term:max q:term:max x:term:max x':term:max toks:("[" term:max term:max term:max "]")*
    " with " "[" hs:term,* "]" : tactic => do
  let toks ← toks.mapM fun t => do
    let #[_, f, l, a, _] := t.raw.getArgs | Lean.Macro.throwUnsupported
    return ((⟨f⟩, ⟨l⟩, ⟨a⟩) : Lean.Term × Lean.Term × Lean.Term)
  let read := fun (p : Lean.Term) => `(line% $S $on $p $q [$hs,*])
  let token := fun (x l f m a w : Lean.Term) => do
    `(token_of $x (fun j _ => Known.probs $K j) (by omega) (Known.inputs $K).small $(← read l) $(← read f) $(← read m) $(← read a) $(← read w))
  let sums := fun (x v n : Lean.Term) (ts : Array Lean.Term) => do
    let adds ← toks.flatMapM fun (_, _, a) => do return #[← read (← `($a + $v)), ← read (← `($a + $n))]
    `(quad_sums (row_lt fun j _ => Known.probs $K j) $x (Shape.lt (Known.shape $K) _) $ts* $adds*)
  let first ← toks.mapM fun (f, l, a) => do token x l f (← `($f + 1)) a (← `($a + 1))
  let second ← toks.mapM fun (_, l, a) => do token x' l (← `($a + 2)) (← `($a + 3)) (← `($a + 4)) (← `($a + 5))
  `(tactic| (have small : voc ℓ < 2 ^ 32 := (Known.inputs $K).small
             exact ⟨$(← sums x (← `(6)) (← `(7)) first), $(← sums x' (← `(8)) (← `(9)) second)⟩))

variable (ℓ c) in
/-- One thread's sums over its share of the first `i` chunks. -/
def Holding (y y' i : Nat) (u : Nat) (m n m' n' : Nat) : Prop :=
  (m = ran (line_ ℓ c) y u i ∧ Tally (line_ ℓ c) y (share (Finset.range (4096 * i)) u (u + 1)) n) ∧
    m' = ran (line_ ℓ c) y' u i ∧ Tally (line_ ℓ c) y' (share (Finset.range (4096 * i)) u (u + 1)) n'

/-! ## Four tokens' load -/

row_quad first 1013 1020 1021 1029 1025 1024 1023 1022
row_quad second 1079 1019 1085 1093 1089 1088 1087 1086
row_quad third 1155 1149 1150 1158 1154 1153 1152 1151

/-! ## The three chunks -/

section
variable (K : Known ℓ c) (S : Sweep table c b e C r) (snd : Sound (c := c) written fixed (C b)) {u : Fin ℓ.nthreads}

section
variable (lo : b ≤ 1011) (hi : 1148 ≤ e) (on : On C 1011 u) {i : Nat} (top : 4096 * (i + 2) ≤ 2 ^ 32)
  (is : V (C 1011) u 1017 = 4096 * i + 4 * u + 4099) (place : V (C 1011) u 146 = voc ℓ * Targets.FiTopkToppSampling.row ℓ program c)
  (voc_ : V (C 1011) u 11 = voc ℓ) {y y' : Nat} (posy : Pos y) (posy' : Pos y') (isy : V (C 1011) u 1007 = y) (isy' : V (C 1011) u 1010 = y')
include K S snd lo hi on top is place voc_ posy posy' isy isy'

omit snd hi place voc_ posy posy' isy isy' in
/-- The numbers of the pass's eight tokens. -/
theorem numbers_ (hi : 1013 ≤ e) : V (C 1013) u 1019 = 4096 * (i + 1) + 4 * u ∧ V (C 1013) u 1020 = 4096 * i + 4 * u := by
  have lt := K.shape.lt u
  have a := line% S on 1011 1013 [is]
  have b := line% S on 1012 1013 [is]
  omega

/-- **The first of the pass's chunks** takes the thread's sums to registers 1081 to 1084. -/
theorem first_chunk (h : Holding ℓ c y y' i u (V (C 1011) u 1011) (V (C 1011) u 1012) (V (C 1011) u 1014) (V (C 1011) u 1013)) :
    Holding ℓ c y y' (i + 1) u (V (C 1148) u 1081) (V (C 1148) u 1082) (V (C 1148) u 1083) (V (C 1148) u 1084) := by
  have lt := K.shape.lt u
  obtain ⟨n1, n0⟩ := numbers_ K S lo on top is (by omega)
  have on' := at% S on 1013
  obtain ⟨q0, q1, q2, q3⟩ := first_quad K S snd (by omega) on' (j := 4096 * i + 4 * u) (by omega) (by omega) n0 (kept% S place 1013) (kept% S voc_ 1013) (by omega)
  have i1 := (line% S on' 1039 1148 [n1]).trans (show _ = 4096 * i + 4 * u.val + 1 by omega)
  have i2 := (line% S on' 1053 1148 [n1]).trans (show _ = 4096 * i + 4 * u.val + 2 by omega)
  have i3 := (line% S on' 1067 1148 [n1]).trans (show _ = 4096 * i + 4 * u.val + 3 by omega)
  have at_ := at% S on 1024
  take_chunk K S at_ 1148 posy posy' [1025 1024 1027] [1037 1040 1041] [1051 1054 1055] [1065 1068 1069]
    with [q0, q1, q2, q3, n0, i1, i2, i3, voc_, isy, isy', h.1.1, h.1.2, h.2.1, h.2.2]

/-- **The second** takes them to where the pass found them. -/
theorem second_chunk (h : Holding ℓ c y y' (i + 1) u (V (C 1148) u 1081) (V (C 1148) u 1082) (V (C 1148) u 1083) (V (C 1148) u 1084)) :
    Holding ℓ c y y' (i + 2) u (V (C 1148) u 1011) (V (C 1148) u 1012) (V (C 1148) u 1014) (V (C 1148) u 1013) := by
  have lt := K.shape.lt u
  obtain ⟨n1, -⟩ := numbers_ K S lo on top is (by omega)
  have on' := at% S on 1079
  obtain ⟨q0, q1, q2, q3⟩ := second_quad K S snd (by omega) on' (j := 4096 * (i + 1) + 4 * u) (by omega) (by omega) (kept% S n1 1079) (kept% S place 1079)
    (kept% S voc_ 1079) (by omega)
  have i1 := (line% S on' 1105 1148 [n1]).trans (show _ = 4096 * (i + 1) + 4 * u.val + 1 by omega)
  have i2 := (line% S on' 1119 1148 [n1]).trans (show _ = 4096 * (i + 1) + 4 * u.val + 2 by omega)
  have i3 := (kept% S is 1133).trans (show _ = 4096 * (i + 1) + 4 * u.val + 3 by omega)
  have at_ := at% S on 1090
  take_chunk K S at_ 1148 posy posy' [1091 1090 1093] [1103 1106 1107] [1117 1120 1121] [1131 1133 1134]
    with [q0, q1, q2, q3, n1, i1, i2, i3, voc_, isy, isy', h.1.1, h.1.2, h.2.1, h.2.2]

end

variable (lo : b ≤ 1153) (on : On C 1153 u) {i : Nat} (top : 4096 * (i + 1) ≤ 2 ^ 32)
  (is : V (C 1153) u 1016 = i) (at4 : V (C 1153) u 145 = 4 * u)
include K S lo on top is at4

omit K in
/-- The odd chunk's token. -/
theorem odd_number (small : u.val < 1024) (hi : 1155 ≤ e) : V (C 1155) u 1149 = 4096 * i + 4 * u := by
  have a := line% S on 1153 1155 [is]
  have b := line% S on 1154 1155 [at4]
  rw [a, show i * 4096 % 4294967296 = 2 ^ 12 * i by omega,
    ← Nat.two_pow_add_eq_or_of_lt (by omega)] at b
  omega

/-- **An odd last chunk.** -/
theorem third_chunk (snd : Sound (c := c) written fixed (C b)) (hi : 1221 ≤ e)
    (place : V (C 1153) u 146 = voc ℓ * Targets.FiTopkToppSampling.row ℓ program c)
    (voc_ : V (C 1153) u 11 = voc ℓ) {y y' : Nat} (posy : Pos y) (posy' : Pos y') (isy : V (C 1153) u 1007 = y) (isy' : V (C 1153) u 1010 = y')
    (h : Holding ℓ c y y' i u (V (C 1153) u 1011) (V (C 1153) u 1012) (V (C 1153) u 1014) (V (C 1153) u 1013)) :
    Holding ℓ c y y' (i + 1) u (V (C 1221) u 1011) (V (C 1221) u 1012) (V (C 1221) u 1014) (V (C 1221) u 1013) := by
  have lt := K.shape.lt u
  have n0 := odd_number S lo on top is at4 lt (by omega)
  have on' := at% S on 1155
  obtain ⟨q0, q1, q2, q3⟩ := third_quad K S snd (by omega) on' (j := 4096 * i + 4 * u) (by omega) (by omega) n0 (kept% S place 1155) (kept% S voc_ 1155) (by omega)
  have i1 := (line% S on' 1181 1221 [n0]).trans (show _ = 4096 * i + 4 * u.val + 1 by omega)
  have i2 := (line% S on' 1195 1221 [n0]).trans (show _ = 4096 * i + 4 * u.val + 2 by omega)
  have i3 := (line% S on' 1209 1221 [n0]).trans (show _ = 4096 * i + 4 * u.val + 3 by omega)
  have at_ := at% S on 1166
  take_chunk K S at_ 1221 posy posy' [1167 1166 1169] [1179 1182 1183] [1193 1196 1197] [1207 1210 1211]
    with [q0, q1, q2, q3, n0, i1, i2, i3, voc_, isy, isy', h.1.1, h.1.2, h.2.1, h.2.2]

end

end Lachesis.Samp
