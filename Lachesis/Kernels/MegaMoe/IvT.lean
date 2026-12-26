import Kernels.MegaMoe.Iv
import Kernels.MegaMoe.Ops

/-! # The range of a term's value -/

namespace Lachesis.MegaMoe
open Front Flow Warp Iv

theorem op_wide (w x y : Nat) (h : (x % 2 ^ w) * (y % 2 ^ w) < 2 ^ (2 * w)) : AluOp.apply (.mulWide w false) [x, y] = (x % 2 ^ w) * (y % 2 ^ w) := by
  have h1 : AluOp.apply (.mulWide w false) [x, y] = ofInt (2 * w) (((x % 2 ^ w * (y % 2 ^ w) : Nat) : Int)) := by push_cast; rfl
  rw [h1]; simp only [ofInt]; norm_cast; rw [Nat.mod_eq_of_lt h, Int.toNat_natCast]
theorem op_hi (w x y : Nat) : AluOp.apply (.mulHi w false) [x, y] = (x % 2 ^ w) * (y % 2 ^ w) / 2 ^ w := by
  have h1 : AluOp.apply (.mulHi w false) [x, y] = ofInt w (((x % 2 ^ w * (y % 2 ^ w) / 2 ^ w : Nat) : Int)) := by push_cast; rfl
  have hp := Nat.two_pow_pos w
  have h2 : x % 2 ^ w * (y % 2 ^ w) / 2 ^ w < 2 ^ w := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' (Nat.mod_lt _ hp) (Nat.mod_lt _ hp))
  rw [h1]; simp only [ofInt]; norm_cast; rw [Nat.mod_eq_of_lt h2, Int.toNat_natCast]
theorem op_popc (w x : Nat) : AluOp.apply (.popc w) [x] ≤ w := by
  have : AluOp.apply (.popc w) [x] = ((List.range w).filter x.testBit).length := rfl
  rw [this]; exact (List.length_filter_le ..).trans (by simp)
theorem op_setp (c : Cmp) (w : Nat) (sg : Bool) (x y : Nat) : AluOp.apply (.setp c w sg) [x, y] = if c.on w sg x y then 1 else 0 := rfl

/-- Division by multiplying: `M` stands for `2 ^ s / d`. -/
theorem magic {M s d a : Nat} (h0 : 0 < d) (hs : 32 ≤ s) (h1 : 2 ^ s ≤ M * d) (h2 : M * d ≤ 2 ^ s + 2 ^ (s - 32)) (ha : a < 2 ^ 32) : a * M / 2 ^ s = a / d := by
  have hp := Nat.two_pow_pos s
  have hs2 : 2 ^ s = 2 ^ 32 * 2 ^ (s - 32) := by rw [← Nat.pow_add]; congr 1; omega
  have hd := Nat.div_add_mod a d
  have hr := Nat.mod_lt a h0
  generalize a / d = q at *
  generalize a % d = r at *
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h1
  rw [he] at h2
  have he2 : e ≤ 2 ^ (s - 32) := by omega
  have key : a * M * d = a * 2 ^ s + a * e := by rw [Nat.mul_assoc, he, Nat.mul_add]
  have hae : a * e < 2 ^ s := by
    rw [hs2]
    calc a * e ≤ a * 2 ^ (s - 32) := Nat.mul_le_mul_left _ he2
      _ < _ := Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos _)
  refine Nat.div_eq_of_lt_le ?_ ?_
  · refine Nat.le_of_mul_le_mul_right (c := d) ?_ h0
    rw [key]
    calc q * 2 ^ s * d = d * q * 2 ^ s := by ring
      _ ≤ a * 2 ^ s := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := Nat.le_add_right ..
  · refine Nat.lt_of_mul_lt_mul_right (a := d) ?_
    rw [key]
    calc a * 2 ^ s + a * e < (a + 1) * 2 ^ s := by rw [Nat.add_mul]; omega
      _ ≤ (d * q + d) * 2 ^ s := Nat.mul_le_mul_right _ (by omega)
      _ = (q + 1) * 2 ^ s * d := by ring

/-- A term between two bounds. -/
structure Con where
  t : Term
  lo : Nat
  hi : Nat
def Con.Ok (ρ : Valuation) (c : Con) : Prop := c.lo ≤ c.t.eval ρ ∧ c.t.eval ρ ≤ c.hi

def refine (cs : List Con) (t : Term) (i : Iv) : Iv := cs.foldl (fun i c => bif sameT c.t t then i.meet c.lo c.hi else i) i

def neg : Cmp → Cmp
  | .eq => .ne | .ne => .eq | .lt => .ge | .ge => .lt | .le => .gt | .gt => .le

/-- What a comparison that holds tells of its two sides. -/
def told2 (c : Cmp) (x y : Term) (i j : Iv) : List Con := match c with
  | .eq => [⟨x, j.lo, j.hi⟩, ⟨y, i.lo, i.hi⟩]
  | .ne => (bif Nat.beq i.lo j.lo && Nat.beq j.lo j.hi then [⟨x, i.lo + 1, i.hi⟩] else []) ++ bif Nat.beq i.lo j.lo && Nat.beq i.lo i.hi then [⟨y, j.lo + 1, j.hi⟩] else []
  | .lt => [⟨x, i.lo, j.hi - 1⟩, ⟨y, i.lo + 1, j.hi⟩]
  | .le => [⟨x, i.lo, j.hi⟩, ⟨y, i.lo, j.hi⟩]
  | .gt => [⟨y, j.lo, i.hi - 1⟩, ⟨x, j.lo + 1, i.hi⟩]
  | .ge => [⟨y, j.lo, i.hi⟩, ⟨x, j.lo, i.hi⟩]

/-- What a condition's truth tells. -/
def cons (ev : Term → Option Iv) (pos : Bool) : Term → List Con
  | .unary .mov c => cons ev pos c
  | .binary (.setp c w sg) x y => match ev x, ev y with
    | some i, some j => bif Nat.beq i.b 0 && Nat.beq j.b 0 && Nat.ble 1 w && Nat.blt i.hi (2 ^ (bif sg then w - 1 else w)) && Nat.blt j.hi (2 ^ (bif sg then w - 1 else w)) then told2 (bif pos then c else neg c) x y i j else []
    | _, _ => []
  | .binary (.and _) a b => bif pos then cons ev pos a ++ cons ev pos b else []
  | .binary (.or w) a b => match ev a, ev b with
    | some i, some j => bif !pos && Nat.beq i.b 0 && Nat.beq j.b 0 && Nat.blt i.hi (2 ^ w) && Nat.blt j.hi (2 ^ w) then cons ev pos a ++ cons ev pos b else []
    | _, _ => []
  | _ => []

/-- A remainder, taken by multiplying: `x - x * M / 2 ^ 32 / 2 ^ k * d`. -/
def remOf (x y : Term) : Option Nat := match y with
  | .binary (.mulLo 32) (.binary (.shr 32 false) (.binary (.mulHi 32 false) a (.lit M)) (.lit k)) (.lit d) =>
    bif sameT a x && Nat.ble k 32 && Nat.blt M (2 ^ 32) && Nat.blt 0 d && Nat.blt d (2 ^ 32) && Nat.ble (2 ^ (32 + k)) (M * d) && Nat.ble (M * d) (2 ^ (32 + k) + 2 ^ k) then some d else none
  | _ => none

/-- The low bits set to nothing by `or` and `xor` of two such numbers, and how many bits they have. -/
def orIv (w : Nat) (i j : Iv) : Option Iv := bif Nat.beq i.b 0 && Nat.beq j.b 0 then
  (⟨0, 0, 2 ^ (Nat.log2 (Nat.max i.hi j.hi) + 1) - Nat.gcd (Nat.gcd i.two j.two) (2 ^ (Nat.log2 (Nat.max i.hi j.hi) + 1)), Nat.gcd i.two j.two, 0⟩ : Iv).low w else none

/-- `a` of `(a + y) + y`. -/
def twice (w : Nat) (x y : Term) : Option Term := match x with
  | .binary (.add w') a b => bif Nat.beq w w' && sameT b y then some a else none
  | _ => none

def ivB (T : Nat → Option Iv) (all : List Con → Term → Option Iv) (cs : List Con) (t : Term) : Option Iv :=
  let ev := all cs
  match t with
  | .lit k => some (Iv.lit k)
  | .var v => T v
  | .disp x w (.ofNat k) => (ev x).bind fun i => (i.add (Iv.lit k)).bind (·.low w)
  | .part x 0 w => (ev x).bind (·.low w)
  | .unary .mov x => ev x
  | .unary (.cvt a b false) x => (ev x).bind fun i => (i.low b).bind (·.low a)
  | .unary (.popc w) _ => some (Iv.upto w)
  | .binary (.add w) x y => match twice w x y with
    | some a => (ev a).bind fun i => (ev y).bind fun j => (j.mul (Iv.lit 2)).bind fun j => (i.add j).bind (·.low w)
    | none => (ev x).bind fun i => (ev y).bind fun j => (i.add j).bind (·.low w)
  | .binary (.sub w) x y => (ev x).bind fun i => match remOf x y with
    | some d => bif Nat.beq w 32 && Nat.beq i.b 0 && Nat.blt i.hi (2 ^ 32) then some (Iv.upto (Nat.min (d - 1) i.hi)) else none
    | none => match (ev y).bind i.sub with | some l => l.low w | none => some (Iv.upto (2 ^ w - 1))
  | .binary (.mulLo w) x y => (ev x).bind fun i => (ev y).bind fun j => (i.low w).bind fun i => (j.low w).bind fun j => (i.mul j).bind (·.low w)
  | .binary (.mulWide w false) x y => (ev x).bind fun i => (ev y).bind fun j => (i.low w).bind fun i => (j.low w).bind fun j => (i.mul j).bind fun l => bif Nat.blt l.hi (2 ^ (2 * w)) then some l else none
  | .binary (.mulHi w false) x y => (ev x).bind fun i => (ev y).bind fun j => (i.low w).bind fun i => (j.low w).bind fun j => (i.mul j).bind (·.div (2 ^ w))
  | .binary (.shl w) x y => (ev x).bind fun i => (ev y).bind fun j => j.const.bind fun k => bif Nat.ble k w && Nat.blt k (2 ^ 32) then (i.mul (Iv.lit (2 ^ k))).bind (·.low w) else none
  | .binary (.shr w false) x y => (ev x).bind fun i => (ev y).bind fun j => j.const.bind fun k => bif Nat.ble k w && Nat.blt k (2 ^ 32) then (i.low w).bind (·.div (2 ^ k)) else none
  | .binary (.and w) x y => (ev y).bind fun j => bif Nat.beq j.b 0 then (match ev x with
    | some i => bif Nat.beq i.b 0 then some ⟨0, 0, Nat.min i.hi j.hi, Nat.max (Nat.gcd i.two (2 ^ w)) (Nat.gcd j.two (2 ^ w)), 0⟩ else some ⟨0, 0, j.hi, Nat.gcd j.two (2 ^ w), 0⟩
    | none => some ⟨0, 0, j.hi, Nat.gcd j.two (2 ^ w), 0⟩) else none
  | .binary (.or w) x y => (ev x).bind fun i => (ev y).bind fun j => orIv w i j
  | .binary (.xor w) x y => (ev x).bind fun i => (ev y).bind fun j => orIv w i j
  | .binary (.min w false) x y => (ev x).bind fun i => (ev y).bind fun j => (i.low w).bind fun i => (j.low w).bind fun j => i.join j |>.map fun l => l.meet 0 (Nat.min i.hi j.hi)
  | .binary (.max w false) x y => (ev x).bind fun i => (ev y).bind fun j => (i.low w).bind fun i => (j.low w).bind fun j => i.join j |>.map fun l => l.meet (Nat.max i.lo j.lo) l.hi
  | .binary (.setp ..) _ _ => some (Iv.upto 1)
  | .ternary (.madLo w) x y z => (ev x).bind fun i => (ev y).bind fun j => (ev z).bind fun l => (i.low w).bind fun i => (j.low w).bind fun j => (i.mul j).bind fun p => (p.add l).bind (·.low w)
  | .ternary .selp x y z => (all (cs ++ cons ev true z) x).bind fun i => (all (cs ++ cons ev false z) y).bind fun j => i.join j
  | _ => none

def ivT (T : Nat → Option Iv) : Nat → List Con → Term → Option Iv
  | 0, _, _ => none
  | n + 1, cs, t => (ivB T (ivT T n) cs t).map (refine cs t)

variable {β : Nat → Nat} {ρ : Valuation}

theorem refine_ok (hb : Starts β) {t : Term} : ∀ {cs : List Con} {i : Iv}, (∀ c ∈ cs, c.Ok ρ) → InIv β (t.eval ρ) i → InIv β (t.eval ρ) (refine cs t i)
  | [], _, _, h => h
  | c :: cs, i, hc, h => by
    unfold refine
    rw [List.foldl_cons]
    refine refine_ok hb (fun c h => hc c (.tail _ h)) ?_
    cases hs : sameT c.t t with
    | false => exact h
    | true => obtain rfl := sameT_eq hs; exact meet_ok hb h (hc c (.head _)).1 (hc c (.head _)).2

theorem told2_ok {c : Cmp} {x y : Term} {i j : Iv} (h1 : i.lo ≤ x.eval ρ) (h2 : x.eval ρ ≤ i.hi) (h3 : j.lo ≤ y.eval ρ) (h4 : y.eval ρ ≤ j.hi) (h : c.test (x.eval ρ : Nat) (y.eval ρ : Nat) = true) : ∀ z ∈ told2 c x y i j, Con.Ok ρ z := by
  intro z hz
  cases c <;> simp only [Cmp.test, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, Int.ofNat_lt, Int.ofNat_le, Nat.cast_inj, ne_eq] at h
  case ne =>
    simp only [told2, List.mem_append, Bool.cond_eq_ite, Bool.and_eq_true, beq_dec, decide_eq_true_eq] at hz
    rcases hz with hz | hz <;> split at hz <;> simp only [List.mem_singleton, List.not_mem_nil] at hz <;> subst hz <;> constructor <;> simp only <;> omega
  all_goals
    simp only [told2, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> constructor <;> simp only <;> omega

theorem neg_test {c : Cmp} {x y : Int} : (neg c).test x y = !c.test x y := by
  cases c <;> simp only [neg, Cmp.test, bne, Bool.not_not] <;> by_cases h : x < y <;> by_cases h' : y < x <;> simp_all <;> omega

theorem toInt_small {w x : Nat} (h0 : 1 ≤ w) (h : x < 2 ^ (w - 1)) : toInt w x = x := by
  have h2 : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  unfold toInt
  rw [Nat.mod_eq_of_lt (by omega)]
  split <;> first | rfl | omega

theorem cons_ok (hb : Starts β) {ev : Term → Option Iv} (he : ∀ t i, ev t = some i → InIv β (t.eval ρ) i) : ∀ {c : Term} {pos : Bool}, (c.eval ρ ≠ 0 ↔ pos = true) → ∀ z ∈ cons ev pos c, z.Ok ρ := by
  intro c
  induction c with
  | unary o c ih =>
    intro pos h z hz
    unfold cons at hz; split at hz <;> try cases hz
    · rename_i heq; cases heq; exact ih h z hz
    all_goals (rename_i heq; cases heq)
  | binary o x y ihx ihy =>
    intro pos h z hz
    unfold cons at hz
    split at hz <;> try cases hz
    all_goals rename_i heq
    · cases heq
    · cases heq
      rename_i c w sg
      split at hz
      swap
      · cases hz
      rename_i i j hi hj
      rw [Bool.cond_eq_ite] at hz
      simp only [Bool.and_eq_true, beq_dec, ble_dec, blt_dec, decide_eq_true_eq] at hz
      split at hz
      swap
      · cases hz
      rename_i hc
      obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hc
      obtain ⟨h1, h2, -⟩ := inIv_zero hb (he _ _ hi) c1
      obtain ⟨h3, h4, -⟩ := inIv_zero hb (he _ _ hj) c2
      have hle : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
      have hon : c.on w sg (x.eval ρ) (y.eval ρ) = c.test (x.eval ρ : Nat) (y.eval ρ : Nat) := by
        unfold Cmp.on
        cases sg with
        | true => simp only [ite_true]; simp only [Bool.cond_true] at c4 c5; rw [toInt_small c3 (by omega), toInt_small c3 (by omega)]
        | false => simp only [Bool.false_eq_true, ite_false]; simp only [Bool.cond_false] at c4 c5; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [Term.eval, op_setp, hon] at h
      refine told2_ok h1 h2 h3 h4 ?_ z hz
      cases pos with
      | true => simp only [Bool.cond_true]; by_contra hf; rw [Bool.not_eq_true] at hf; rw [hf] at h; simp at h
      | false => simp only [Bool.cond_false]; rw [neg_test]; by_contra hf; simp only [Bool.not_eq_true', Bool.not_eq_false] at hf; rw [hf] at h; simp at h
    · cases heq
      cases pos with
      | false => cases hz
      | true =>
        simp only [Term.eval, op_and, iff_true] at h
        have hx : x.eval ρ ≠ 0 := by intro h0; rw [h0] at h; simp at h
        have hy : y.eval ρ ≠ 0 := by intro h0; rw [h0] at h; simp at h
        simp only [Bool.cond_true, List.mem_append] at hz
        rcases hz with hz | hz
        · exact ihx (by simpa using hx) z hz
        · exact ihy (by simpa using hy) z hz
    · cases heq
      rename_i w
      split at hz
      swap
      · cases hz
      rename_i i j hi hj
      rw [Bool.cond_eq_ite] at hz
      simp only [Bool.and_eq_true, beq_dec, blt_dec, decide_eq_true_eq, Bool.not_eq_true'] at hz
      split at hz
      swap
      · cases hz
      rename_i hc
      obtain ⟨⟨⟨⟨rfl, c1⟩, c2⟩, c3⟩, c4⟩ := hc
      obtain ⟨-, h1, -⟩ := inIv_zero hb (he _ _ hi) c1
      obtain ⟨-, h2, -⟩ := inIv_zero hb (he _ _ hj) c2
      simp only [Term.eval, op_or, Bool.false_eq_true, iff_false, ne_eq, not_not] at h
      rw [Nat.mod_eq_of_lt (Nat.or_lt_two_pow (by omega) (by omega)), Nat.or_eq_zero_iff] at h
      rcases List.mem_append.1 hz with hz | hz
      · exact ihx (by simp [h.1]) z hz
      · exact ihy (by simp [h.2]) z hz
  | lit | var | ternary | part | disp => intro pos h z hz; unfold cons at hz; cases hz

theorem remOf_ok {x y : Term} {d : Nat} (h : remOf x y = some d) (hx : x.eval ρ < 2 ^ 32) : 0 < d ∧ y.eval ρ ≤ x.eval ρ ∧ x.eval ρ - y.eval ρ = x.eval ρ % d := by
  unfold remOf at h
  split at h
  swap
  · cases h
  rename_i a M k d'
  simp only [Bool.cond_eq_ite, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h
  split at h
  swap
  · cases h
  rename_i hc; cases h
  obtain ⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩ := hc
  obtain rfl := sameT_eq c1
  have e1 : a.eval ρ * M / 2 ^ 32 / 2 ^ k = a.eval ρ / d := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
    exact magic c4 (by omega) c6 (by rw [show 32 + k - 32 = k by omega]; exact c7) hx
  have e2 : a.eval ρ * M / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' hx c3)
  have e3 := Nat.div_add_mod (a.eval ρ) d
  have e4 : a.eval ρ / d * d ≤ a.eval ρ := Nat.div_mul_le_self ..
  have e5 : (Term.binary (.mulLo 32) (.binary (.shr 32 false) (.binary (.mulHi 32 false) a (.lit M)) (.lit k)) (.lit d)).eval ρ = a.eval ρ / d * d := by
    simp only [Term.eval, op_mul, op_hi, op_shr _ _ _ c2 (by omega : k < 2 ^ 32)]
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt c3, Nat.mod_eq_of_lt e2, e1, Nat.mod_eq_of_lt (by omega)]
  rw [e5]
  refine ⟨c4, e4, ?_⟩
  rw [Nat.mul_comm] at e3; omega

theorem and_two {i : Iv} {x y z w : Nat} (h : i.two ∣ x) (hz : z = x &&& y) : z % 2 ^ w ≡ 0 [MOD Nat.gcd i.two (2 ^ w)] := by
  obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Nat.gcd_dvd_right i.two (2 ^ w))
  have h1 : 2 ^ e ∣ x := he ▸ (Nat.gcd_dvd_left ..).trans h
  have h2 : 2 ^ e ∣ 2 ^ w := he ▸ Nat.gcd_dvd_right ..
  rw [he]
  refine ((Nat.mod_modEq z (2 ^ w)).of_dvd h2).trans ?_
  change _ % _ = 0 % _
  rw [hz, Nat.and_mod_two_pow, Nat.mod_eq_zero_of_dvd h1]; simp

theorem orIv_ok (hb : Starts β) {w u v : Nat} {i j l : Iv} (h : InIv β u i) (h' : InIv β v j) (hl : orIv w i j = some l) : InIv β ((u ||| v) % 2 ^ w) l ∧ InIv β ((u ^^^ v) % 2 ^ w) l := by
  unfold orIv at hl
  simp only [Bool.cond_eq_ite, beq_dec, Bool.and_eq_true, decide_eq_true_eq] at hl
  split at hl
  swap
  · cases hl
  rename_i hc
  obtain ⟨-, h2, -⟩ := inIv_zero hb h hc.1
  obtain ⟨-, g2, -⟩ := inIv_zero hb h' hc.2
  have d1 := (Nat.gcd_dvd_left i.two j.two).trans (two_ok hb h hc.1)
  have d2 := (Nat.gcd_dvd_right i.two j.two).trans (two_ok hb h' hc.2)
  obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 ((Nat.gcd_dvd_left i.two j.two).trans (Nat.gcd_dvd_right (Nat.gcd i.m i.r) (2 ^ 64)))
  have hN : max i.hi j.hi < 2 ^ (Nat.log2 (max i.hi j.hi) + 1) := Nat.lt_log2_self
  have hu : u < 2 ^ (Nat.log2 (max i.hi j.hi) + 1) := lt_of_le_of_lt (h2.trans (le_max_left ..)) hN
  have hv : v < 2 ^ (Nat.log2 (max i.hi j.hi) + 1) := lt_of_le_of_lt (g2.trans (le_max_right ..)) hN
  have b1 := Nat.or_lt_two_pow hu hv
  have b2 := Nat.xor_lt_two_pow hu hv
  rw [he] at d1 d2
  have z1 : u % 2 ^ e = 0 := Nat.mod_eq_zero_of_dvd d1
  have z2 : v % 2 ^ e = 0 := Nat.mod_eq_zero_of_dvd d2
  have round : ∀ {z}, z < 2 ^ (Nat.log2 (max i.hi j.hi) + 1) → z % 2 ^ e = 0 → z ≤ 2 ^ (Nat.log2 (max i.hi j.hi) + 1) - Nat.gcd (Nat.gcd i.two j.two) (2 ^ (Nat.log2 (max i.hi j.hi) + 1)) := fun {z} hz h0 => by
    have k1 : Nat.gcd (Nat.gcd i.two j.two) (2 ^ (Nat.log2 (max i.hi j.hi) + 1)) ∣ 2 ^ (Nat.log2 (max i.hi j.hi) + 1) - z :=
      Nat.dvd_sub (Nat.gcd_dvd_right ..) ((Nat.gcd_dvd_left ..).trans (he ▸ Nat.dvd_of_mod_eq_zero h0))
    have := Nat.le_of_dvd (by omega) k1
    omega
  constructor
  · refine low_ok hb (inIv_of hb (Nat.zero_le _) (round b1 (by rw [Nat.or_mod_two_pow, z1, z2]; simp)) ?_) hl
    rw [he]; change _ % _ = 0 % _; rw [Nat.or_mod_two_pow, z1, z2]; simp
  · refine low_ok hb (inIv_of hb (Nat.zero_le _) (round b2 (by rw [Nat.xor_mod_two_pow, z1, z2]; simp)) ?_) hl
    rw [he]; change _ % _ = 0 % _; rw [Nat.xor_mod_two_pow, z1, z2]; simp

/-- **A term's value is in its range.** -/
theorem ivT_ok (hb : Starts β) {T : Nat → Option Iv} (hT : ∀ v i, T v = some i → InIv β (ρ v) i) : ∀ (n : Nat) {cs : List Con} {t : Term} {i : Iv}, (∀ c ∈ cs, c.Ok ρ) → ivT T n cs t = some i → InIv β (t.eval ρ) i := by
  intro n
  induction n with
  | zero => intro cs t i _ h; cases h
  | succ n ih =>
    intro cs t i hc h
    obtain ⟨j, hB, rfl⟩ := Option.map_eq_some_iff.1 (show (ivB T (ivT T n) cs t).map (refine cs t) = some i from h)
    clear h
    have h := hB; clear hB
    refine refine_ok hb hc ?_
    have ev : ∀ {t i}, ivT T n cs t = some i → InIv β (t.eval ρ) i := ih hc
    unfold ivB at h
    dsimp only at h
    split at h
    · cases h; exact lit_ok hb _
    · exact hT _ _ h
    · rename_i x w k
      obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b, h2, h⟩ := Option.bind_eq_some_iff.1 h
      rw [show Int.ofNat k = (k : Int) from rfl, disp_eval]
      exact low_ok hb (add_ok hb (ev h1) (lit_ok hb k) h2) h
    · rename_i x w
      obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
      simp only [Term.eval, bits, Nat.pow_zero, Nat.div_one]
      exact low_ok hb (ev h1) h
    · exact (ev h :)
    · obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b, h2, h⟩ := Option.bind_eq_some_iff.1 h
      simp only [Term.eval, op_cvt]
      exact low_ok hb (low_ok hb (ev h1) h2) h
    · cases h; exact upto_ok hb (op_popc ..)
    · rename_i w x y
      split at h
      · rename_i a ht
        obtain ⟨i, h1, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨j, h2, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨j2, h4, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨c, h3, h⟩ := Option.bind_eq_some_iff.1 h
        have e1 : (Term.binary (.add w) x y).eval ρ = (a.eval ρ + y.eval ρ * 2) % 2 ^ w := by
          unfold twice at ht
          split at ht
          · rename_i w' a' b
            simp only [Bool.cond_eq_ite, beq_dec, Bool.and_eq_true, decide_eq_true_eq] at ht
            split at ht
            · rename_i hc; cases ht; obtain ⟨rfl, hc⟩ := hc
              obtain rfl := sameT_eq hc
              simp only [Term.eval, op_add]; rw [Nat.mod_add_mod]; congr 1; omega
            · cases ht
          · cases ht
        rw [e1]
        exact low_ok hb (add_ok hb (ev h1) (mul_ok hb (ev h2) (lit_ok hb 2) h4) h3) h
      · obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨b, h2, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨c, h3, h⟩ := Option.bind_eq_some_iff.1 h
        simp only [Term.eval, op_add]
        exact low_ok hb (add_ok hb (ev h1) (ev h2) h3) h
    · rename_i w x y
      obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
      have g1 := ev h1
      split at h
      · rename_i d hd
        simp only [Bool.cond_eq_ite, beq_dec, blt_dec, Bool.and_eq_true, decide_eq_true_eq] at h
        split at h
        swap
        · cases h
        rename_i hc; cases h
        obtain ⟨⟨rfl, c2⟩, c3⟩ := hc
        obtain ⟨-, g2, -⟩ := inIv_zero hb g1 c2
        obtain ⟨h0, h2, h3⟩ := remOf_ok hd (lt_of_le_of_lt g2 c3)
        have h4 := Nat.mod_lt (x.eval ρ) h0
        simp only [Term.eval]; rw [op_sub _ _ _ h2, h3]
        exact upto_ok hb ((Nat.mod_le ..).trans (Nat.le_min.2 ⟨by omega, (Nat.mod_le ..).trans g2⟩))
      · split at h
        · rename_i l hl
          obtain ⟨b, h2, h3⟩ := Option.bind_eq_some_iff.1 hl
          obtain ⟨h4, h5⟩ := sub_ok hb g1 (ev h2) h3
          simp only [Term.eval]; rw [op_sub _ _ _ h4]
          exact low_ok hb h5 h
        · cases h
          have e1 : (Term.binary (.sub w) x y).eval ρ = ofInt w ((x.eval ρ : Int) - y.eval ρ) := rfl
          rw [e1]
          have h2 : (0 : Int) < 2 ^ w := by positivity
          have h3 := Int.emod_lt_of_pos ((x.eval ρ : Int) - y.eval ρ) h2
          have h4 := Int.emod_nonneg ((x.eval ρ : Int) - y.eval ρ) h2.ne'
          have hp : ((2 : Int) ^ w) = ((2 ^ w : Nat) : Int) := by push_cast; rfl
          exact upto_ok hb (by simp only [ofInt]; omega)
    · obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b, h2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨a', h3, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b', h4, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨c, h5, h⟩ := Option.bind_eq_some_iff.1 h
      simp only [Term.eval, op_mul]; rw [Nat.mul_mod]
      exact low_ok hb (mul_ok hb (low_ok hb (ev h1) h3) (low_ok hb (ev h2) h4) h5) h
    · obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b, h2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨a', h3, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b', h4, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨c, h5, h⟩ := Option.bind_eq_some_iff.1 h
      simp only [Bool.cond_eq_ite, blt_dec, decide_eq_true_eq] at h
      split at h
      swap
      · cases h
      rename_i hc; cases h
      have hm := mul_ok hb (low_ok hb (ev h1) h3) (low_ok hb (ev h2) h4) h5
      have h0 : j.b = 0 := by
        unfold Iv.mul at h5
        simp only [Bool.cond_eq_ite] at h5
        repeat' split at h5
        all_goals first | (cases h5; rfl) | cases h5
      simp only [Term.eval]; rw [op_wide _ _ _ (lt_of_le_of_lt (inIv_zero hb hm h0).2.1 hc)]
      exact hm
    · obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b, h2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨a', h3, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b', h4, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨c, h5, h⟩ := Option.bind_eq_some_iff.1 h
      simp only [Term.eval, op_hi]
      exact div_ok hb (mul_ok hb (low_ok hb (ev h1) h3) (low_ok hb (ev h2) h4) h5) h
    · obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b, h2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨k, h3, h⟩ := Option.bind_eq_some_iff.1 h
      simp only [Bool.cond_eq_ite, ble_dec, blt_dec, Bool.and_eq_true, decide_eq_true_eq] at h
      split at h
      swap
      · cases h
      rename_i hc
      obtain ⟨c, h5, h⟩ := Option.bind_eq_some_iff.1 h
      simp only [Term.eval]; rw [const_ok hb (ev h2) h3, op_shl _ _ _ hc.1 hc.2]
      exact low_ok hb (mul_ok hb (ev h1) (lit_ok hb _) h5) h
    · obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b, h2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨k, h3, h⟩ := Option.bind_eq_some_iff.1 h
      simp only [Bool.cond_eq_ite, ble_dec, blt_dec, Bool.and_eq_true, decide_eq_true_eq] at h
      split at h
      swap
      · cases h
      rename_i hc
      obtain ⟨c, h5, h⟩ := Option.bind_eq_some_iff.1 h
      simp only [Term.eval]; rw [const_ok hb (ev h2) h3, op_shr _ _ _ hc.1 hc.2]
      exact div_ok hb (low_ok hb (ev h1) h5) h
    · rename_i w x y
      obtain ⟨b, h2, h⟩ := Option.bind_eq_some_iff.1 h
      simp only [Bool.cond_eq_ite, beq_dec, decide_eq_true_eq] at h
      split at h
      swap
      · cases h
      rename_i hc
      obtain ⟨-, g2, -⟩ := inIv_zero hb (ev h2) hc
      simp only [Term.eval, op_and]
      have k1 : (x.eval ρ &&& y.eval ρ) % 2 ^ w ≤ b.hi := (Nat.mod_le ..).trans (Nat.and_le_right.trans g2)
      have d2 : (x.eval ρ &&& y.eval ρ) % 2 ^ w ≡ 0 [MOD Nat.gcd b.two (2 ^ w)] := and_two (two_ok hb (ev h2) hc) (by rw [Nat.and_comm])
      split at h
      · rename_i a h1
        split at h <;> cases h
        · rename_i h0
          obtain ⟨-, f2, -⟩ := inIv_zero hb (ev h1) h0
          have d1 : (x.eval ρ &&& y.eval ρ) % 2 ^ w ≡ 0 [MOD Nat.gcd a.two (2 ^ w)] := and_two (two_ok hb (ev h1) h0) rfl
          refine inIv_of hb (Nat.zero_le _) (Nat.le_min.2 ⟨(Nat.mod_le ..).trans (Nat.and_le_left.trans f2), k1⟩) ?_
          rcases max_choice (Nat.gcd a.two (2 ^ w)) (Nat.gcd b.two (2 ^ w)) with e | e
          · change _ ≡ 0 [MOD max _ _]; rw [e]; exact d1
          · change _ ≡ 0 [MOD max _ _]; rw [e]; exact d2
        · exact inIv_of hb (Nat.zero_le _) k1 d2
      · cases h; exact inIv_of hb (Nat.zero_le _) k1 d2
    · obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b, h2, h⟩ := Option.bind_eq_some_iff.1 h
      simp only [Term.eval, op_or]; exact (orIv_ok hb (ev h1) (ev h2) h).1
    · obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b, h2, h⟩ := Option.bind_eq_some_iff.1 h
      simp only [Term.eval, op_xor]; exact (orIv_ok hb (ev h1) (ev h2) h).2
    · rename_i w x y
      obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b, h2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨a', h3, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b', h4, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨c, h5, rfl⟩ := Option.map_eq_some_iff.1 h
      have g1 := low_ok hb (ev h1) h3
      have g2 := low_ok hb (ev h2) h4
      have h6 := h5
      unfold Iv.join at h6
      simp only [Term.eval, op_min]
      have g : InIv β (min (x.eval ρ % 2 ^ w) (y.eval ρ % 2 ^ w)) c := by
        rcases min_choice (x.eval ρ % 2 ^ w) (y.eval ρ % 2 ^ w) with e | e <;> rw [e]
        · exact join_left g1 h5
        · exact join_right g2 h5
      by_cases h0 : c.b = 0
      · have e1 : a'.b = 0 ∧ b'.b = 0 := by
          simp only [Bool.cond_eq_ite, beq_dec, decide_eq_true_eq] at h6
          split at h6
          · rename_i hq; cases h6; exact ⟨h0, hq ▸ h0⟩
          · cases h6
        obtain ⟨f1, f2, -⟩ := inIv_zero hb g1 e1.1
        obtain ⟨f3, f4, -⟩ := inIv_zero hb g2 e1.2
        obtain ⟨-, f5, -⟩ := inIv_zero hb g h0
        exact meet_ok hb g (Nat.zero_le _) (Nat.le_min.2 ⟨(min_le_left ..).trans f2, (min_le_right ..).trans f4⟩)
      · unfold Iv.meet
        rw [beq_dec, decide_eq_false h0]; exact g
    · rename_i w x y
      obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b, h2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨a', h3, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b', h4, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨c, h5, rfl⟩ := Option.map_eq_some_iff.1 h
      have g1 := low_ok hb (ev h1) h3
      have g2 := low_ok hb (ev h2) h4
      have h6 := h5
      unfold Iv.join at h6
      simp only [Term.eval, op_max]
      have g : InIv β (max (x.eval ρ % 2 ^ w) (y.eval ρ % 2 ^ w)) c := by
        rcases max_choice (x.eval ρ % 2 ^ w) (y.eval ρ % 2 ^ w) with e | e <;> rw [e]
        · exact join_left g1 h5
        · exact join_right g2 h5
      by_cases h0 : c.b = 0
      · have e1 : a'.b = 0 ∧ b'.b = 0 := by
          simp only [Bool.cond_eq_ite, beq_dec, decide_eq_true_eq] at h6
          split at h6
          · rename_i hq; cases h6; exact ⟨h0, hq ▸ h0⟩
          · cases h6
        obtain ⟨f1, f2, -⟩ := inIv_zero hb g1 e1.1
        obtain ⟨f3, f4, -⟩ := inIv_zero hb g2 e1.2
        obtain ⟨-, f5, -⟩ := inIv_zero hb g h0
        exact meet_ok hb g (Nat.max_le.2 ⟨f1.trans (le_max_left ..), f3.trans (le_max_right ..)⟩) f5
      · unfold Iv.meet
        rw [beq_dec, decide_eq_false h0]; exact g
    · cases h
      simp only [Term.eval, op_setp]
      exact upto_ok hb (by split <;> omega)
    · obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b, h2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨c, h3, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨a', h4, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b', h5, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨p, h6, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨q, h7, h⟩ := Option.bind_eq_some_iff.1 h
      simp only [Term.eval, op_mad]; rw [Nat.add_mod, Nat.mul_mod, ← Nat.add_mod]
      exact low_ok hb (add_ok hb (mul_ok hb (low_ok hb (ev h1) h4) (low_ok hb (ev h2) h5) h6) (ev h3) h7) h
    · rename_i x y z
      obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b, h2, h⟩ := Option.bind_eq_some_iff.1 h
      simp only [Term.eval, op_sel]
      have key : ∀ pos, (z.eval ρ ≠ 0 ↔ pos = true) → ∀ c ∈ cs ++ cons (ivT T n cs) pos z, c.Ok ρ := fun pos hp c hm => by
        rcases List.mem_append.1 hm with hm | hm
        · exact hc c hm
        · exact cons_ok hb (fun t i h => ev h) hp c hm
      split
      · rename_i h0
        exact join_right (ih (key false (by simp [h0])) h2) h
      · rename_i h0
        exact join_left (ih (key true (by simp [h0])) h1) h
    · cases h

end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.ivT_ok
