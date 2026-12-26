import Kernels.MegaMoeEightGpus.Iv
import Kernels.MegaMoeEightGpus.Scan

/-! # The range of a term's value -/

namespace Lachesis.MegaMoeEightGpus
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

/-- Division by multiplying: `M` stands for `2 ^ s / d`, a little more, and `a` is too small to feel it. -/
theorem magic {M s d a : Nat} (h0 : 0 < d) (h1 : 2 ^ s ≤ M * d) (h2 : a * (M * d - 2 ^ s) < 2 ^ s) : a * M / 2 ^ s = a / d := by
  have hd := Nat.div_add_mod a d
  have hr := Nat.mod_lt a h0
  generalize a / d = q at *
  generalize a % d = r at *
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h1
  rw [he, Nat.add_sub_cancel_left] at h2
  have key : a * M * d = a * 2 ^ s + a * e := by rw [Nat.mul_assoc, he, Nat.mul_add]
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

/-- A term's low `w` bits. -/
abbrev bitsT (w : Nat) (x : Term) : Term := .part x 0 w
/-- Whether a number is known to have at most `w` bits. -/
def fitsIn (w : Nat) (i : Option Iv) : Bool := i.any fun i => Nat.beq i.b 0 && Nat.blt i.hi (2 ^ w)

/-- What a condition's truth tells. A comparison is of its operands' low bits; it tells of the operands where these are all. -/
def cons (ev : Term → Option Iv) (pos : Bool) : Term → List Con
  | .unary .mov c => cons ev pos c
  | .binary (.setp c w sg) x y => match ev (bitsT w x), ev (bitsT w y) with
    | some i, some j => bif Nat.beq i.b 0 && Nat.beq j.b 0 && (!sg || Nat.ble 1 w && Nat.blt i.hi (2 ^ (w - 1)) && Nat.blt j.hi (2 ^ (w - 1))) then
        let c := bif pos then c else neg c
        told2 c (bitsT w x) (bitsT w y) i j ++ ((bif fitsIn w (ev x) then told2 c x (bitsT w y) i j else []) ++ bif fitsIn w (ev y) then told2 c (bitsT w x) y i j else []) else []
    | _, _ => []
  | .binary (.and _) a b => bif pos then cons ev pos a ++ cons ev pos b else []
  | .binary (.or w) a b => match ev a, ev b with
    | some i, some j => bif !pos && Nat.beq i.b 0 && Nat.beq j.b 0 && Nat.blt i.hi (2 ^ w) && Nat.blt j.hi (2 ^ w) then cons ev pos a ++ cons ev pos b else []
    | _, _ => []
  | _ => []

/-- `x * M / 2 ^ (w + k)` is `x / d` for all `w`-bit `x` up to `hi`. -/
def isDiv (w hi k M d : Nat) : Bool := Nat.ble k w && Nat.blt k (2 ^ 32) && Nat.blt M (2 ^ w) && Nat.blt 0 d && Nat.blt d (2 ^ w) && Nat.blt hi (2 ^ w) && Nat.ble (2 ^ (w + k)) (M * d) && Nat.blt (hi * (M * d - 2 ^ (w + k))) (2 ^ (w + k))
/-- A remainder of a number up to `hi`, taken by multiplying: `x - x * M / 2 ^ w / 2 ^ k * d`. -/
def remOf (w hi : Nat) (x y : Term) : Option Nat := match y with
  | .binary (.mulLo w1) (.binary (.shr w2 false) (.binary (.mulHi w3 false) a (.lit M)) (.lit k)) (.lit d) =>
    bif Nat.beq w w1 && Nat.beq w w2 && Nat.beq w w3 && sameT a x && isDiv w hi k M d then some d else none
  | .binary (.mulLo w1) (.binary (.mulHi w3 false) a (.lit M)) (.lit d) => bif Nat.beq w w1 && Nat.beq w w3 && sameT a x && isDiv w hi 0 M d then some d else none
  | _ => none

/-- `or` and `xor`: a sum, where the one is a multiple of a power of two above the other; else the low bits set to nothing, and how many bits they have. -/
def orIv (w : Nat) (i j : Iv) : Option Iv := bif Nat.beq i.b 0 && Nat.beq j.b 0 then
  bif Nat.blt j.hi i.two then (i.add j).bind (·.low w) else (⟨0, 0, 2 ^ (Nat.log2 (Nat.max i.hi j.hi) + 1) - Nat.gcd (Nat.gcd i.two j.two) (2 ^ (Nat.log2 (Nat.max i.hi j.hi) + 1)), Nat.gcd i.two j.two, 0⟩ : Iv).low w else none

/-- `a` of `(a + y) + y`. -/
def twice (w : Nat) (x y : Term) : Option Term := match x with
  | .binary (.add w') a b => bif Nat.beq w w' && sameT b y then some a else none
  | _ => none

/-- A summand of a `w`-bit sum: the number, or its low bits. -/
def addend (ev : Term → Option Iv) (w : Nat) (x : Term) : Option Iv := match ev x with | some i => some i | none => ev (bitsT w x)

def ivB (T : Nat → Option Iv) (all : List Con → Term → Option Iv) (cs : List Con) (t : Term) : Option Iv :=
  let ev := all cs
  match t with
  | .lit k => some (Iv.lit k)
  | .var v => T v
  | .disp x w (.ofNat k) => (addend ev w x).bind fun i => (i.add (Iv.lit k)).bind (·.low w)
  | .part x 0 w => (ev x).bind (·.low w)
  | .unary .mov x => ev x
  | .unary (.cvt a b false) x => bif Nat.blt a 32 && Nat.ble 32 b then (ev (.unary (.cvt 32 b false) x)).bind (·.low a) else (ev (bitsT b x)).bind (·.low a)
  | .unary (.popc w) _ => some (Iv.upto w)
  | .binary (.add w) x y => match twice w x y with
    | some a => (addend ev w a).bind fun i => (addend ev w y).bind fun j => (j.mul (Iv.lit 2)).bind fun j => (i.add j).bind (·.low w)
    | none => (addend ev w x).bind fun i => (addend ev w y).bind fun j => (i.add j).bind (·.low w)
  | .binary (.sub w) x y => (ev x).bind fun i => match (bif Nat.beq i.b 0 then remOf w i.hi x y else none) with
    | some d => some (Iv.upto (Nat.min (d - 1) i.hi))
    | none => ((ev y).bind i.sub).bind (·.low w)
  | .binary (.mulLo w) x y => (ev (bitsT w x)).bind fun i => (ev (bitsT w y)).bind fun j => (i.mul j).bind (·.low w)
  | .binary (.mulWide w false) x y => (ev (bitsT w x)).bind fun i => (ev (bitsT w y)).bind fun j => (i.mul j).bind fun l => bif Nat.blt l.hi (2 ^ (2 * w)) then some l else none
  | .binary (.mulHi w false) x y => (ev (bitsT w x)).bind fun i => (ev (bitsT w y)).bind fun j => (i.mul j).bind (·.div (2 ^ w))
  | .binary (.shl w) x y => (addend ev w x).bind fun i => (ev y).bind fun j => j.const.bind fun k => bif Nat.ble k w && Nat.blt k (2 ^ 32) then (i.mul (Iv.lit (2 ^ k))).bind (·.low w) else none
  | .binary (.shr w false) x y => (ev (bitsT w x)).bind fun i => (ev y).bind fun j => j.const.bind fun k => bif Nat.ble k w && Nat.blt k (2 ^ 32) then i.div (2 ^ k) else none
  | .binary (.and w) x y => (ev (bitsT w y)).bind fun j => bif Nat.beq j.b 0 then (match ev (bitsT w x) with
    | some i => bif Nat.beq i.b 0 then some ⟨0, 0, Nat.min i.hi j.hi, Nat.max (Nat.gcd i.two (2 ^ w)) (Nat.gcd j.two (2 ^ w)), 0⟩ else some ⟨0, 0, j.hi, Nat.gcd j.two (2 ^ w), 0⟩
    | none => some ⟨0, 0, j.hi, Nat.gcd j.two (2 ^ w), 0⟩) else none
  | .binary (.or w) x y => (ev (bitsT w x)).bind fun i => (ev (bitsT w y)).bind fun j => orIv w i j
  | .binary (.xor w) x y => (ev (bitsT w x)).bind fun i => (ev (bitsT w y)).bind fun j => orIv w i j
  | .binary (.min w false) x y => (ev (bitsT w x)).bind fun i => (ev (bitsT w y)).bind fun j => i.join j |>.map fun l => l.meet 0 (Nat.min i.hi j.hi)
  | .binary (.max w false) x y => (ev (bitsT w x)).bind fun i => (ev (bitsT w y)).bind fun j => i.join j |>.map fun l => l.meet (Nat.max i.lo j.lo) l.hi
  | .binary (.setp ..) _ _ => some (Iv.upto 1)
  | .ternary (.madLo w) x y z => (ev (bitsT w x)).bind fun i => (ev (bitsT w y)).bind fun j => (addend ev w z).bind fun l => (i.mul j).bind fun p => (p.add l).bind (·.low w)
  | .ternary .selp x y z => (all (cs ++ cons ev true z) x).bind fun i => (all (cs ++ cons ev false z) y).bind fun j => i.join j
  | _ => none

/-- How many bits an operation's result has at most, whatever it is of. -/
def outW : Term → Option Nat
  | .disp _ w _ => some w
  | .part _ _ w => some w
  | .unary (.cvt a _ false) _ => some a
  | .binary (.add w) .. | .binary (.sub w) .. | .binary (.mulLo w) .. | .binary (.mulHi w false) .. | .binary (.shl w) .. | .binary (.shr w false) .. | .binary (.and w) .. | .binary (.or w) .. | .binary (.xor w) .. | .binary (.min w false) .. | .binary (.max w false) .. => some w
  | .binary (.mulWide w false) .. => some (2 * w)
  | .ternary (.madLo w) .. => some w
  | _ => none

/-- The range of a term, under conditions; where nothing else is known, all numbers of its result's bits. -/
def ivT (T : Nat → Option Iv) : Nat → List Con → Term → Option Iv
  | 0, _, _ => none
  | n + 1, cs, t => ((ivB T (ivT T n) cs t).or ((outW t).map fun w => Iv.upto (2 ^ w - 1))).map (refine cs t)

variable {β : Nat → Nat → Prop} {ρ : Valuation}

theorem refine_ok (hb : Origins β) {t : Term} : ∀ {cs : List Con} {i : Iv}, (∀ c ∈ cs, c.Ok ρ) → InIv β (t.eval ρ) i → InIv β (t.eval ρ) (refine cs t i)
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

theorem toInt_mod {w x : Nat} : toInt w (x % 2 ^ w) = toInt w x := by unfold toInt; rw [Nat.mod_mod]
theorem bitsT_eval {w : Nat} {x : Term} : (bitsT w x).eval ρ = x.eval ρ % 2 ^ w := by simp only [Term.eval, bits, Nat.pow_zero, Nat.div_one]
theorem cons_ok (hb : Origins β) {ev : Term → Option Iv} (he : ∀ t i, ev t = some i → InIv β (t.eval ρ) i) : ∀ {c : Term} {pos : Bool}, (c.eval ρ ≠ 0 ↔ pos = true) → ∀ z ∈ cons ev pos c, z.Ok ρ := by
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
      simp only [Bool.and_eq_true, beq_dec, ble_dec, blt_dec, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hz
      split at hz
      swap
      · cases hz
      rename_i hc
      obtain ⟨⟨c1, c2⟩, c3⟩ := hc
      have g1 := he _ _ hi
      have g2 := he _ _ hj
      rw [bitsT_eval] at g1 g2
      obtain ⟨h1, h2, -⟩ := inIv_zero hb g1 c1
      obtain ⟨h3, h4, -⟩ := inIv_zero hb g2 c2
      have hon : c.on w sg (x.eval ρ) (y.eval ρ) = c.test (x.eval ρ % 2 ^ w : Nat) (y.eval ρ % 2 ^ w : Nat) := by
        unfold Cmp.on
        cases sg with
        | true =>
          obtain ⟨⟨c3, c4⟩, c5⟩ := c3.resolve_left (by decide)
          simp only [ite_true]; rw [← toInt_mod, toInt_small c3 (by omega), ← toInt_mod (x := y.eval ρ), toInt_small c3 (by omega)]
        | false => simp only [Bool.false_eq_true, ite_false]
      simp only [Term.eval, op_setp, hon] at h
      have ht : (bif pos then c else neg c).test (x.eval ρ % 2 ^ w : Nat) (y.eval ρ % 2 ^ w : Nat) = true := by
        cases pos with
        | true => simp only [Bool.cond_true]; by_contra hf; rw [Bool.not_eq_true] at hf; rw [hf] at h; simp at h
        | false => simp only [Bool.cond_false]; rw [neg_test]; by_contra hf; simp only [Bool.not_eq_true', Bool.not_eq_false] at hf; rw [hf] at h; simp at h
      have fit : ∀ {u : Term}, fitsIn w (ev u) = true → u.eval ρ = u.eval ρ % 2 ^ w := fun {u} hu => by
        obtain ⟨r, a1, a2⟩ := (Option.any_eq_true _ _).1 hu
        rw [Bool.and_eq_true, beq_dec, blt_dec, decide_eq_true_eq, decide_eq_true_eq] at a2
        exact (Nat.mod_eq_of_lt (lt_of_le_of_lt (inIv_zero hb (he _ _ a1) a2.1).2.1 a2.2)).symm
      have key : ∀ {u v : Term}, u.eval ρ = x.eval ρ % 2 ^ w → v.eval ρ = y.eval ρ % 2 ^ w → ∀ z ∈ told2 (if pos = true then c else neg c) u v i j, z.Ok ρ := fun {u v} e1 e2 => by
        rw [← Bool.cond_eq_ite]; exact told2_ok (by rw [e1]; exact h1) (by rw [e1]; exact h2) (by rw [e2]; exact h3) (by rw [e2]; exact h4) (by rw [e1, e2]; exact ht)
      simp only [List.mem_append, Bool.cond_eq_ite] at hz
      rcases hz with hz | hz | hz
      · exact key bitsT_eval bitsT_eval z hz
      · split at hz
        · rename_i hu; exact key (fit hu) bitsT_eval z hz
        · cases hz
      · split at hz
        · rename_i hu; exact key bitsT_eval (fit hu) z hz
        · cases hz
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

theorem isDiv_ok {w hi k M d x : Nat} (h : isDiv w hi k M d = true) (hx : x ≤ hi) : 0 < d ∧ (AluOp.apply (.mulLo w) [AluOp.apply (.shr w false) [AluOp.apply (.mulHi w false) [x, M], k], d]) = x / d * d ∧ (k = 0 → (AluOp.apply (.mulLo w) [AluOp.apply (.mulHi w false) [x, M], d]) = x / d * d) := by
  unfold isDiv at h
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩ := h
  have hx' : x < 2 ^ w := lt_of_le_of_lt hx c6
  have e1 : x * M / 2 ^ w / 2 ^ k = x / d := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
    exact magic c4 c7 (lt_of_le_of_lt (Nat.mul_le_mul_right _ hx) c8)
  have e2 : x * M / 2 ^ w < 2 ^ w := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' hx' c3)
  have e4 : x / d * d ≤ x := Nat.div_mul_le_self ..
  refine ⟨c4, ?_, fun h0 => ?_⟩
  · rw [op_mul, op_hi, op_shr _ _ _ c1 c2, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt c3, Nat.mod_eq_of_lt e2, e1, Nat.mod_eq_of_lt (lt_of_le_of_lt e4 hx')]
  · subst h0
    rw [Nat.pow_zero, Nat.div_one] at e1
    rw [op_mul, op_hi, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt c3, e1, Nat.mod_eq_of_lt (lt_of_le_of_lt e4 hx')]
theorem remOf_ok {w hi : Nat} {x y : Term} {d : Nat} (h : remOf w hi x y = some d) (hx : x.eval ρ ≤ hi) : 0 < d ∧ y.eval ρ ≤ x.eval ρ ∧ x.eval ρ - y.eval ρ = x.eval ρ % d := by
  have key : 0 < d ∧ y.eval ρ = x.eval ρ / d * d := by
    unfold remOf at h
    split at h
    · simp only [Bool.cond_eq_ite, Bool.and_eq_true, beq_dec, decide_eq_true_eq] at h
      split at h <;> cases h
      rename_i hc
      obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, c1⟩, c2⟩ := hc
      obtain rfl := sameT_eq c1
      obtain ⟨h0, h1, -⟩ := isDiv_ok c2 hx
      exact ⟨h0, by simp only [Term.eval]; exact h1⟩
    · simp only [Bool.cond_eq_ite, Bool.and_eq_true, beq_dec, decide_eq_true_eq] at h
      split at h <;> cases h
      rename_i hc
      obtain ⟨⟨⟨rfl, rfl⟩, c1⟩, c2⟩ := hc
      obtain rfl := sameT_eq c1
      obtain ⟨h0, -, h1⟩ := isDiv_ok c2 hx
      exact ⟨h0, by simp only [Term.eval]; exact h1 rfl⟩
    · cases h
  obtain ⟨h0, h1⟩ := key
  have e3 := Nat.div_add_mod (x.eval ρ) d
  have e4 : x.eval ρ / d * d ≤ x.eval ρ := Nat.div_mul_le_self ..
  rw [h1]
  refine ⟨h0, e4, ?_⟩
  rw [Nat.mul_comm] at e3; omega

theorem and_two {i : Iv} {x y z w : Nat} (h : i.two ∣ x) (hz : z = x &&& y) : z % 2 ^ w ≡ 0 [MOD Nat.gcd i.two (2 ^ w)] := by
  obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Nat.gcd_dvd_right i.two (2 ^ w))
  have h1 : 2 ^ e ∣ x := he ▸ (Nat.gcd_dvd_left ..).trans h
  have h2 : 2 ^ e ∣ 2 ^ w := he ▸ Nat.gcd_dvd_right ..
  rw [he]
  refine ((Nat.mod_modEq z (2 ^ w)).of_dvd h2).trans ?_
  change _ % _ = 0 % _
  rw [hz, Nat.and_mod_two_pow, Nat.mod_eq_zero_of_dvd h1]; simp

/-- Two numbers without a bit in common. -/
theorem or_add {e u v : Nat} (h : 2 ^ e ∣ u) (hv : v < 2 ^ e) : u ||| v = u + v ∧ u ^^^ v = u + v := by
  obtain ⟨a, rfl⟩ := h
  have h1 : 2 ^ e * a ||| v = 2 ^ e * a + v := (Nat.two_pow_add_eq_or_of_lt hv a).symm
  refine ⟨h1, Eq.trans ?_ h1⟩
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow_mul]
  by_cases hi : e ≤ i
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hi))]; simp
  · simp [hi]
theorem orIv_ok (hb : Origins β) {w u v : Nat} {i j l : Iv} (h : InIv β u i) (h' : InIv β v j) (hl : orIv w i j = some l) : InIv β ((u ||| v) % 2 ^ w) l ∧ InIv β ((u ^^^ v) % 2 ^ w) l := by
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
  split at hl
  · rename_i hlt
    rw [blt_dec, decide_eq_true_eq] at hlt
    obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Nat.gcd_dvd_right (Nat.gcd i.m i.r) (2 ^ 64))
    have he : i.two = 2 ^ e := he
    obtain ⟨p1, p2⟩ := or_add (he ▸ two_ok hb h hc.1) (lt_of_le_of_lt g2 (he ▸ hlt))
    obtain ⟨l0, q1, q2⟩ := Option.bind_eq_some_iff.1 hl
    rw [p1, p2]
    exact ⟨low_ok hb (add_ok hb h h' q1) q2, low_ok hb (add_ok hb h h' q1) q2⟩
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

theorem ofInt_lt (w : Nat) (x : Int) : ofInt w x < 2 ^ w := by
  have h2 : (0 : Int) < 2 ^ w := by positivity
  have h3 := Int.emod_lt_of_pos x h2
  have h4 := Int.emod_nonneg x h2.ne'
  have hp : ((2 : Int) ^ w) = ((2 ^ w : Nat) : Int) := by push_cast; rfl
  simp only [ofInt]; omega
theorem outW_ok {w : Nat} : ∀ {t : Term}, outW t = some w → t.eval ρ < 2 ^ w := by
  have hp := Nat.two_pow_pos
  intro t h
  unfold outW at h
  split at h <;> cases h
  · exact ofInt_lt ..
  · exact Nat.mod_lt _ (hp _)
  · simp only [Term.eval, op_cvt]; exact Nat.mod_lt _ (hp _)
  · exact Nat.mod_lt _ (hp _)
  · exact ofInt_lt ..
  · exact Nat.mod_lt _ (hp _)
  · simp only [Term.eval, op_hi]; exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' (Nat.mod_lt _ (hp _)) (Nat.mod_lt _ (hp _)))
  · exact Nat.mod_lt _ (hp _)
  · rename_i x y
    have e : (Term.binary (.shr w false) x y).eval ρ = (x.eval ρ % 2 ^ w) >>> Nat.min (y.eval ρ % 2 ^ 32) w := rfl
    rw [e, Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self ..) (Nat.mod_lt _ (hp _))
  · exact Nat.mod_lt _ (hp _)
  · exact Nat.mod_lt _ (hp _)
  · exact Nat.mod_lt _ (hp _)
  · simp only [Term.eval, op_min]; exact lt_of_le_of_lt (min_le_left ..) (Nat.mod_lt _ (hp _))
  · simp only [Term.eval, op_max]; exact max_lt (Nat.mod_lt _ (hp _)) (Nat.mod_lt _ (hp _))
  · rename_i w x y
    have e : (Term.binary (.mulWide w false) x y).eval ρ = ofInt (2 * w) (((x.eval ρ % 2 ^ w * (y.eval ρ % 2 ^ w) : Nat) : Int)) := by push_cast; rfl
    rw [e]; exact ofInt_lt ..
  · exact Nat.mod_lt _ (hp _)

/-- **A term's value is in its range.** -/
theorem ivT_ok (hb : Origins β) {T : Nat → Option Iv} (hT : ∀ v i, T v = some i → InIv β (ρ v) i) : ∀ (n : Nat) {cs : List Con} {t : Term} {i : Iv}, (∀ c ∈ cs, c.Ok ρ) → ivT T n cs t = some i → InIv β (t.eval ρ) i := by
  intro n
  induction n with
  | zero => intro cs t i _ h; cases h
  | succ n ih =>
    intro cs t i hc h
    obtain ⟨j, hB, rfl⟩ := Option.map_eq_some_iff.1 (show ((ivB T (ivT T n) cs t).or ((outW t).map fun w => Iv.upto (2 ^ w - 1))).map (refine cs t) = some i from h)
    clear h
    refine refine_ok hb hc ?_
    rw [Option.or_eq_some_iff] at hB
    rcases hB with h | ⟨-, h⟩
    swap
    · obtain ⟨w, h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have := outW_ok (ρ := ρ) h1
      exact upto_ok hb (by omega)
    have ev : ∀ {t i}, ivT T n cs t = some i → InIv β (t.eval ρ) i := ih hc
    have lo : ∀ {w x i}, ivT T n cs (bitsT w x) = some i → InIv β (x.eval ρ % 2 ^ w) i := fun h => by have := ev h; rwa [bitsT_eval] at this
    have ad : ∀ {w x i}, addend (ivT T n cs) w x = some i → ∃ u, u % 2 ^ w = x.eval ρ % 2 ^ w ∧ InIv β u i := fun {w x i} h => by
      unfold addend at h
      split at h
      · rename_i j hj; cases h; exact ⟨_, rfl, ev hj⟩
      · exact ⟨_, Nat.mod_mod _ _, lo h⟩
    unfold ivB at h
    dsimp only at h
    split at h
    · cases h; exact lit_ok hb _
    · exact hT _ _ h
    · rename_i x w k
      obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b, h2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨u, h3, h4⟩ := ad h1
      rw [show Int.ofNat k = (k : Int) from rfl, disp_eval, Nat.add_mod, ← h3, ← Nat.add_mod]
      exact low_ok hb (add_ok hb h4 (lit_ok hb k) h2) h
    · rename_i x w
      obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
      simp only [Term.eval, bits, Nat.pow_zero, Nat.div_one]
      exact low_ok hb (ev h1) h
    · exact (ev h :)
    · rename_i a0 b0 x
      rw [Bool.cond_eq_ite] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, blt_dec, ble_dec, decide_eq_true_eq] at hc
        obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
        have h2 := low_ok hb (ev h1) h
        simp only [Term.eval, op_cvt] at h2 ⊢
        rwa [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hc.1.le)] at h2
      obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
      simp only [Term.eval, op_cvt]
      exact low_ok hb (lo h1) h
    · cases h; exact upto_ok hb (op_popc ..)
    · rename_i w x y
      split at h
      · rename_i a ht
        obtain ⟨i, h1, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨j, h2, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨j2, h4, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨c, h3, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨u, u1, u2⟩ := ad h1
        obtain ⟨v, v1, v2⟩ := ad h2
        have e1 : (Term.binary (.add w) x y).eval ρ = (u + v * 2) % 2 ^ w := by
          have e2 : (Term.binary (.add w) x y).eval ρ = (a.eval ρ + y.eval ρ * 2) % 2 ^ w := by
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
          rw [e2, Nat.add_mod, ← u1, Nat.mul_mod, ← v1, ← Nat.mul_mod, ← Nat.add_mod]
        rw [e1]
        exact low_ok hb (add_ok hb u2 (mul_ok hb v2 (lit_ok hb 2) h4) h3) h
      · obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨b, h2, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨c, h3, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨u, u1, u2⟩ := ad h1
        obtain ⟨v, v1, v2⟩ := ad h2
        simp only [Term.eval, op_add]
        rw [Nat.add_mod, ← u1, ← v1, ← Nat.add_mod]
        exact low_ok hb (add_ok hb u2 v2 h3) h
    · rename_i w x y
      obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
      have g1 := ev h1
      split at h
      · rename_i d hd
        cases h
        rw [Bool.cond_eq_ite] at hd
        split at hd
        swap
        · cases hd
        rename_i c2
        rw [beq_dec, decide_eq_true_eq] at c2
        obtain ⟨-, g2, -⟩ := inIv_zero hb g1 c2
        obtain ⟨h0, h2, h3⟩ := remOf_ok hd g2
        have h4 := Nat.mod_lt (x.eval ρ) h0
        simp only [Term.eval]; rw [op_sub _ _ _ h2, h3]
        exact upto_ok hb ((Nat.mod_le ..).trans (Nat.le_min.2 ⟨by omega, (Nat.mod_le ..).trans g2⟩))
      · obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨b, h2, h3⟩ := Option.bind_eq_some_iff.1 hl
        obtain ⟨h4, h5⟩ := sub_ok hb g1 (ev h2) h3
        simp only [Term.eval]; rw [op_sub _ _ _ h4]
        exact low_ok hb h5 h
    · obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b, h2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨c, h5, h⟩ := Option.bind_eq_some_iff.1 h
      simp only [Term.eval, op_mul]; rw [Nat.mul_mod]
      exact low_ok hb (mul_ok hb (lo h1) (lo h2) h5) h
    · obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b, h2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨c, h5, h⟩ := Option.bind_eq_some_iff.1 h
      simp only [Bool.cond_eq_ite, blt_dec, decide_eq_true_eq] at h
      split at h
      swap
      · cases h
      rename_i hc; cases h
      have hm := mul_ok hb (lo h1) (lo h2) h5
      have h0 : j.b = 0 := by
        unfold Iv.mul at h5
        simp only [Bool.cond_eq_ite] at h5
        repeat' split at h5
        all_goals first | (cases h5; rfl) | cases h5
      simp only [Term.eval]; rw [op_wide _ _ _ (lt_of_le_of_lt (inIv_zero hb hm h0).2.1 hc)]
      exact hm
    · obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b, h2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨c, h5, h⟩ := Option.bind_eq_some_iff.1 h
      simp only [Term.eval, op_hi]
      exact div_ok hb (mul_ok hb (lo h1) (lo h2) h5) h
    · obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b, h2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨k, h3, h⟩ := Option.bind_eq_some_iff.1 h
      simp only [Bool.cond_eq_ite, ble_dec, blt_dec, Bool.and_eq_true, decide_eq_true_eq] at h
      split at h
      swap
      · cases h
      rename_i hc
      obtain ⟨c, h5, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨u, u1, u2⟩ := ad h1
      simp only [Term.eval]; rw [const_ok hb (ev h2) h3, op_shl _ _ _ hc.1 hc.2, Nat.mul_mod, ← u1, ← Nat.mul_mod]
      exact low_ok hb (mul_ok hb u2 (lit_ok hb _) h5) h
    · obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b, h2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨k, h3, h⟩ := Option.bind_eq_some_iff.1 h
      simp only [Bool.cond_eq_ite, ble_dec, blt_dec, Bool.and_eq_true, decide_eq_true_eq] at h
      split at h
      swap
      · cases h
      rename_i hc
      simp only [Term.eval]; rw [const_ok hb (ev h2) h3, op_shr _ _ _ hc.1 hc.2]
      exact div_ok hb (lo h1) h
    · rename_i w x y
      obtain ⟨b, h2, h⟩ := Option.bind_eq_some_iff.1 h
      simp only [Bool.cond_eq_ite, beq_dec, decide_eq_true_eq] at h
      split at h
      swap
      · cases h
      rename_i hc
      obtain ⟨-, g2, -⟩ := inIv_zero hb (lo h2) hc
      simp only [Term.eval, op_and]
      rw [Nat.and_mod_two_pow]
      have h3 := lo h2
      generalize y.eval ρ % 2 ^ w = Y at *
      have h4 : ∀ {a}, ivT T n cs (bitsT w x) = some a → InIv β (x.eval ρ % 2 ^ w) a := lo
      have hX : x.eval ρ % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
      generalize x.eval ρ % 2 ^ w = X at *
      have k0 : (X &&& Y) % 2 ^ w = X &&& Y := Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_left hX)
      have k1 : X &&& Y ≤ b.hi := Nat.and_le_right.trans g2
      have d2 : X &&& Y ≡ 0 [MOD Nat.gcd b.two (2 ^ w)] := by have := and_two (w := w) (two_ok hb h3 hc) (Nat.and_comm X Y); rwa [k0] at this
      split at h
      · rename_i a h1
        split at h <;> cases h
        · rename_i h0
          obtain ⟨-, f2, -⟩ := inIv_zero hb (h4 h1) h0
          have d1 : X &&& Y ≡ 0 [MOD Nat.gcd a.two (2 ^ w)] := by have := and_two (w := w) (two_ok hb (h4 h1) h0) (rfl : X &&& Y = X &&& Y); rwa [k0] at this
          refine inIv_of hb (Nat.zero_le _) (Nat.le_min.2 ⟨Nat.and_le_left.trans f2, k1⟩) ?_
          rcases max_choice (Nat.gcd a.two (2 ^ w)) (Nat.gcd b.two (2 ^ w)) with e | e
          · change _ ≡ 0 [MOD max _ _]; rw [e]; exact d1
          · change _ ≡ 0 [MOD max _ _]; rw [e]; exact d2
        · exact inIv_of hb (Nat.zero_le _) k1 d2
      · cases h; exact inIv_of hb (Nat.zero_le _) k1 d2
    · obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b, h2, h⟩ := Option.bind_eq_some_iff.1 h
      have := (orIv_ok hb (lo h1) (lo h2) h).1
      simp only [Term.eval, op_or]; rwa [← Nat.or_mod_two_pow, Nat.mod_mod] at this
    · obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b, h2, h⟩ := Option.bind_eq_some_iff.1 h
      have := (orIv_ok hb (lo h1) (lo h2) h).2
      simp only [Term.eval, op_xor]; rwa [← Nat.xor_mod_two_pow, Nat.mod_mod] at this
    · rename_i w x y
      obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b, h2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨c, h5, rfl⟩ := Option.map_eq_some_iff.1 h
      have g1 := lo h1
      have g2 := lo h2
      have h6 := h5
      unfold Iv.join at h6
      simp only [Term.eval, op_min]
      have g : InIv β (min (x.eval ρ % 2 ^ w) (y.eval ρ % 2 ^ w)) c := by
        rcases min_choice (x.eval ρ % 2 ^ w) (y.eval ρ % 2 ^ w) with e | e <;> rw [e]
        · exact join_left g1 h5
        · exact join_right g2 h5
      by_cases h0 : c.b = 0
      · have e1 : a.b = 0 ∧ b.b = 0 := by
          simp only [Bool.cond_eq_ite, beq_dec, decide_eq_true_eq] at h6
          split at h6
          · rename_i hq; cases h6; exact ⟨h0, hq ▸ h0⟩
          · cases h6
        obtain ⟨f1, f2, -⟩ := inIv_zero hb g1 e1.1
        obtain ⟨f3, f4, -⟩ := inIv_zero hb g2 e1.2
        exact meet_ok hb g (Nat.zero_le _) (Nat.le_min.2 ⟨(min_le_left ..).trans f2, (min_le_right ..).trans f4⟩)
      · unfold Iv.meet
        rw [beq_dec, decide_eq_false h0]; exact g
    · rename_i w x y
      obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b, h2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨c, h5, rfl⟩ := Option.map_eq_some_iff.1 h
      have g1 := lo h1
      have g2 := lo h2
      have h6 := h5
      unfold Iv.join at h6
      simp only [Term.eval, op_max]
      have g : InIv β (max (x.eval ρ % 2 ^ w) (y.eval ρ % 2 ^ w)) c := by
        rcases max_choice (x.eval ρ % 2 ^ w) (y.eval ρ % 2 ^ w) with e | e <;> rw [e]
        · exact join_left g1 h5
        · exact join_right g2 h5
      by_cases h0 : c.b = 0
      · have e1 : a.b = 0 ∧ b.b = 0 := by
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
      obtain ⟨p, h5, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨l, h6, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨u, u1, u2⟩ := ad h3
      simp only [Term.eval, op_mad]
      rw [Nat.add_mod, ← u1, Nat.mul_mod, ← Nat.add_mod]
      exact low_ok hb (add_ok hb (mul_ok hb (lo h1) (lo h2) h5) u2 h6) h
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

end Lachesis.MegaMoeEightGpus
