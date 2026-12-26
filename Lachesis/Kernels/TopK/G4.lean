import Kernels.TopK.G3
import Kernels.TopK.H6

/-! # The probe's numbers, as the text computes them -/

namespace Lachesis.TopK
open Front Lachesis.Float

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

/-- The exact key as the text computes it. -/
theorem kx_ek {x : Nat} (hx : x < 65536) : kx (x * 65536) = ek x := by
  unfold kx
  rw [a_gts, a_sel_ind, toInt_eq (show 4286578688 < 2 ^ 32 by decide), toInt_eq (show x * 65536 < 2 ^ 32 by omega), a_or]
  have ho : x * 65536 ||| 2147483648 = if x < 32768 then x * 65536 + 2 ^ 31 else x * 65536 := by
    split
    · rw [Nat.or_comm, show 2147483648 = 1 * 2 ^ 31 from rfl, or_add (by omega)]; omega
    · refine Nat.eq_of_testBit_eq fun i => ?_
      rw [Nat.testBit_or, show 2147483648 = 2 ^ 31 from rfl, Nat.testBit_two_pow]
      by_cases e : 31 = i
      · subst e; rw [Nat.testBit_eq_decide_div_mod_eq, show x * 65536 / 2 ^ 31 % 2 = 1 by omega]; rfl
      · rw [decide_eq_false e, Bool.or_false]
  rw [ho, show AluOp.apply (.not 32) [x * 65536] = 2 ^ 32 - 1 - x * 65536 % 2 ^ 32 from rfl]
  unfold ek
  split_ifs <;> omega
theorem sh_ek {u : Nat} : kx (AluOp.apply (.shl 32) [u, 16]) = ek (u % 65536) := by
  rw [← kx_ek (Nat.mod_lt _ (by decide)), a_shl, show Nat.min (16 % 2 ^ 32) 32 = 16 from rfl]; congr 1; omega
theorem hi_eq {u : Nat} : AluOp.apply (.and 32) [u, 4294901760] = u / 65536 % 65536 * 65536 := by
  rw [a_and, show 4294901760 = (2 ^ 16 - 1) * 2 ^ 16 from rfl, and_high]; omega
theorem hi_ek {u : Nat} : kx (AluOp.apply (.and 32) [u, 4294901760]) = ek (u / 65536 % 65536) := by
  rw [← kx_ek (Nat.mod_lt _ (by decide)), hi_eq]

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

theorem scB_val {x y : Nat} (hx : x < 65536) (hy : cvS.gives [x * 65536] y = true) : scB y = sbn x := by
  obtain ⟨l, t⟩ := fixed_half hx
  unfold scB sbn bnr
  rw [cv1_fixed hy, ← t]
  generalize fixed (half (x * 65536)) = y at *
  have e1 : (AluOp.setp Cmp.lt 16 true).apply [y, 0] = ind (32768 ≤ y) := by
    have : (AluOp.setp Cmp.lt 16 true).apply [y, 0] = ind (toInt 16 y < toInt 16 0) := by simp [AluOp.apply, Cmp.on, Cmp.test, ind]
    rw [this, show toInt 16 0 = 0 from rfl]; refine ind_iff ?_; unfold toInt; split <;> omega
  rw [e1, a_sel_ind, show ∀ z, (AluOp.cvt 32 16 false).apply [z] = z % 2 ^ 16 % 2 ^ 32 from fun _ => rfl, show ∀ z, (AluOp.shr 16 false).apply [z, 6] = (z % 2 ^ 16) >>> 6 from fun _ => rfl,
    show (AluOp.not 16).apply [y] = 2 ^ 16 - 1 - y % 2 ^ 16 from rfl, show (AluOp.or 16).apply [y, 32768] = (y ||| 32768) % 2 ^ 16 from rfl, Nat.shiftRight_eq_div_pow]
  unfold tn
  split
  · omega
  · rw [Nat.or_comm, show 32768 = 1 * 2 ^ 15 from rfl, or_add (by omega)]; omega

/-- The bin of the lower score of a word (or of a halfword). -/
theorem scB_lo {u y : Nat} (hy : cvS.gives [AluOp.apply (.shl 32) [u, 16]] y = true) : scB y = sbn (u % 65536) := by
  rw [show AluOp.apply (.shl 32) [u, 16] = u % 65536 * 65536 by rw [a_shl, show Nat.min (16 % 2 ^ 32) 32 = 16 from rfl]; omega] at hy
  exact scB_val (Nat.mod_lt _ (by decide)) hy
/-- The bin of the higher. -/
theorem scB_hi {u y : Nat} (hy : cvS.gives [AluOp.apply (.and 32) [u, 4294901760]] y = true) : scB y = sbn (u / 65536 % 65536) := by
  rw [hi_eq] at hy; exact scB_val (Nat.mod_lt _ (by decide)) hy

/-- A key turned back into a number of 32 bits, as the text does it. -/
def unk (s : Nat) : Nat := AluOp.selp.apply [AluOp.apply (.and 32) [s, 2147483647], AluOp.apply (.not 32) [s], AluOp.apply (.setp .lt 32 true) [s, 0]]
/-- Turned back from a score's key, it has the score's bin. -/
theorem scB_key {x y : Nat} (hx : x < 65536) (hy : cvS.gives [unk (ek x)] y = true) : scB y = sbn x := by
  have hl := ek_lt hx
  have he : unk (ek x) = (if 65408 < x then x - 32768 else x) * 65536 := by
    unfold unk
    rw [a_lts, a_sel_ind, toInt_eq hl, show toInt 32 0 = 0 from rfl, a_and, show ek x &&& 2147483647 = ek x % 2 ^ 31 from Nat.and_two_pow_sub_one_eq_mod _ 31, show AluOp.apply (.not 32) [ek x] = 2 ^ 32 - 1 - ek x % 2 ^ 32 from rfl]
    unfold ek; split_ifs <;> omega
  have hs : sbn x = sbn (if 65408 < x then x - 32768 else x) := by
    split
    · rw [sbn_tn hx, sbn_tn (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    · rfl
  have hx' : (if 65408 < x then x - 32768 else x) < 65536 := by split <;> omega
  rw [he] at hy
  rw [hs]; exact scB_val hx' hy

/-- Turned back from any number, the bin is one, whatever the conversion gives. -/
theorem scB_det {s y y' : Nat} (hy : cvS.gives [unk s] y = true) (hy' : cvS.gives [unk s] y' = true) : scB y = scB y' := by
  unfold scB; rw [cv1_fixed hy, cv1_fixed hy']

/-- **(i)** The bin of a loaded score. -/
theorem scB_16 {u y : Nat} (hu : u < 65536) (hy : cvS.gives [(AluOp.shl 32).apply [u, 16]] y = true) : scB y = sbn u := by
  have := scB_lo hy; rwa [Nat.mod_eq_of_lt hu] at this
/-- **(ii)** Its exact key. -/
theorem k16_eq {u : Nat} (hu : u < 65536) : k16 u = ek u := by
  have := sh_ek (u := u); rwa [Nat.mod_eq_of_lt hu] at this

/-! ## The bins that are prN -/

/-- The exponent of a bin's halves. -/
def be (b : Nat) : Nat := if b < 512 then 31 - b / 16 else (b - 512) / 16
/-- The bin's halves are normal numbers. -/
def prN (b : Nat) : Prop := 0 < be b ∧ be b < 31
instance (b) : Decidable (prN b) := by unfold prN; infer_instance
/-- The half that begins a bin. -/
def bhN (b : Nat) : Nat := if b < 512 then 65535 - 64 * b else 64 * (b - 512)
/-- The same as a number of 32 bits, where it is normal. -/
def bw (b : Nat) : Nat := bhN b / 32768 * 2 ^ 31 + (bhN b % 32768 + 114688) * 8192
/-- **The base that the probe takes of a bin.** -/
def bs (b : Nat) : Nat := (if b < 512 then 2 ^ 32 - 1 - bw b else bw b + 2 ^ 31) - 8192

theorem bs_all : allB (fun x => decide (prN (sbn x) → bs (sbn x) ≤ ek x ∧ ek x - bs (sbn x) < 257 * 2048)) 16 0 = true := by decide +kernel
/-- **A prN bin's scores lie in the probe's 2,048 sub-bins.** -/
theorem bs_le {x : Nat} (hx : x < 65536) (hp : prN (sbn x)) : bs (sbn x) ≤ ek x ∧ ek x - bs (sbn x) < 257 * 2048 := of_decide_eq_true (allB_all bs_all x (Nat.zero_le _) (by omega)) hp

set_option maxRecDepth 100000 in
theorem probe_all : allB (fun b => decide ((c1 b = 0 ∧ c2 b = 0 ↔ prN b) ∧ (prN b → bh b = bhN b ∧ bs' (bw b) = bs b)) && (!decide (prN b) || match f32.round .rn false false (f16.ex false (bhN b)) with | some y => y == bw b | none => false)) 10 0 = true := by decide +kernel
/-- **(iii)** The two tests pass just where the bin's halves are normal. -/
theorem probed_iff {b : Nat} (hb : b < 1024) : probed b ↔ prN b :=
  (of_decide_eq_true (Bool.and_eq_true_iff.1 (allB_all probe_all b (Nat.zero_le _) (by omega))).1).1
/-- **The base is one number**, whatever the conversion may give. -/
theorem bs_eq {b y : Nat} (hb : b < 1024) (hp : probed b) (hy : cvB.gives [bh b] y = true) : bs' y = bs b := by
  have hp := (probed_iff hb).1 hp
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 (allB_all probe_all b (Nat.zero_le _) (by omega))
  obtain ⟨e1, e2⟩ := (of_decide_eq_true h1).2 hp
  rw [decide_eq_true hp, Bool.not_true, Bool.false_or] at h2
  have hl : cvB.lanes [bh b] = some (f32, [f32.round .rn false false (f16.ex false (bhN b))]) := by
    rw [e1]
    simp only [AluOp.lanes, List.reverse_cons, List.reverse_nil, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, Nat.zero_mul, Nat.pow_zero, Nat.div_one]
    rfl
  split at h2
  · rename_i z e
    rw [e] at hl
    rw [one_gives hl hy, beq_iff_eq.1 h2, e2]
  · cases h2
/-- A score of a probed bin lies in the first 257 of its 2,048 sub-bins. -/
theorem bs_in {b x : Nat} (hx : x < 65536) (hb : sbn x = b) (hp : probed b) : bs b ≤ ek x ∧ ek x - bs b < 257 * 2048 := by
  subst hb; exact bs_le hx ((probed_iff (sbn_lt hx)).1 hp)

/-! ## SINGLE1's least and greatest key of the bin's scores -/

def mnS (b lo x : Nat) : Nat := if sbn x = b then min lo (ek x) else lo
def mxS (b hi x : Nat) : Nat := if sbn x = b then max hi (ek x) else hi
/-- A visit, as the text has it: `K` and `B` are the score's key and bin (`sh_ek`, `hi_ek`, `scB_lo`, `scB_hi`). -/
theorem mnS_eq {b lo x : Nat} (hx : x < 65536) (hb : b < 2 ^ 32) (hlo : lo < 2 ^ 32) : AluOp.selp.apply [AluOp.apply (.min 32 false) [lo, ek x], lo, AluOp.apply (.setp .eq 32 false) [b, sbn x]] = mnS b lo x ∧ mnS b lo x < 2 ^ 32 := by
  have h1 := sbn_lt hx; have h2 := ek_lt hx
  rw [a_eq, a_sel_ind, minU hlo h2, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (show sbn x < 2 ^ 32 by omega)]
  simp only [eq_comm (a := b)]
  exact ⟨rfl, by unfold mnS; split <;> omega⟩
theorem mxS_eq {b hi x : Nat} (hx : x < 65536) (hb : b < 2 ^ 32) (hhi : hi < 2 ^ 32) : AluOp.selp.apply [AluOp.apply (.max 32 false) [hi, ek x], hi, AluOp.apply (.setp .eq 32 false) [b, sbn x]] = mxS b hi x ∧ mxS b hi x < 2 ^ 32 := by
  have h1 := sbn_lt hx; have h2 := ek_lt hx
  have hm : AluOp.apply (.max 32 false) [hi, ek x] = max hi (ek x) := by
    simp only [AluOp.apply, Cmp.on, Cmp.test, Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hhi, Nat.mod_eq_of_lt h2, decide_eq_true_eq]
    split <;> omega
  rw [a_eq, a_sel_ind, hm, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (show sbn x < 2 ^ 32 by omega)]
  simp only [eq_comm (a := b)]
  exact ⟨rfl, by unfold mxS; split <;> omega⟩

/-- The least and the greatest key of the bin's scores in `l`, from `lo` and `hi`. -/
def leastK (b lo : Nat) (l : List Nat) : Nat := l.foldl (mnS b) lo
def mostK (b hi : Nat) (l : List Nat) : Nat := l.foldl (mxS b) hi
theorem leastK_le {b : Nat} : ∀ {l : List Nat} {lo : Nat}, leastK b lo l ≤ lo ∧ ∀ x ∈ l, sbn x = b → leastK b lo l ≤ ek x
  | [], _ => ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | a :: l, lo => by
    obtain ⟨h1, h2⟩ := leastK_le (b := b) (l := l) (lo := mnS b lo a)
    have e : leastK b lo (a :: l) = leastK b (mnS b lo a) l := rfl
    rw [e]
    have h3 : mnS b lo a ≤ lo := by unfold mnS; split <;> omega
    refine ⟨h1.trans h3, fun x hx hb => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · refine h1.trans ?_; unfold mnS; rw [ite_eq_left hb]; exact Nat.min_le_right _ _
    · exact h2 x hx hb
theorem le_mostK {b : Nat} : ∀ {l : List Nat} {hi : Nat}, hi ≤ mostK b hi l ∧ ∀ x ∈ l, sbn x = b → ek x ≤ mostK b hi l
  | [], _ => ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | a :: l, hi => by
    obtain ⟨h1, h2⟩ := le_mostK (b := b) (l := l) (hi := mxS b hi a)
    have e : mostK b hi (a :: l) = mostK b (mxS b hi a) l := rfl
    rw [e]
    have h3 : hi ≤ mxS b hi a := by unfold mxS; split <;> omega
    refine ⟨h3.trans h1, fun x hx hb => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · refine Nat.le_trans ?_ h1; unfold mxS; rw [ite_eq_left hb]; exact Nat.le_max_right _ _
    · exact h2 x hx hb
/-- Then the scores of a greater key are those of a greater bin. -/
theorem above_one {b x y : Nat} (hx : x < 65536) (hy : y < 65536) (hb : sbn y = b) (h : sbn x = b → ek x = ek y) : ek y < ek x ↔ b < sbn x := by
  constructor
  · intro h1
    have := sbn_mono hy hx (Nat.le_of_lt h1)
    by_contra hn; have := h (by omega); omega
  · intro h1; exact ek_lt_of_sbn hy hx (by omega)
end Lachesis.TopK
#print axioms Lachesis.TopK.bs_in
