import Kernels.FA4Backward.Main.Interval
import Kernels.FA4Backward.Text
import Kernels.FA4Causal.Num

/-! # The packed causal mask

Each compute thread owns a key and two groups of 32 columns, separated
by 32 other columns. Each group contains four heads for each of eight
tokens. The mask compares token numbers, with a bottom-right diagonal
when the query and key lengths differ. PC numbers refer to the decoded
main text. For the bit tests and selects we reuse the identical
expressions of FA4Causal.Num, including the special cases at 0 and 31.
-/

namespace Lachesis.Backward.Main.Mask
open Lachesis.Flow
open FA4Causal (wd Fits32 wd_nat wd_lt32 toInt_wd wd_add wd_sub wd_shl wd_sar
  wd_max wd_min wd_lt wd_ne)

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {c : Call} {m p j w g b : Nat}

def token (m w g b : Nat) := 32*m + (32*w+64*g+b)/4

theorem row (hm : m < c.tiles) (hw : w < 2) (hg : g < 2) (hb : b < 32) :
    token m w g b < c.queries ∧ token m w g b / 32 = m := by
  unfold token
  unfold Call.tiles at hm
  omega

/-- Every kept term belongs to a visited tile. The converse need not
hold when only a part of this tile is visible. -/
theorem visited {i : Nat} (hi : i < c.queries) (full : 32 ∣ c.queries)
    (yes : keep c i j = true) :
    j/256 < c.pairs ∧ firstQuery c (256*(j/256))/32 ≤ i/32 ∧ i/32 < c.tiles := by
  simp only [keep,decide_eq_true_eq] at yes
  unfold Call.pairs firstQuery Call.tiles
  omega

/-- Inverse coordinates for the `Pair` quantified in `Statistics`,
including padded keys. The compute warps occupy threads 128 through
383, hence the earlier warpgroup has the odd displacement. -/
theorem cover (hc : c.Sizes) {i h : Nat} (hi : i < c.queries)
    (hh : h < c.channels .q) (hj : j < c.padded .k) (lo : firstQuery c j ≤ i) :
    let p := j/256
    let r := j/128%2
    let t := h/4
    let m := i/32
    let w := i/8%2
    let tid := 128*(2-w)+j%128
    let g := i/16%2
    let b := 4*(i%8)+h%4
    p < c.pairs ∧ r < 2 ∧ t < c.packs ∧ firstQuery c (256*p)/32 ≤ m ∧ m < c.tiles ∧
    128 ≤ tid ∧ tid < 384 ∧ tid/128%2 = w ∧ 256*p+128*r+tid%128 = j ∧
    w < 2 ∧ g < 2 ∧ b < 32 ∧ token m w g b = i ∧ 4*t+b%4 = h := by
  have full := hc.full
  change h < 8*c.heads at hh
  change j < 256*c.pairs at hj
  dsimp only [Call.tiles,Call.packs,firstQuery,token] at lo ⊢
  omega

/-- PC 1761–1772. The bypass tests the last key of the whole pair,
including both ranks. -/
theorem bypass (hc : c.Sizes) (hp : p < c.pairs) (hm : m < c.tiles)
    {allKeys next first gap endAt last allPast both extent fullTile take : Nat}
    (e1781 : allKeys = AluOp.apply (.setp .ge 32 true) [c.keys,256*p+256])
    (e1782 : next = AluOp.apply (.add 32) [128*m,128])
    (e1783 : first = AluOp.apply (.shr 32 true) [128*m,2])
    (e1784 : gap = AluOp.apply (.sub 32) [c.keys,c.queries])
    (e1785 : endAt = AluOp.apply (.add 32) [gap,first])
    (e1786 : last = AluOp.apply (.add 32) [256*p+256,4294967295])
    (e1787 : allPast = AluOp.apply (.setp .ge 32 true) [endAt,last])
    (e1788 : both = AluOp.apply (.and 1) [allPast,allKeys])
    (e1789 : extent = AluOp.apply (.shl 32) [c.queries,2])
    (e1790 : fullTile = AluOp.apply (.setp .ge 32 true) [extent,next])
    (e1791 : take = AluOp.apply (.and 1) [both,fullTile]) :
    next = 128*(m+1) ∧ (take ≠ 0 ↔
      256*p+256 ≤ c.keys ∧ 256*p+255+c.queries ≤ 32*m+c.keys) := by
  have widths := Layout.widths hc
  have base := (Layout.schedule hc hp).1
  have nxt : next = 128*(m+1) := by rw [e1782,a_add]; omega
  have tok : first = 32*m := by
    have fit : Fits32 ((128*m : Nat) : ℤ) := by unfold Fits32; omega
    rw [e1783,← wd_nat (n:=128*m) (by omega),wd_sar fit (by decide)]
    unfold wd ofInt
    omega
  have last' : last = 256*p+255 := by rw [e1786,a_add]; omega
  have len : extent = 4*c.queries := by rw [e1789,a_shl (P:=4) (by decide)]; omega
  have endpoint : endAt = wd ((c.keys : ℤ)-c.queries+32*m) := by
    have gap' : gap = wd ((c.keys : ℤ)-c.queries) := e1784
    rw [e1785,gap',tok,← wd_nat (n:=32*m) (by omega),wd_add]
    congr 1
  have fits : Fits32 ((c.keys : ℤ)-c.queries+32*m) := by unfold Fits32; omega
  rw [a_ges,signed_nat (by omega),signed_nat (by omega)] at e1781
  rw [a_ges,signed_nat (by omega),signed_nat (by omega)] at e1790
  rw [a_ges,signed_nat (by omega),endpoint,toInt_wd fits] at e1787
  refine ⟨nxt,?_⟩
  rw [e1791,e1788,e1787,e1781,ind_and,e1790,ind_and,ind_ne]
  unfold Call.tiles at hm
  omega

theorem bypass_keep (valid : 256*p+256 ≤ c.keys ∧ 256*p+255+c.queries ≤ 32*m+c.keys)
    (pair : j/256 = p) (w g b : Nat) : keep c (token m w g b) j = true := by
  unfold keep
  apply decide_eq_true
  unfold token
  omega

/-- PC 1773–1774. A nonpositive signed remainder means the key was
loaded from padding. Substitution of 128 excludes both 32-bit words. -/
theorem select (hc : c.Sizes) (hj : j < c.padded .k) (m w : Nat) {bad d : Nat}
    (e1793 : bad = AluOp.apply (.setp .lt 32 true) [wd ((c.keys : ℤ)-j),1])
    (e1794 : d = AluOp.apply .selp [128,wd (distance c m j w),bad]) :
    d = wd (if j < c.keys then distance c m j w else 128) := by
  have widths := Layout.widths hc
  have fit : Fits32 ((c.keys : ℤ)-j) := by unfold Fits32; omega
  rw [e1794,e1793,a_lts,toInt_wd fit,signed_nat (by decide),a_sel_ind]
  by_cases h : j < c.keys
  · rw [ite_eq_right (by omega),ite_eq_left h]
  rw [ite_eq_left (by omega),ite_eq_right h]
  rfl

/-! ## From a signed column displacement to two shift counts -/

/-- FA4Causal.Tile.ceil128 clears seven low bits. Here PC 1778
clears six. Negative inputs are rounded down. -/
private theorem clear_six (d : ℤ) :
    AluOp.apply (.and 32) [wd d,4294967232] = wd (d/64*64) := by
  have low : ∀ x < 2^32, x &&& 4294967232 = x/64*64 := by
    intro x hx
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_and,show 4294967232 = (2^26-1)*2^6 from rfl,
      show x/64*64 = x/2^6*2^6 from rfl,Nat.testBit_mul_two_pow,Nat.testBit_mul_two_pow,
      Nat.testBit_two_pow_sub_one,Nat.testBit_div_two_pow]
    by_cases h6 : 6 ≤ i
    · by_cases h32 : i < 32
      · simp [h6,show i-6 < 26 by omega,show i-6+6 = i by omega]
      · simp [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx
          (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h32))),h6,show i-6+6 = i by omega]
    simp [h6]
  change (wd d &&& 4294967232) % 2^32 = _
  rw [low _ (wd_lt32 _)]
  unfold wd ofInt
  omega

/-- PC 1775–1784. Arithmetic right shift of the biased value divides
towards zero. The extra minus one at PC 1782 restores floor division
for precisely the negative nonmultiples of 64. Register 1413 still
holds the truncated multiple, used in the subtraction at PC 1786. -/
theorem quotient {d : ℤ} (hd : Fits32 d)
    {sign bias sum rounded ne neg minus adj div whole : Nat}
    (e1795 : sign = AluOp.apply (.shr 32 true) [wd d,31])
    (e1796 : bias = AluOp.apply (.shr 32 false) [sign,26])
    (e1797 : sum = AluOp.apply (.add 32) [wd d,bias])
    (e1798 : rounded = AluOp.apply (.and 32) [sum,4294967232])
    (e1799 : ne = AluOp.apply (.setp .ne 32 false) [wd d,rounded])
    (e1800 : neg = AluOp.apply (.setp .lt 32 true) [wd d,0])
    (e1801 : minus = AluOp.apply (.and 1) [neg,ne])
    (e1802 : adj = AluOp.apply .selp [4294967295,0,minus])
    (e1803 : div = AluOp.apply (.shr 32 true) [sum,6])
    (e1804 : whole = AluOp.apply (.add 32) [div,adj]) :
    whole = wd (d/64) ∧ rounded = wd ((d + if d < 0 then 63 else 0)/64*64) := by
  let z := d + if d < 0 then 63 else 0
  have hz : Fits32 z := by unfold Fits32 z; split <;> omega
  have hs : Fits32 (z/64*64) := by unfold Fits32; omega
  have plus : bias = wd (if d < 0 then 63 else 0) := by
    rw [e1796,e1795,wd_sar hd (by decide)]
    by_cases h : d < 0
    · rw [show d / 2^31 = -1 by omega,ite_eq_left h]; rfl
    rw [show d / 2^31 = 0 by omega,ite_eq_right h]; rfl
  have s : sum = wd z := by rw [e1797,plus,wd_add]
  have r : rounded = wd (z/64*64) := by rw [e1798,s,clear_six]
  have q : div = wd (z/64) := by rw [e1803,s]; exact wd_sar hz (by decide)
  have dec : adj = wd (if d < 0 ∧ d ≠ z/64*64 then -1 else 0) := by
    rw [show (0 : Nat) = wd 0 from rfl,wd_lt hd (by decide)] at e1800
    rw [e1802,e1801,e1800,e1799,r,wd_ne hd hs,ind_and,a_sel_ind]
    split <;> rfl
  refine ⟨?_,r⟩
  rw [e1804,q,dec,wd_add]
  congr 1
  by_cases lt : d < 0
  · simp only [z,lt,↓reduceIte,true_and]
    split <;> omega
  simp [z,lt]

/-- PC 1785–1789 and 1903–1904. The two groups of 32 columns are
spaced 64 apart. Count only columns this thread actually holds. -/
theorem counts {d : ℤ} (hd : Fits32 d)
    {whole rounded blocks rem part raw first high second : Nat}
    (hq : whole = wd (d/64)) (hr : rounded = wd ((d + if d < 0 then 63 else 0)/64*64))
    (e1805 : blocks = AluOp.apply (.shl 32) [whole,5])
    (e1806 : rem = AluOp.apply (.sub 32) [wd d,rounded])
    (e1807 : part = AluOp.apply (.min 32 true) [rem,32])
    (e1808 : raw = AluOp.apply (.add 32) [blocks,part])
    (e1809 : first = AluOp.apply (.max 32 true) [raw,0])
    (e1923 : high = AluOp.apply (.max 32 true) [raw,32])
    (e1924 : second = AluOp.apply (.add 32) [high,4294967264]) :
    first = d.toNat/64*32 + min (d.toNat%64) 32 ∧ second = first-32 ∧ first < 2^32 := by
  let r := d - (d + if d < 0 then 63 else 0)/64*64
  let t := d/64*32 + min r 32
  let n := d.toNat/64*32 + min (d.toNat%64) 32
  have small : -63 ≤ r ∧ r ≤ 63 := by unfold r; split <;> omega
  have fr : Fits32 r := by unfold Fits32; omega
  have ft : Fits32 t := by unfold Fits32 t; omega
  have bound : n < 2^32 := by unfold n; omega
  have value : max t 0 = (n : ℤ) := by
    unfold t r n
    split <;> omega
  have b : blocks = wd (d/64*32) := by rw [e1805,hq]; exact wd_shl _ (by decide)
  have rest : rem = wd r := by rw [e1806,hr,wd_sub]
  have total : raw = wd t := by
    have eq : part = wd (min r 32) := by
      change part = AluOp.apply (.min 32 true) [rem,wd 32] at e1807
      rw [e1807,rest,wd_min fr (by decide)]
    rw [e1808,b,eq,wd_add]
  have lo : first = n := by
    rw [e1809,total,show (0 : Nat) = wd 0 from rfl,wd_max ft (by decide),value,wd_nat bound]
  have hi : high = wd (max t 32) := by
    change high = AluOp.apply (.max 32 true) [raw,wd 32] at e1923
    rw [e1923,total,wd_max ft (by decide)]
  refine ⟨lo,?_,by rw [lo]; exact bound⟩
  rw [e1924,hi,show (4294967264 : Nat) = wd (-32) from rfl,wd_add,lo,
    show max t 32 + (-32) = ((n-32 : Nat) : ℤ) by omega,wd_nat (by omega)]

/-- PTX left shift saturates its count at 32, including a shift of
exactly 32. -/
private theorem shifted {ones n out : Nat} (hn : n < 2^32)
    (mov : ones = AluOp.apply .mov [4294967295])
    (sh : out = AluOp.apply (.shl 32) [ones,n]) :
    out < 2^32 ∧ ∀ b < 32, out.testBit b = decide (n ≤ b) := by
  have eq : out = (4294967295 <<< Nat.min n 32) % 2^32 := by
    rw [sh,mov,a_mov]
    change (4294967295 <<< Nat.min (n % 2^32) 32) % 2^32 = _
    rw [Nat.mod_eq_of_lt hn]
  rw [eq]
  refine ⟨Nat.mod_lt _ (by decide),?_⟩
  intro b hb
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,
    show (4294967295 : Nat) = 2^32-1 from rfl,Nat.testBit_two_pow_sub_one]
  have hb' : b - Nat.min n 32 < 32 := by omega
  have le : Nat.min n 32 ≤ b ↔ n ≤ b := by
    change min n 32 ≤ b ↔ n ≤ b
    by_cases hl : n ≤ 32
    · rw [Nat.min_eq_left hl]
    rw [Nat.min_eq_right (by omega)]
    omega
  simp [hb,hb',le]

/-- The same diagonal in packed and token coordinates. A padded key
is excluded even if the displacement before substitution was small. -/
theorem packed (hg : g < 2) (hb : b < 32) :
    decide ((if j < c.keys then distance c m j w else 128) ≤ (64*g+b : Nat)) =
      keep c (token m w g b) j := by
  unfold keep token distance
  apply decide_eq_decide.mpr
  split <;> omega

/-- Registers 1426 and 1556 at the two sets of bit tests. This
statement is valid on every tile, regardless of the bypass bit. -/
theorem words (hc : c.Sizes) (hm : m < c.tiles) (hj : j < c.padded .k) (hw : w < 2)
    {bad d sign bias sum rounded ne neg minus adj div whole blocks rem part raw
      first ones lo high second hi : Nat}
    (e1793 : bad = AluOp.apply (.setp .lt 32 true) [wd ((c.keys : ℤ)-j),1])
    (e1794 : d = AluOp.apply .selp [128,wd (distance c m j w),bad])
    (e1795 : sign = AluOp.apply (.shr 32 true) [d,31])
    (e1796 : bias = AluOp.apply (.shr 32 false) [sign,26])
    (e1797 : sum = AluOp.apply (.add 32) [d,bias])
    (e1798 : rounded = AluOp.apply (.and 32) [sum,4294967232])
    (e1799 : ne = AluOp.apply (.setp .ne 32 false) [d,rounded])
    (e1800 : neg = AluOp.apply (.setp .lt 32 true) [d,0])
    (e1801 : minus = AluOp.apply (.and 1) [neg,ne])
    (e1802 : adj = AluOp.apply .selp [4294967295,0,minus])
    (e1803 : div = AluOp.apply (.shr 32 true) [sum,6])
    (e1804 : whole = AluOp.apply (.add 32) [div,adj])
    (e1805 : blocks = AluOp.apply (.shl 32) [whole,5])
    (e1806 : rem = AluOp.apply (.sub 32) [d,rounded])
    (e1807 : part = AluOp.apply (.min 32 true) [rem,32])
    (e1808 : raw = AluOp.apply (.add 32) [blocks,part])
    (e1809 : first = AluOp.apply (.max 32 true) [raw,0])
    (e1810 : ones = AluOp.apply .mov [4294967295])
    (e1811 : lo = AluOp.apply (.shl 32) [ones,first])
    (e1923 : high = AluOp.apply (.max 32 true) [raw,32])
    (e1924 : second = AluOp.apply (.add 32) [high,4294967264])
    (e1925 : hi = AluOp.apply (.shl 32) [ones,second]) :
    ∀ g < 2,
      let mask := if g = 0 then lo else hi
      mask < 2^32 ∧ ∀ b < 32, mask.testBit b = keep c (token m w g b) j := by
  let delta := if j < c.keys then distance c m j w else 128
  have fit : Fits32 delta := by
    unfold delta
    split
    · exact distance_fits hc hm.le hj hw
    decide
  have sub : d = wd delta := select hc hj m w e1793 e1794
  rw [sub] at e1795 e1797 e1799 e1800 e1806
  obtain ⟨q,r⟩ := quotient fit e1795 e1796 e1797 e1798 e1799 e1800 e1801 e1802 e1803 e1804
  obtain ⟨n,s,bound⟩ := counts fit q r e1805 e1806 e1807 e1808 e1809 e1923 e1924
  obtain ⟨low,l⟩ := shifted bound e1810 e1811
  obtain ⟨high',u⟩ := shifted (by omega : second < 2^32) e1810 e1925
  intro g hg
  have key (b : Nat) (hb : b < 32) :
      keep c (token m w g b) j = decide (delta ≤ (64*g+b : Nat)) := (packed hg hb).symm
  dsimp only
  by_cases z : g = 0
  · rw [ite_eq_left z]
    refine ⟨low,fun b hb => ?_⟩
    rw [l b hb,key b hb]
    apply decide_eq_decide.mpr
    omega
  rw [ite_eq_right z]
  refine ⟨high',fun b hb => ?_⟩
  rw [u b hb,key b hb]
  apply decide_eq_decide.mpr
  omega

/-- The mask expressions at PCs 1792–1902 and 1906–2016 use `ne` on
bit 0, a signed `gt -1` on bit 31, and `eq` elsewhere. `Has` uses
`AluOp.gives` for each and for the final select. -/
theorem score {f : Nat → Nat} {src mask out : Nat} (hb : b < 32)
    (width : f mask < 2^32)
    (bit : (f mask).testBit b = keep c (token m w g b) j)
    (ops : FA4Causal.V.Has f (FA4Causal.V.maskE src mask b) out) :
    out = if keep c (token m w g b) j then f src else 0xff800000 := by
  rw [FA4Causal.V.mask_ hb width ops,bit]
  rfl

/-! ## Reading the decoded text

Between 1773 and 2016 all ALU destinations and both destinations of
each unpack are fresh. The next 32 lines overwrite the input registers
in reverse order, each from two of the fresh destinations. Hence we use
two valuations, `f` before the repacks and `u` afterwards. -/

open FA4Causal (look sure sure_none)
open FA4Causal.V (gives_eq maskE Has)

set_option maxHeartbeats 3200000 in
private theorem pair_lines {i : Nat} (hg : g < 2) (hi : i < 16) :
    let pc := 1792 + 114*g + 7*i
    let mask := 1426 + 130*g
    let d := 1427 + 130*g + 8*i
    let pair := 1341 + 48*g - i
    backward.line pc = (none,.alu (.and 32) d [.reg mask,.imm (2^(2*i))]) ∧
    backward.line (pc+1) = (none,.alu (.setp (if i = 0 then .ne else .eq) 32 false)
      (d+1) [.reg d,.imm 0]) ∧
    backward.line (pc+2) = (none,.unpack 32 [d+2,d+3] (.reg pair)) ∧
    backward.line (pc+3) = (none,.alu .selp (d+4)
      (if i = 0 then [.reg (d+2),.imm 0xff800000,.reg (d+1)]
       else [.imm 0xff800000,.reg (d+2),.reg (d+1)])) ∧
    backward.line (2048-16*g-i) = (none,.alu (.pack 32) pair
      [.reg (d+4),.reg (if i = 15 then d+6 else d+7)]) ∧
    (if i = 15 then
      backward.line (pc+4) = (none,.alu (.setp .gt 32 true) (d+5) [.reg mask,.imm 4294967295]) ∧
      backward.line (pc+5) = (none,.alu .selp (d+6) [.imm 0xff800000,.reg (d+3),.reg (d+5)])
    else
      backward.line (pc+4) = (none,.alu (.and 32) (d+5) [.reg mask,.imm (2^(2*i+1))]) ∧
      backward.line (pc+5) = (none,.alu (.setp .eq 32 false) (d+6) [.reg (d+5),.imm 0]) ∧
      backward.line (pc+6) = (none,.alu .selp (d+7) [.imm 0xff800000,.reg (d+3),.reg (d+6)])) := by
  interval_cases g <;> interval_cases i <;>
    refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩ <;>
    first | exact ⟨rfl,rfl,rfl⟩ | exact ⟨rfl,rfl⟩

set_option maxHeartbeats 3200000 in
/-- The complete mask path from the decoded ALU results and unpack
results. `look [] f` is just register lookup and literal evaluation on
these lines. The two input words for each pack are read from `f`, the
destination from `u`. -/
theorem decoded (hc : c.Sizes) (hm : m < c.tiles) (hj : j < c.padded .k) (hw : w < 2)
    {f u : Nat → Nat} (left : f 1264 = wd ((c.keys : ℤ)-j))
    (dist : f 1276 = wd (distance c m j w))
    (alu : ∀ pc, 1773 ≤ pc → pc < 2017 → ∀ (o : AluOp) d xs,
      backward.line pc = (none,.alu o d xs) → o.gives (xs.map (look [] f)) (f d) = true)
    (unpack : ∀ pc, 1773 ≤ pc → pc < 2017 → ∀ x y a,
      backward.line pc = (none,.unpack 32 [x,y] (.reg a)) →
      f x = bits (f a) 0 32 ∧ f y = bits (f a) 32 32)
    (pack : ∀ pc, 2017 ≤ pc → pc < 2049 → ∀ d x y,
      backward.line pc = (none,.alu (.pack 32) d [.reg x,.reg y]) →
      AluOp.gives (.pack 32) [f x,f y] (u d) = true) :
    ∀ g < 2, ∀ i < 16,
      let a := 1341+48*g-i
      u a = AluOp.apply (.pack 32)
        [if keep c (token m w g (2*i)) j then bits (f a) 0 32 else 0xff800000,
         if keep c (token m w g (2*i+1)) j then bits (f a) 32 32 else 0xff800000] := by
  have step (pc : Nat) (o : AluOp) (d : Nat) (xs : List (Src Nat))
      (code : backward.line pc = (none,.alu o d xs)) (ok : sure o = true)
      (hl : 1773 ≤ pc) (hr : pc < 2017) :
      f d = o.apply (xs.map (look [] f)) :=
    gives_eq (alu _ hl hr _ _ _ code) (sure_none ok _)
  have e1793 : f 1408 = AluOp.apply (.setp .lt 32 true) [f 1264,1] :=
    step 1773 (.setp .lt 32 true) 1408 [.reg 1264,.imm 1] rfl rfl (by decide) (by decide)
  have e1794 : f 1409 = AluOp.apply .selp [128,f 1276,f 1408] :=
    step 1774 .selp 1409 [.imm 128,.reg 1276,.reg 1408] rfl rfl (by decide) (by decide)
  rw [left] at e1793
  rw [dist] at e1794
  have both := words hc hm hj hw e1793 e1794
    (step 1775 (.shr 32 true) 1410 [.reg 1409,.imm 31] rfl rfl (by decide) (by decide))
    (step 1776 (.shr 32 false) 1411 [.reg 1410,.imm 26] rfl rfl (by decide) (by decide))
    (step 1777 (.add 32) 1412 [.reg 1409,.reg 1411] rfl rfl (by decide) (by decide))
    (step 1778 (.and 32) 1413 [.reg 1412,.imm 4294967232] rfl rfl (by decide) (by decide))
    (step 1779 (.setp .ne 32 false) 1414 [.reg 1409,.reg 1413] rfl rfl (by decide) (by decide))
    (step 1780 (.setp .lt 32 true) 1415 [.reg 1409,.imm 0] rfl rfl (by decide) (by decide))
    (step 1781 (.and 1) 1416 [.reg 1415,.reg 1414] rfl rfl (by decide) (by decide))
    (step 1782 .selp 1417 [.imm 4294967295,.imm 0,.reg 1416] rfl rfl (by decide) (by decide))
    (step 1783 (.shr 32 true) 1418 [.reg 1412,.imm 6] rfl rfl (by decide) (by decide))
    (step 1784 (.add 32) 1419 [.reg 1418,.reg 1417] rfl rfl (by decide) (by decide))
    (step 1785 (.shl 32) 1420 [.reg 1419,.imm 5] rfl rfl (by decide) (by decide))
    (step 1786 (.sub 32) 1421 [.reg 1409,.reg 1413] rfl rfl (by decide) (by decide))
    (step 1787 (.min 32 true) 1422 [.reg 1421,.imm 32] rfl rfl (by decide) (by decide))
    (step 1788 (.add 32) 1423 [.reg 1420,.reg 1422] rfl rfl (by decide) (by decide))
    (step 1789 (.max 32 true) 1424 [.reg 1423,.imm 0] rfl rfl (by decide) (by decide))
    (step 1790 .mov 1425 [.imm 4294967295] rfl rfl (by decide) (by decide))
    (step 1791 (.shl 32) 1426 [.reg 1425,.reg 1424] rfl rfl (by decide) (by decide))
    (step 1903 (.max 32 true) 1554 [.reg 1423,.imm 32] rfl rfl (by decide) (by decide))
    (step 1904 (.add 32) 1555 [.reg 1554,.imm 4294967264] rfl rfl (by decide) (by decide))
    (step 1905 (.shl 32) 1556 [.reg 1425,.reg 1555] rfl rfl (by decide) (by decide))
  intro g hg i hi
  let mask := 1426 + 130*g
  let d := 1427 + 130*g + 8*i
  have bits' : f mask < 2^32 ∧ ∀ b < 32,
      (f mask).testBit b = keep c (token m w g b) j := by
    rw [show f mask = (if g = 0 then f 1426 else f 1556) by unfold mask; interval_cases g <;> rfl]
    exact both g hg
  obtain ⟨width,bit⟩ := bits'
  obtain ⟨aa,bb,cc,dd,ee,odd⟩ := pair_lines hg hi
  have run {k : Nat} {o : AluOp} {x : Nat} {as : List (Src Nat)}
      (eq : backward.line k = (none,.alu o x as)) (hl : 1773 ≤ k) (hk : k < 2017) :=
    alu k hl hk o x as eq
  obtain ⟨x,y⟩ := unpack _ (by omega) (by omega) _ _ _ cc
  have low : Has f (maskE (d+2) mask (2*i)) (f (d+4)) := by
    have a := run aa (by omega) (by omega)
    have b := run bb (by omega) (by omega)
    have s := run dd (by omega) (by omega)
    by_cases z : i = 0
    · rw [ite_eq_left z] at b s
      rw [maskE,ite_eq_left (by omega)]
      rw [show 2*i = 0 by omega] at a
      exact ⟨f (d+2),0xff800000,f (d+1),rfl,rfl,
        ⟨f d,0,⟨f mask,1,rfl,rfl,a⟩,rfl,b⟩,s⟩
    rw [ite_eq_right z] at b s
    rw [maskE,ite_eq_right (by omega),ite_eq_right (by omega)]
    exact ⟨0xff800000,f (d+2),f (d+1),rfl,rfl,
      ⟨f d,0,⟨f mask,2^(2*i),rfl,rfl,a⟩,rfl,b⟩,s⟩
  have high : Has f (maskE (d+3) mask (2*i+1)) (f (if i = 15 then d+6 else d+7)) := by
    rw [maskE,ite_eq_right (by omega : 2*i+1 ≠ 0)]
    by_cases z : i = 15
    · rw [ite_eq_left z] at odd ⊢
      rw [ite_eq_left (by omega)]
      obtain ⟨a,s⟩ := odd
      exact ⟨0xff800000,f (d+3),f (d+5),rfl,rfl,
        ⟨f mask,4294967295,rfl,rfl,run a (by omega) (by omega)⟩,run s (by omega) (by omega)⟩
    rw [ite_eq_right z] at odd ⊢
    rw [ite_eq_right (by omega)]
    obtain ⟨a,b,s⟩ := odd
    exact ⟨0xff800000,f (d+3),f (d+6),rfl,rfl,
      ⟨f (d+5),0,⟨f mask,2^(2*i+1),rfl,rfl,run a (by omega) (by omega)⟩,rfl,
        run b (by omega) (by omega)⟩,run s (by omega) (by omega)⟩
  have l := score (by omega) width (bit (2*i) (by omega)) low
  have r := score (by omega) width (bit (2*i+1) (by omega)) high
  have eq := gives_eq (pack _ (by omega) (by omega) _ _ _ ee) rfl
  dsimp only
  rw [eq,l,r,x,y]

/-- The operand of the scaled FMA in `Pair`. Use `bypass` for the
branch predicate and `decoded` at pair index `b/2` on the mask path.
Even the bypass is stated on bits so no constraint on other bits of
the input register is necessary. -/
theorem entry {x y take : Nat} (pair : j/256 = p) (hb : b < 32)
    (test : take ≠ 0 ↔ 256*p+256 ≤ c.keys ∧ 256*p+255+c.queries ≤ 32*m+c.keys)
    (same : take ≠ 0 → y = x)
    (mask : take = 0 → b/2 < 16 → y = AluOp.apply (.pack 32)
      [if keep c (token m w g (2*(b/2))) j then bits x 0 32 else 0xff800000,
       if keep c (token m w g (2*(b/2)+1)) j then bits x 32 32 else 0xff800000]) :
    bits y (32*(b%2)) 32 =
      if keep c (token m w g b) j then bits x (32*(b%2)) 32 else FA4Causal.negInf := by
  by_cases pass : take ≠ 0
  · rw [same pass,bypass_keep (test.mp pass) pair w g b,ite_eq_left rfl]
  have width (v : Nat) : bits x v 32 < 2^32 := Nat.mod_lt _ (by decide)
  rw [mask (not_not.mp pass) (by omega),AluOp.apply]
  rw [bits_cat (by omega) (by split; exact width _; decide) (by split; exact width _; decide)]
  rcases (show b%2 = 0 ∨ b%2 = 1 by omega) with h | h
  · rw [ite_eq_left h,show 2*(b/2) = b by omega,h]
    rfl
  rw [ite_eq_right (by omega),show 2*(b/2)+1 = b by omega,h]
  rfl

end Lachesis.Backward.Main.Mask

#print axioms Lachesis.Backward.Main.Mask.visited
#print axioms Lachesis.Backward.Main.Mask.cover
#print axioms Lachesis.Backward.Main.Mask.bypass
#print axioms Lachesis.Backward.Main.Mask.bypass_keep
#print axioms Lachesis.Backward.Main.Mask.words
#print axioms Lachesis.Backward.Main.Mask.score
#print axioms Lachesis.Backward.Main.Mask.decoded
#print axioms Lachesis.Backward.Main.Mask.entry
