import Kernels.FA4Backward.Strips
import Kernels.FA4Causal.Tile

/-! # Query tiles in the two-CTA backward pass

The equations are the decoded ALU operations, with the PC as subscript.
The inputs are query count (register 7), key count (8), cluster x (1210),
and the thread coordinates. As in FA4Causal.Tile, use `wd` even at
intermediate additions that wrap. Signed interpretations need a proof
that the represented number fits. Both CTAs visit the same nonempty
interval, even when the second CTA owns only keys in the padding.
-/

namespace Lachesis.Backward.Main
open Lachesis.Flow
open FA4Causal (wd Fits32 wd_nat wd_lt32 toInt_wd wd_add wd_sub wd_shl wd_sar
  wd_max wd_ne bias)

set_option maxHeartbeats 900000
set_option maxRecDepth 8192

variable {c : Call} {m p j w i r : Nat}

theorem signed_nat {n : Nat} (hn : n < 2^31) : toInt 32 n = (n : ℤ) := by
  unfold toInt
  split <;> omega

/-- PC 1631–1641. The quotient is exact, so the ceiling correction
(register 1223) vanishes on every call in the contract. -/
theorem upper (hc : c.Sizes)
    {packed sign adj sum tiles back diff pos pred rem limit : Nat}
    (e1631 : packed = AluOp.apply (.shl 32) [c.queries,2])
    (e1632 : sign = AluOp.apply (.shr 32 true) [c.queries,31])
    (e1633 : adj = AluOp.apply (.shr 32 false) [sign,27])
    (e1634 : sum = AluOp.apply (.add 32) [c.queries,adj])
    (e1635 : tiles = AluOp.apply (.shr 32 true) [sum,5])
    (e1636 : back = AluOp.apply (.shl 32) [tiles,7])
    (e1637 : diff = AluOp.apply (.setp .ne 32 false) [packed,back])
    (e1638 : pos = AluOp.apply (.setp .gt 32 true) [c.queries,4294967295])
    (e1639 : pred = AluOp.apply (.and 1) [pos,diff])
    (e1640 : rem = AluOp.apply .selp [1,0,pred])
    (e1641 : limit = AluOp.apply (.add 32) [tiles,rem]) :
    packed = 4*c.queries ∧ tiles = c.tiles ∧ rem = 0 ∧ limit = c.tiles := by
  have q := (Layout.widths hc).1
  have full := hc.full
  have hq : wd c.queries = c.queries := wd_nat (by omega)
  have fit : Fits32 c.queries := by unfold Fits32; omega
  have a : packed = 4*c.queries := by
    rw [e1631,a_shl (P:=4) (by decide)]; omega
  rw [← hq,wd_sar fit (by decide),show (c.queries : ℤ) / 2^31 = 0 by omega] at e1632
  have b : adj = 0 := by rw [e1633,e1632]; rfl
  have s : sum = c.queries := by rw [e1634,b,a_add]; omega
  have t : tiles = c.tiles := by
    rw [e1635,s,← hq,wd_sar fit (by decide)]
    unfold wd ofInt Call.tiles
    omega
  have eq : back = packed := by
    rw [e1636,t,a_shl (P:=128) (by decide),a]
    unfold Call.tiles
    omega
  have zero : diff = 0 := by rw [e1637,eq,a_ne]; simp [ind]
  have one : pos = 1 := by
    rw [e1638,a_gts,show toInt 32 4294967295 = -1 from rfl,signed_nat (by omega)]
    exact ind_one (by omega)
  have z : rem = 0 := by rw [e1640,e1639,zero,one]; rfl
  refine ⟨a,t,z,?_⟩
  rw [e1641,t,z,a_add]
  unfold Call.tiles
  omega

/-- PC 1642–1650. The sign extension and the 127 bias implement
truncating division of the packed difference by 128. After max with
zero this is the natural quotient used by `firstQuery`. -/
theorem lower (hc : c.Sizes) (hp : p < c.pairs)
    {start sum gap packed sign adj biased div first : Nat}
    (e1642 : start = AluOp.apply (.shl 32) [p,8])
    (e1643 : sum = AluOp.apply (.add 32) [c.queries,start])
    (e1644 : gap = AluOp.apply (.sub 32) [sum,c.keys])
    (e1645 : packed = AluOp.apply (.shl 32) [gap,2])
    (e1646 : sign = AluOp.apply (.shr 32 true) [packed,31])
    (e1647 : adj = AluOp.apply (.shr 32 false) [sign,25])
    (e1648 : biased = AluOp.apply (.add 32) [packed,adj])
    (e1649 : div = AluOp.apply (.shr 32 true) [biased,7])
    (e1650 : first = AluOp.apply (.max 32 true) [div,0]) :
    start = 256*p ∧ first = firstQuery c (256*p)/32 ∧ first < c.tiles := by
  obtain ⟨hq,hk,pad,_⟩ := Layout.widths hc
  obtain ⟨base,_,lo,hi⟩ := Layout.schedule hc hp
  have h : start = 256*p := by rw [e1642,a_shl (P:=256) (by decide)]; omega
  have hs : sum = c.queries + 256*p := by rw [e1643,h,a_add]; omega
  let d : ℤ := 4*((c.queries : ℤ)+256*p-c.keys)
  have hd : Fits32 d := by unfold Fits32 d; omega
  have pack : packed = wd d := by
    rw [hs,a_sub] at e1644
    rw [e1645,e1644]
    change AluOp.apply (.shl 32) [wd (((c.queries + 256*p : Nat) : ℤ)-c.keys),2] = _
    rw [wd_shl _ (by decide)]
    congr 1
    unfold d
    push_cast
    omega
  obtain ⟨bl,bh,hb⟩ := bias pack hd e1646 e1647 e1648
  rw [hb,wd_sar ⟨bl,bh⟩ (by decide)] at e1649
  have fit : Fits32 ((d + if d < 0 then 127 else 0) / 2^7) := by unfold Fits32; omega
  have ht := (Layout.widths hc).2.2.2.1
  have visits := Strips.has_work hc hp
  have eq : first = firstQuery c (256*p)/32 := by
    rw [e1650,e1649,show (0 : Nat) = wd 0 from rfl,wd_max fit (by decide)]
    have arith : max ((d + if d < 0 then 127 else 0) / 2^7) 0 =
        ((firstQuery c (256*p)/32 : Nat) : ℤ) := by
      unfold firstQuery d
      split <;> omega
    rw [arith,wd_nat (by omega)]
  exact ⟨h,eq,by rw [eq]; exact visits⟩

/-- The launch never takes the empty-loop exit at PC 1672. -/
theorem enter (hc : c.Sizes) (hp : p < c.pairs)
    {first count past skip : Nat} (hf : first = firstQuery c (256*p)/32)
    (e1651 : count = AluOp.apply (.sub 32) [c.tiles,first])
    (e1652 : past = AluOp.apply (.add 32) [256*p,256])
    (e1671 : skip = AluOp.apply (.setp .lt 32 true) [count,1]) :
    count = c.tiles - first ∧ 0 < count ∧ past = 256*p+256 ∧ skip = 0 := by
  have lt : first < c.tiles := by rw [hf]; exact Strips.has_work hc hp
  obtain ⟨_,hk,hp',ht,_⟩ := Layout.widths hc
  have base := (Layout.schedule hc hp).1
  rw [a_sub_nat lt.le (by omega)] at e1651
  refine ⟨e1651,by omega,by rw [e1652,a_add]; omega,?_⟩
  rw [e1671,a_lts,signed_nat (by omega),signed_nat (by decide)]
  exact ind_zero (by omega)

/-- The key row owned by a thread includes the rank displacement, even
for the padding of the last key pair. Registers 1197 and 1200 carry
the broadcast low block bit and the warpgroup's column displacement. -/
theorem coordinates (hc : c.Sizes) (hp : p < c.pairs) (hr : r < 2)
    {tid bit wg col rank row sign sum even low base off key left : Nat}
    (e31 : rank = AluOp.apply (.and 32) [2*p+r,1])
    (e1637 : bit = AluOp.apply (.and 32) [tid,128])
    (e1639 : wg = AluOp.apply (.shr 32 false) [bit,7])
    (e1640 : col = AluOp.apply (.shl 32) [wg,5])
    (e1673 : row = AluOp.apply (.and 32) [tid,127])
    (e1674 : sign = AluOp.apply (.shr 32 false) [rank,31])
    (e1675 : sum = AluOp.apply (.add 32) [rank,sign])
    (e1676 : even = AluOp.apply (.and 32) [sum,33554430])
    (e1677 : low = AluOp.apply (.sub 32) [rank,even])
    (e1679 : base = AluOp.apply (.add 32) [256*p,row])
    (e1680 : off = AluOp.apply (.shl 32) [low,7])
    (e1681 : key = AluOp.apply (.add 32) [base,off])
    (e1682 : left = AluOp.apply (.sub 32) [c.keys,key]) :
    rank = r ∧ wg = tid/128%2 ∧ wg < 2 ∧ col = 32*wg ∧
    key = 256*p+128*r+tid%128 ∧ key < c.padded .k ∧ key/256 = p ∧
    left = wd ((c.keys : ℤ)-key) := by
  have pad := (Layout.widths hc).2.2.1
  have endKey : 256*p+256 ≤ c.padded .k := by change _ ≤ 256*c.pairs; omega
  rw [a_low (k:=1) (y:=1) rfl (by decide)] at e31
  rw [a_bit (k:=7) (y:=128) rfl (by decide)] at e1637
  rw [a_shr_div (P:=128) (by decide)] at e1639
  rw [a_shl (P:=32) (by decide)] at e1640
  rw [a_low (k:=7) (y:=127) rfl (by decide)] at e1673
  rw [a_shr_div (P:=2147483648) (by decide)] at e1674
  rw [a_add] at e1675 e1679 e1681
  have z : even = 0 := by
    have small : sum = 0 ∨ sum = 1 := by omega
    rcases small with h|h <;> rw [e1676,h] <;> rfl
  rw [a_sub_nat (by omega) (by omega)] at e1677
  rw [a_shl (P:=128) (by decide)] at e1680
  rw [a_sub] at e1682
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,e1682⟩

/-- Signed distance in packed columns from the first column this
thread reads to the first one that can see its key. -/
def distance (c : Call) (m j w : Nat) : ℤ :=
  4*((j : ℤ)+c.queries-c.keys) - 128*m - 32*w

theorem distance_fits (hc : c.Sizes) (hm : m ≤ c.tiles) (hj : j < c.padded .k)
    (hw : w < 2) : Fits32 (distance c m j w) := by
  have widths := Layout.widths hc
  unfold Fits32 distance
  omega

/-- The initialization at PC 1686–1694. This also evaluates the
distance expression at any later tile. -/
theorem initial (hc : c.Sizes) (hm : m < c.tiles) (hj : j < c.padded .k) (hw : w < 2)
    {d count tile start total rhs key gap out : Nat}
    (e1686 : d = AluOp.apply (.sub 32) [m,c.tiles])
    (e1687 : count = AluOp.apply (.sub 32) [d,0])
    (e1688 : tile = AluOp.apply (.shl 32) [m,7])
    (e1689 : start = AluOp.apply (.or 32) [tile,32*w])
    (e1690 : total = AluOp.apply (.shl 32) [c.keys,2])
    (e1691 : rhs = AluOp.apply (.add 32) [start,total])
    (e1692 : key = AluOp.apply (.shl 32) [j,2])
    (e1693 : gap = AluOp.apply (.sub 32) [key,rhs])
    (e1694 : out = AluOp.apply (.add 32) [4*c.queries,gap]) :
    count = wd ((m : ℤ)-c.tiles) ∧ tile = 128*m ∧ out = wd (distance c m j w) := by
  have widths := Layout.widths hc
  have step : tile = 128*m := by rw [e1688,a_shl (P:=128) (by decide)]; omega
  have disj : start = 128*m+32*w := by
    rw [e1689,step]
    change (2^7*m ||| 32*w) % 2^32 = _
    rw [← Nat.two_pow_add_eq_or_of_lt (by omega : 32*w < 2^7)]
    omega
  have arg : gap = wd (4*(j : ℤ)-(128*m+32*w+4*c.keys)) := by
    rw [a_shl (P:=4) (by decide)] at e1690 e1692
    rw [a_add] at e1691
    rw [e1693,a_sub]
    change wd ((key : ℤ) - rhs) = _
    congr 1
    omega
  refine ⟨?_,step,?_⟩
  · rw [a_sub] at e1686
    have small : d < 2^32 := by rw [e1686]; exact wd_lt32 _
    rw [e1687,a_sub_nat (Nat.zero_le _) small,Nat.sub_zero]
    exact e1686
  rw [← wd_nat (n:=4*c.queries) (by omega),arg,wd_add] at e1694
  rw [e1694]
  congr 1
  unfold distance
  omega

/-- PC 2734–2736 and 2740. The last iteration still computes the
next distance. Its branch is untaken exactly at the exclusive end. -/
theorem advance (hc : c.Sizes) (hm : m < c.tiles) (j w : Nat)
    {next count more out tile : Nat}
    (e1762 : next = AluOp.apply (.add 32) [128*m,128])
    (e2734 : count = AluOp.apply (.add 32) [wd ((m : ℤ)-c.tiles),1])
    (e2735 : more = AluOp.apply (.setp .ne 32 false) [count,0])
    (e2736 : out = AluOp.apply (.add 32) [wd (distance c m j w),4294967168])
    (e2740 : tile = AluOp.apply .mov [next]) :
    count = wd (((m+1 : Nat) : ℤ)-c.tiles) ∧ (more ≠ 0 ↔ m+1 < c.tiles) ∧
    out = wd (distance c (m+1) j w) ∧ tile = 128*(m+1) := by
  have ht := (Layout.widths hc).2.2.2.1
  rw [show (1 : Nat) = wd 1 from rfl,wd_add] at e2734
  have fit : Fits32 ((m : ℤ)-c.tiles+1) := by unfold Fits32; omega
  refine ⟨?_,?_,?_,?_⟩
  · rw [e2734]; congr 1; omega
  · rw [e2734,show (0 : Nat) = wd 0 from rfl,wd_ne fit (by decide)] at e2735
    rw [e2735,ind_ne]
    omega
  · rw [e2736,show (4294967168 : Nat) = wd (-128) from rfl,wd_add]
    congr 1
    unfold distance
    omega
  · rw [e2740,a_mov,e1762,a_add]; omega

end Lachesis.Backward.Main

#print axioms Lachesis.Backward.Main.upper
#print axioms Lachesis.Backward.Main.lower
#print axioms Lachesis.Backward.Main.enter
#print axioms Lachesis.Backward.Main.coordinates
#print axioms Lachesis.Backward.Main.initial
#print axioms Lachesis.Backward.Main.advance
