import Kernels.GatedDelta.HostArith
import Kernels.FA4SplitContext.TileVisits

/-! # Arithmetic of the forward decoder

The premises are the equations of unrolled stretches, for use after
the deterministic integer operations have been read by Flow. The
initial ticket decoder and the decoder used by the loader have the
same divisions. The two AND predicates occur in either order. -/

namespace Lachesis.FA4SplitContext
open Front Flow

/-- F268–277 and F662–671. GatedDelta's mask argument with eight low bits
gives the query pairs. For keys (six low bits) use GatedDelta.ceil_count. -/
theorem ceil256 {n a u r j k t b v w o : Nat} (hn : n < 2^31)
    (e1 : a = AluOp.apply (.shr 32 true) [n,31])
    (e2 : u = AluOp.apply (.shr 32 false) [a,24])
    (e3 : r = AluOp.apply (.add 32) [n,u])
    (e4 : j = AluOp.apply (.shr 32 true) [r,8])
    (e5 : k = AluOp.apply (.and 32) [r,4294967040])
    (e6 : t = AluOp.apply (.setp .ne 32 false) [n,k])
    (e7 : b = AluOp.apply (.setp .gt 32 true) [n,4294967295])
    (e8 : v = AluOp.apply (.and 1) [b,t])
    (e9 : w = AluOp.apply .selp [1,0,v])
    (e10 : o = AluOp.apply (.add 32) [j,w]) : o = (n+255)/256 := by
  have hu : u = 0 := by
    rw [e2,e1,GatedDelta.sar_nat hn (by decide),Nat.div_eq_of_lt hn]
    rfl
  have hr : r = n := by rw [e3,hu,a_add]; omega
  rw [hr,GatedDelta.sar_nat hn (by decide)] at e4
  rw [hr, show 4294967040 = (2^(32-8)-1)*2^8 from rfl,
    GatedDelta.mask_down (p := 8) (by omega) (by decide)] at e5
  rw [a_gts,toInt_small hn,show toInt 32 4294967295 = -1 by decide,ind_one (by omega)] at e7
  have hv : v = ind (n % 256 ≠ 0) := by
    rw [e8,e7,e6,a_ne,e5]
    unfold ind
    split <;> split <;> first | rfl | omega
  rw [e10,e4,e9,hv,a_sel_ind,a_add]
  split <;> omega

/-- A nonnegative signed division is a natural division, with all
inputs and outputs within int32. -/
theorem sdiv32 {n m : Nat} (hn : n < 2^31) (hm : 0 < m) (hm' : m < 2^31) :
    AluOp.unspec (.div 32 true) [n,m] = none ∧ AluOp.apply (.div 32 true) [n,m] = n/m := by
  refine ⟨div_ok (by omega),?_⟩
  change ofInt 32 ((toInt 32 n).tdiv (toInt 32 m)) = _
  rw [toInt_small hn,toInt_small hm',← Int.ofNat_tdiv,ofInt_nat (by have := Nat.div_le_self n m; omega)]

/-- F402–409 and the identical corrected quotient in each role. -/
theorem floor32 {n m d p a u v t w o : Nat} (hn : n < 2^31)
    (hm : 0 < m) (hm' : m < 2^31)
    (e1 : d = AluOp.apply (.div 32 true) [n,m])
    (e2 : p = AluOp.apply (.mulLo 32) [d,m])
    (e3 : a = AluOp.apply (.setp .ne 32 false) [n,p])
    (e4 : u = AluOp.apply (.xor 32) [n,m])
    (e5 : v = AluOp.apply (.setp .lt 32 true) [u,0])
    (e6 : t = AluOp.apply (.and 1) [v,a] ∨ t = AluOp.apply (.and 1) [a,v])
    (e7 : w = AluOp.apply .selp [4294967295,0,t])
    (e8 : o = AluOp.apply (.add 32) [d,w]) : o = n/m ∧ p ≤ n := by
  rw [(sdiv32 hn hm hm').2] at e1
  have dv := Nat.div_le_self n m
  have dp := Nat.div_mul_le_self n m
  rw [e1,a_mul,Nat.mod_eq_of_lt (by omega)] at e2
  rw [a_xor (by omega) (by omega)] at e4
  have hu : u < 2^31 := e4.symm ▸ Nat.xor_lt_two_pow hn hm'
  rw [a_lts,toInt_small hu,toInt_small (by decide),ind_zero (by omega)] at e5
  have ht : t = 0 := by
    rcases e6 with e | e <;> rw [e,e5,e3,a_ne] <;> unfold ind <;> split <;> rfl
  rw [e8,e1,e7,ht,a_sel,a_add]
  simp only [↓reduceIte,Nat.add_zero]
  exact ⟨Nat.mod_eq_of_lt (by omega), by omega⟩

theorem rem32 {n m d p r : Nat} (hn : n < 2^31) (hd : d = n/m)
    (e1 : p = AluOp.apply (.mulLo 32) [d,m])
    (e2 : r = AluOp.apply (.sub 32) [n,p]) : r = n % m := by
  have eq := Nat.div_add_mod' n m
  rw [e2,e1,hd,a_mul,Nat.mod_eq_of_lt (by omega),a_sub_nat (by omega) (by omega)]
  omega

/-- F4196–4202. Every decoded head and split passes the signed checks. -/
theorem accepted32 {h s cap u p q r d out : Nat} (hh : h < 16) (hs : s < cap)
    (hc : cap ≤ 9)
    (e1 : u = AluOp.apply (.or 32) [h,s])
    (e2 : p = AluOp.apply (.setp .lt 32 true) [h,16])
    (e3 : q = AluOp.apply (.setp .gt 32 true) [u,4294967295])
    (e4 : r = AluOp.apply (.setp .lt 32 true) [s,cap])
    (e5 : d = AluOp.apply (.and 1) [p,r])
    (e6 : out = AluOp.apply (.and 1) [d,q]) : out = 1 := by
  have hu : u < 2^31 := by
    change u = (h ||| s) % 2^32 at e1
    have : h ||| s < 2^31 := Nat.or_lt_two_pow (by omega) (by omega)
    omega
  rw [a_lts,toInt_small (by omega),toInt_small (by decide),ind_one (by omega)] at e2
  rw [a_gts,toInt_small hu,show toInt 32 4294967295 = -1 by decide,ind_one (by omega)] at e3
  rw [a_lts,toInt_small (by omega),toInt_small (by omega),ind_one (by omega)] at e4
  rw [e6,e5,e2,e3,e4]
  rfl

/-- F4206–4208. The packed word is nonnegative. -/
theorem pack_split {d s a b z : Nat} (hd : d ≤ 9) (hs : s < d)
    (e1 : a = AluOp.apply (.shl 32) [d,16]) (e2 : b = AluOp.apply .selp [a,0,1])
    (e3 : z = AluOp.apply (.or 32) [b,s]) :
    z = 2^16*d + s ∧ z < 2^31 := by
  rw [a_shl (P := 2^16) rfl,Nat.mod_eq_of_lt (by omega),Nat.mul_comm] at e1
  have eb : b = 2^16*d := by rw [e2,a_sel,if_neg (by decide),e1]
  change z = (b ||| s) % 2^32 at e3
  rw [eb,← Nat.two_pow_add_eq_or_of_lt (by omega)] at e3
  omega

/-- F1187–1198. From the packed word and N, the loader gets exactly
the nonempty clamped interval of the proof. -/
theorem Host.block_interval {c : Call} {p f a : Launched} (H : Host c p f a)
    {b s z d t u v q active w lo r hi empty : Nat} (hb : b < c.batch) (hs : s < c.count b)
    (hz : z = 2^16*c.count b + s)
    (e1 : d = AluOp.apply (.shr 32 true) [z,16])
    (e2 : t = AluOp.apply (.and 32) [z,65535])
    (e3 : u = AluOp.apply (.add 32) [d,c.n b])
    (e4 : v = AluOp.apply (.add 32) [u,4294967295])
    (e5 : q = AluOp.apply (.div 32 true) [v,d])
    (e6 : active = AluOp.apply (.setp .gt 32 true) [c.n b,0])
    (e7 : w = AluOp.apply .selp [q,0,active])
    (e8 : lo = AluOp.apply (.mulLo 32) [w,t])
    (e9 : r = AluOp.apply (.add 32) [lo,w])
    (e10 : hi = AluOp.apply (.min 32 true) [r,c.n b])
    (e11 : empty = AluOp.apply (.setp .ge 32 true) [lo,hi]) :
    d = c.count b ∧ t = s ∧ w = c.width b (c.count b) ∧
      lo = s*w ∧ hi = min (lo+w) (c.n b) ∧ empty = 0 := by
  have dd := (H.count_bounds b).1
  have dc := (H.count_bounds b).2.trans H.splits_bounds.2
  obtain ⟨npos,nmax,_,wpos,wmax,live,hmax,unclamped⟩ := H.block_bounds hb hs
  rw [GatedDelta.sar_nat (by omega) (by decide)] at e1
  rw [a_low (k := 16) (y := 65535) rfl (by decide)] at e2
  have hd : d = c.count b := by omega
  have ht : t = s := by omega
  rw [a_add] at e3 e4
  have hv : v = c.n b + c.count b - 1 := by omega
  rw [(sdiv32 (n:=v) (m:=d) (by omega) (by omega) (by omega)).2] at e5
  rw [a_gts,toInt_small (x := 0) (by decide),toInt_small (by omega),ind_one (by omega)] at e6
  have hw : w = c.width b (c.count b) := by rw [e7,e6,a_sel,if_neg (by decide),e5,hv,hd]; rfl
  rw [← hw] at live hmax unclamped
  rw [a_mul,ht,Nat.mul_comm,Nat.mod_eq_of_lt (by omega)] at e8
  rw [← e8] at live hmax unclamped
  rw [a_add,Nat.mod_eq_of_lt (by omega)] at e9
  rw [min32 true (by omega) (by omega),e9] at e10
  rw [a_ges,toInt_small (by omega),toInt_small (by omega),ind_zero (by omega)] at e11
  exact ⟨hd,ht,hw,e8,e10,e11⟩

end Lachesis.FA4SplitContext

#print axioms Lachesis.FA4SplitContext.Host.block_interval
