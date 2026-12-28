import Kernels.AllReduce.Clear.Atomic
import Kernels.AllReduce.Push.Trigger
import Kernels.AllReduce.Ring.Clear

/-! # A clear iteration, common to both halves

The second loop reuses the initial lane index as its cursor. Only the first loop needs to save that index across iterations. Both advance by the width of the entire launch.

A warp clears the slots of its lanes together: with `c` of them below the loop's end, lane `l` takes words `l`, `l+c`, `l+2c` and `l+3c` from the first slot on. The two guards ask that the first and the last of these slots lie in the buffers, even before the turn is known. -/

namespace Lachesis.AllReduce.Clear
open Front Lachesis.Flow Push

def head (second : Bool) : Nat := if second then 656 else 114
def next (second : Bool) : Nat := if second then 686 else 144
def finish (second : Bool) : Nat := if second then 693 else 147

structure Lane where
  C : Calls
  r : Nat
  n : Nat
  x : Nat
  y : Nat
  u : Nat
  w : Turn

def Lane.saved (L : Lane) (second : Bool) : Regs :=
  if second then [(1,128),(4,7),(5,L.n)] else fields L.C L.r L.n L.x L.y L.u L.w

def Lane.live (L : Lane) (second : Bool) (a stop idx : Nat) : Regs :=
  [(if second then 89 else 105,idx),(if second then 600 else 97,stop),
   (if second then 605 else 102,a),
   (if second then 606 else 103,(L.C.buffer L.r L.r+a)%2^64),
   (if second then 607 else 104,3*L.C.size-16)] ++ L.saved second

/-- When a lane issues its minimum `d`, from the start of the iteration. -/
def tick (d : Nat) : Nat := if d = 0 then 22 else 23+2*d

/-- Four minima, each `c` words behind the last. -/
def batch (κ r b o c i : Nat) (v : Nat → Val) : Actions :=
  [(i+22,atomic κ r b (o+4*(0*c)) (v 0)),(i+25,atomic κ r b (o+4*(1*c)) (v 1)),
   (i+27,atomic κ r b (o+4*(2*c)) (v 2)),(i+29,atomic κ r b (o+4*(3*c)) (v 3))]

/-- One iteration, by lane `l` of a warp whose `c` slots start at `o`. -/
def access (κ r b size o c l i : Nat) (v : Nat → Val) : Actions :=
  if o+16*c ≤ 3*size then batch κ r b (o+4*l) c i v else []

variable {S : Launches} {t : S.Thread} {T : Track (S.prog.env t) (Follows (S := S) t.1)}
    {L : Lane} {second : Bool} {i a idx stop : Nat}

set_option maxRecDepth 10000
set_option maxHeartbeats 4500000

private theorem high {x : Nat} (hx : x < 2^32) :
    AluOp.apply (.and 32) [x,4294967264] = Calls.lead x := by
  have low : x &&& 4294967264 = Calls.lead x := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Calls.lead,Nat.testBit_and,show 32*(x/32) = 2^5*(x/2^5) from rfl,Nat.testBit_two_pow_mul,
      Nat.testBit_div_two_pow,show 4294967264 = 2^5*(2^27-1) from rfl,Nat.testBit_two_pow_mul,
      Nat.testBit_two_pow_sub_one]
    by_cases h : 5 ≤ i
    · rw [Nat.sub_add_cancel h]
      by_cases k : i - 5 < 27
      · simp [h,k]
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))]
        simp
    · simp [h]
  rw [a_and (by rw [low]; unfold Calls.lead; omega),low]

private theorem high64 {x : Nat} (hx : x < 2^32) :
    AluOp.apply (.and 64) [16*x,68719476224] = 16*Calls.lead x := by
  have low : 16*x &&& 68719476224 = 16*Calls.lead x := by
    have h := high hx
    change (x &&& 4294967264) % 2^32 = _ at h
    rw [Nat.mod_eq_of_lt (Nat.and_lt_two_pow _ (by decide))] at h
    rw [←h,show (68719476224 : Nat) = 2^4*4294967264 from rfl,show 16*x = 2^4*x from rfl,
      show 16*(x &&& 4294967264) = 2^4*(x &&& 4294967264) from rfl]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and,Nat.testBit_two_pow_mul]
    by_cases h : 4 ≤ i <;> simp [h]
  rw [a_and (by rw [low]; unfold Calls.lead; omega),low]

private theorem lane (x : Nat) : AluOp.apply (.and 64) [4*x,124] = 4*(x%32) := by
  have low : 4*x &&& 124 = 4*(x%32) := by
    rw [show (124 : Nat) = 2^2*31 from rfl,show 4*x = 2^2*x from rfl,show x%32 = x &&& 31 from
      (Nat.and_two_pow_sub_one_eq_mod x 5).symm]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show 4*(x &&& 31) = 2^2*(x &&& 31) from rfl]
    simp only [Nat.testBit_and,Nat.testBit_two_pow_mul]
    by_cases h : 2 ≤ i <;> simp [h]
  rw [a_and (by rw [low]; omega),low]

private theorem here {x : Nat} (lt : x < 2^64) : some (ofInt 64 ((x : Int)+0)) = some x :=
  displaced (y := 0) rfl lt

theorem body (H : History S L.C) (h : OfText (S.prog.env t) text.line Site.pushEnd 0)
    (g : Region S.launches[t.1] L.r L.r (L.C.buffer L.r L.r) (3*L.C.size))
    (lt : idx < stop) (small : stop ≤ 2^28)
    (p : T.Walk i i (head second) 0 (L.live second a stop idx) []) :
    ∃ v j, j ≤ i+30 ∧ T.Walk i j (next second) 0 (L.live second a stop idx)
      (access t.1.val L.r (L.C.buffer L.r L.r) L.C.size ((a+16*Calls.lead idx)%2^64)
        (Calls.share stop idx) (idx%32) i v) := by
  let s := Calls.lead idx
  let c := Calls.share stop idx
  let l := idx%32
  let o := (a+16*s)%2^64
  let b := L.C.buffer L.r L.r
  have hb : b + 3*L.C.size < 2^64 := g.bound
  have ol : o < 2^64 := Nat.mod_lt _ (by decide)
  have room := H.contract.room
  obtain ⟨hl,hc,top⟩ : l < c ∧ c ≤ 32 ∧ s + c ≤ stop := Calls.share_pos lt
  have hs : s ≤ idx := Nat.mul_div_le idx 32
  change ∃ v j, j ≤ i+30 ∧ T.Walk i j _ 0 _ (access t.1.val L.r b L.C.size o c l i v)
  unfold access
  cases second
  all_goals
    have p := p.alu (ns := [idx,4294967264]) (w := s) h rfl rfl rfl rfl rfl (high (by omega))
    have p := p.alu (ns := [stop,s]) (w := stop-s) h rfl rfl rfl rfl rfl (a_sub_nat (by omega) (by omega))
    have p := p.alu (ns := [stop-s,32]) (w := c) h rfl rfl rfl rfl rfl (a_min (by omega) (by decide))
    have p := p.alu (ns := [s]) (w := s) h rfl rfl rfl rfl rfl (by rw [a_cvt]; omega)
    have p := p.alu (ns := [idx]) (w := idx) h rfl rfl rfl rfl rfl (by rw [a_cvt]; omega)
    have p := p.alu (ns := [idx,4]) (w := 16*idx) h rfl rfl rfl rfl rfl
      (by rw [a_shl (P := 16) rfl]; omega)
    have p := p.alu (ns := [16*idx,68719476224]) (w := 16*s) h rfl rfl rfl rfl rfl (high64 (by omega))
    have p := p.alu (ns := [a,16*s]) (w := o) h rfl rfl rfl rfl rfl rfl
    have p := p.alu (ns := [o,3*L.C.size-16]) (w := ind (¬o+16 ≤ 3*L.C.size))
      h rfl rfl rfl rfl rfl (outside H ol)
    have p := p.branch (w := ind (¬o+16 ≤ 3*L.C.size)) h rfl rfl rfl
    by_cases first : o+16 ≤ 3*L.C.size
    · rw [ite_eq_left (ind_zero (not_not.mpr first))] at p
      let e := o+16*(c-1)
      have p := p.alu (ns := [c,4294967295]) (w := c-1) h rfl rfl rfl rfl rfl (by rw [a_add]; omega)
      have p := p.alu (ns := [c-1,16]) (w := 16*(c-1)) h rfl rfl rfl rfl rfl
        (by rw [a_wide (by omega) (by decide),Nat.mul_comm])
      have p := p.alu (ns := [o,16*(c-1)]) (w := e) h rfl rfl rfl rfl rfl
        (by rw [a_add]; exact Nat.mod_eq_of_lt (show o+16*(c-1) < 2^64 by omega))
      have p := p.alu (ns := [e,3*L.C.size-16]) (w := ind (¬e+16 ≤ 3*L.C.size))
        h rfl rfl rfl rfl rfl (outside H (show o+16*(c-1) < 2^64 by omega))
      have p := p.branch (w := ind (¬e+16 ≤ 3*L.C.size)) h rfl rfl rfl
      have last : e+16 = o+16*c := by unfold e; omega
      by_cases yes : o+16*c ≤ 3*L.C.size
      · rw [ite_eq_left (ind_zero (not_not.mpr (by omega)))] at p
        have p := p.alu (ns := [s,4]) (w := 16*s) h rfl rfl rfl rfl rfl
          (by rw [a_shl (P := 16) rfl]; omega)
        have p := p.alu (ns := [(b+a)%2^64,16*s]) (w := b+o) h rfl rfl rfl rfl rfl (by
          rw [more,← Nat.add_mod_mod]
          exact Nat.mod_eq_of_lt (show b+o < 2^64 by omega))
        have p := p.alu (ns := [idx,2]) (w := 4*idx) h rfl rfl rfl rfl rfl
          (by rw [a_shl (P := 4) rfl]; omega)
        have p := p.alu (ns := [4*idx]) (w := 4*idx) h rfl rfl rfl rfl rfl (by rw [a_cvt]; omega)
        have p := p.alu (ns := [4*idx,124]) (w := 4*l) h rfl rfl rfl rfl rfl (lane idx)
        have p := p.alu (ns := [b+o,4*l]) (w := b+(o+4*l+4*(0*c))) h rfl rfl rfl rfl rfl
          (by rw [a_add]; omega)
        have p := p.alu (ns := [2147483648]) (w := 2^31) h rfl rfl rfl rfl rfl rfl
        obtain ⟨_,v0,p⟩ := minimum (off := o+4*l+4*(0*c)) H h g (by omega) p rfl rfl
          (here (x := b+(o+4*l+4*(0*c))) (by omega)) rfl
        have p := p.alu (ns := [c,4]) (w := 4*c) h rfl rfl rfl rfl rfl
          (by rw [a_wide (by omega) (by decide),Nat.mul_comm])
        have p := p.alu (ns := [b+(o+4*l+4*(0*c)),4*c]) (w := b+(o+4*l+4*(1*c))) h rfl rfl rfl rfl rfl
          (by rw [a_add]; omega)
        obtain ⟨_,v1,p⟩ := minimum (off := o+4*l+4*(1*c)) H h g (by omega) p rfl rfl
          (here (x := b+(o+4*l+4*(1*c))) (by omega)) rfl
        have p := p.alu (ns := [b+(o+4*l+4*(1*c)),4*c]) (w := b+(o+4*l+4*(2*c))) h rfl rfl rfl rfl rfl
          (by rw [a_add]; omega)
        obtain ⟨_,v2,p⟩ := minimum (off := o+4*l+4*(2*c)) H h g (by omega) p rfl rfl
          (here (x := b+(o+4*l+4*(2*c))) (by omega)) rfl
        have p := p.alu (ns := [b+(o+4*l+4*(2*c)),4*c]) (w := b+(o+4*l+4*(3*c))) h rfl rfl rfl rfl rfl
          (by rw [a_add]; omega)
        obtain ⟨_,v3,p⟩ := minimum (off := o+4*l+4*(3*c)) H h g (by omega) p rfl rfl
          (here (x := b+(o+4*l+4*(3*c))) (by omega)) rfl
        refine ⟨fun | 0 => v0 | 1 => v1 | 2 => v2 | _ => v3,i+30,le_rfl,?_⟩
        rw [ite_eq_left yes]
        exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
      · rw [ite_eq_right (ind_ne.mpr (by omega))] at p
        refine ⟨fun _ => .num 0,i+15,by omega,?_⟩
        rw [ite_eq_right yes]
        exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
    · rw [ite_eq_right (ind_ne.mpr first)] at p
      refine ⟨fun _ => .num 0,i+10,by omega,?_⟩
      rw [ite_eq_right (by omega)]
      exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.AllReduce.Clear
