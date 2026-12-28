import Kernels.MoeDispatch.Combine.StaticShort

/-! # Projection through the sums and shuffles

For an arbitrary count the PTX can split a warp into groups of one,
two or four lanes and reduce within a group. All three layouts use
the same invariant. At each turn, the vector is before 896 iff the
first vector in that warp is. -/

namespace Lachesis.Dispatch.Combine.Static
open Front Flow

def Steps (d : Nat) : Prop := d = 64 ∨ d = 128 ∨ d = 256

def base (d a : Nat) := a / (d/8) * (d/8)

def longRegs (y d z a : Nat) : Regs :=
  [(11,14336),(82,y),(166,z),(170,16*base d a),(189,16*a),(190,16*d),(191,16*d)]

variable {S : Launches} {t : S.Thread} {good : Record → Prop}
    {T : Track (S.prog.env t) good} {i k c r a d z : Nat} {C : Calls}

set_option maxRecDepth 9000
set_option maxHeartbeats 2000000

private theorem across : check 224 549 [199,11,82,166,170,189,190,191] := by decide +kernel

private theorem conditional (H : History S C)
    (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (hc : t.1.val/8%6 = 5) (hr : t.1.val%8 = r) (hj : t.1.val/48 = c)
    (hx : t.2.1.val < C.rows c r) (ha : a < 896)
    (p : Trace (t:=t) T i k 549 ((199,16*a)::longRegs (output C c r t.2.1.val) d z a)) :
    ∃ l, Trace (t:=t) T i l 560 (longRegs (output C c r t.2.1.val) d z a) := by
  let y := output C c r t.2.1.val
  let w := AluOp.apply (.setp .ne 32 true) [z,0]
  let guardValue := AluOp.apply (.or 1) [w,0]
  have q := p.walk.alu (ns:=[16*a,14336]) (w:=0) h rfl rfl rfl rfl rfl
    (by rw [a_ges,toInt_small (by decide),toInt_small (by omega)]; exact ind_zero (by omega))
  have q := q.alu (ns:=[z,0]) (w:=w) h rfl rfl rfl rfl rfl rfl
  have q := q.alu (ns:=[w,0]) (w:=guardValue) h rfl rfl rfl rfl rfl rfl
  have q := q.branch (w:=guardValue) h rfl rfl rfl
  by_cases skip : guardValue = 0
  · rw [ite_eq_left skip] at q
    obtain ⟨hy,mem⟩ := write_address H t hc hr hj hx ha
    have q := q.alu (ns:=[16*a]) (w:=16*a) h rfl rfl rfl rfl rfl (by rw [a_cvt]; omega)
    have q := q.alu (ns:=[y,16*a]) (w:=y+16*a) h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt hy)
    have p := (p.silent q).keep ((541,y+16*a)::longRegs y d z a)
      (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
    have hs : check 555 559 [541,11,82,166,170,189,190,191] := by decide +kernel
    obtain ⟨k,_,p⟩ := p.region h (by decide : 555 ≤ 559) hs
    have p := p.store h rfl rfl
      (show some (ofInt 64 (↑(y+16*a)+0)) = some (y+16*a) from
        congrArg some (ofInt_add (by omega) hy)) mem
    exact ⟨_,p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩
  rw [ite_eq_right skip] at q
  exact ⟨_,(p.silent q).keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩

private theorem advance (H : History S C)
    (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (hc : t.1.val/8%6 = 5) (hr : t.1.val%8 = r) (hj : t.1.val/48 = c)
    (hx : t.2.1.val < C.rows c r) (hd : Steps d) (ha : a < 896)
    (p : Trace (t:=t) T i k 222 (longRegs (output C c r t.2.1.val) d z a)) :
    ∃ l, Trace (t:=t) T i l (if a+d < 896 then 222 else 564)
      (longRegs (output C c r t.2.1.val) d z (a+d)) := by
  have hs : check 222 223 [11,82,166,170,189,190,191] := by decide +kernel
  obtain ⟨k,_,p⟩ := p.region h (by decide : 222 ≤ 223) hs
  have q := p.walk.alu (ns:=[16*a]) (w:=16*a) h rfl rfl rfl rfl rfl (by rw [a_cvt]; omega)
  obtain ⟨k,_,p⟩ := (p.silent q).region h (by decide : 224 ≤ 549) across
  obtain ⟨k,p⟩ := conditional H h hc hr hj hx ha p
  have bound : d ≤ 256 := by unfold Steps at hd; omega
  have q := p.walk.alu (ns:=[16*base d a,16*d]) (w:=16*base d (a+d)) h rfl rfl rfl rfl rfl
    (by rw [a_add]; rcases hd with rfl|rfl|rfl <;> unfold base <;> omega)
  have q := q.alu (ns:=[16*a,16*d]) (w:=16*(a+d)) h rfl rfl rfl rfl rfl (by rw [a_add]; omega)
  have q := q.alu (ns:=[16*base d (a+d),14336]) (w:=ind (a+d < 896)) h rfl rfl rfl rfl rfl
    (by
      have small : 16*base d (a+d) < 2^31 := by
        rcases hd with rfl|rfl|rfl <;> unfold base <;> omega
      rw [a_lts,toInt_small small,toInt_small (by decide)]
      rcases hd with rfl|rfl|rfl <;> unfold base ind <;> split_ifs <;> omega)
  have q := q.branch (w:=ind (a+d < 896)) h rfl rfl rfl
  rw [show (if ind (a+d < 896) = 0 then 563+1 else 222) =
    (if a+d < 896 then 222 else 564) by simp [ind_eq]; split_ifs <;> omega] at q
  exact ⟨_,(p.silent q).keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩

theorem long (H : History S C)
    (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (hc : t.1.val/8%6 = 5) (hr : t.1.val%8 = r) (hj : t.1.val/48 = c)
    (hx : t.2.1.val < C.rows c r) (hd : Steps d) (ha : a < 896)
    (p : Trace (t:=t) T i k 222 (longRegs (output C c r t.2.1.val) d z a)) :
    End (t:=t) T i := by
  induction depth : 896-a using Nat.strong_induction_on generalizing a k with
  | ind n ih =>
    obtain ⟨k,q⟩ := advance H h hc hr hj hx hd ha p
    by_cases lt : a+d < 896
    · rw [ite_eq_left lt] at q
      have positive : 0 < d := by unfold Steps at hd; omega
      exact ih (896-(a+d)) (by omega) lt q rfl
    rw [ite_eq_right lt] at q
    exact jump_exit h q rfl rfl

end Lachesis.Dispatch.Combine.Static
