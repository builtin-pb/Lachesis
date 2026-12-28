import Kernels.FA4Backward.Main.ExchangeWord
import Kernels.FA4Backward.Main.ExchangeVisit

/-! # Which side of the peer transfer touches a given address -/

namespace Lachesis.Backward.Main.Exchange
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {e y o v w a q z : H.E} {i j k n m c d p r : Nat}
  {x : Ev Place} {l : Place}

variable {r' : Record} {st : List (Lachesis.Access Place Nat .unit)}
  {b : Lachesis.Access Place Nat .unit} {z' : Loc}
local notation "I" => ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host

open FA4Causal (spot)
open Load
variable {g s h : Nat} {act : Act} {v' : Val} {rec : Record}

variable {rd rd' o' a' w' : H.E}

theorem copy_fp {rd : H.E}
    (cp : H.X.ev w = .unit o ⟨sharedBytes c p k,.copy rd⟩) :
    H.X.fp w = sharedBytes c p k := by
  rw [fp_unit cp]
  exact Reduction.shared_map S c p k

theorem Move.source (x : Move D H pos t i o rd w a)
    (hi : H.X.In rd (some 1,sm c p)) :
    block t = c ∧ 132096 ≤ p ∧ p < 148480 := by
  obtain ⟨_,ev⟩ := x.rd
  rw [In,Load.source_fp ev] at hi
  obtain ⟨_,_,eq⟩ := mem_sharedBytes.mp hi
  simp [sm_eq] at eq
  exact ⟨eq.1,by omega,by omega⟩

theorem Move.dest (x : Move D H pos t i o rd w a)
    (hi : H.X.In w (some 1,sm c p)) :
    Issuer.other t = c ∧ Compute.landing t ≤ p ∧ p < Compute.landing t+16384 := by
  rw [In,copy_fp x.cp] at hi
  obtain ⟨_,_,eq⟩ := mem_sharedBytes.mp hi
  simp [sm_eq] at eq
  exact ⟨eq.1,by omega,by omega⟩

theorem Move.lane (x : Move D H pos t i o rd w a) : tid t = 256 := by
  have := x.tx
  have := x.role
  unfold warp at *
  omega

theorem Move.meet (x : Move D H pos t i o rd w a) (z : Move D H pos u j o' rd' w' a')
    (hx : H.X.In w (some 1,sm c p)) (hz : H.X.In w' (some 1,sm c p)) : t = u := by
  have same := (x.dest hx).1.trans (z.dest hz).1.symm
  unfold Issuer.other Issuer.rank at same
  exact Setup.thread_ext (x.active.launch.trans z.active.launch.symm) (by omega)
    (x.lane.trans z.lane.symm)

theorem Move.disjoint (x : Move D H pos t i o rd w a) (z : Put D H pos u j g k y)
    (hx : H.X.In w (some 1,sm c p)) (hz : H.X.In y (some 1,sm c p)) : False := by
  obtain ⟨ct,l,r⟩ := x.dest hx
  obtain ⟨cu,lo,hi⟩ := z.span hz
  unfold Issuer.other Issuer.rank at ct
  unfold Compute.landing at l r
  unfold origin at lo hi
  split_ifs at lo hi <;> omega

theorem Writer.unique (x : Writer D H pos i e) (z : Writer D H pos i y)
    (hx : H.X.In e (some 1,sm c p)) (hz : H.X.In y (some 1,sm c p)) : e = y := by
  cases x with
  | put u =>
    cases z with
    | put v => exact u.unique v hx hz
    | peer v => exact (v.disjoint u hz hx).elim
  | peer u =>
    cases z with
    | put v => exact (u.disjoint v hx hz).elim
    | peer v =>
      obtain rfl := u.meet v hx hz
      exact (v.unique u).2

theorem operand_span (read : DerivativeRead D H pos t i h n j e)
    (hi : H.X.In e (some 1,sm c p)) :
    block t+j = c ∧ 181248+16384*h ≤ p ∧ p < 181248+16384*h+16384 := by
  obtain ⟨_,_,_,_,_,_,_,ev⟩ := read.read
  rw [In,fp_unit ev] at hi
  obtain ⟨l,hl,z,hz,b,hb,eq⟩ := mem_sharedFp.mp (unmap hi)
  simp [sm_eq] at eq
  have := read.term
  have := spot_row (r:=128*h+16*n+z) hl hb
  exact ⟨by omega,by omega,by omega⟩

theorem local_side (x : Put D H pos u m g k y) (read : DerivativeRead D H pos t i h n j e)
    (hy : H.X.In y (some 1,sm c p)) (he : H.X.In e (some 1,sm c p)) :
    block u = block t+j ∧ g = h ∧ g = block u%2 := by
  obtain ⟨ct,l,r⟩ := operand_span read he
  obtain ⟨cu,lo,hi⟩ := x.span hy
  unfold origin at lo hi
  split_ifs at lo hi <;> omega

theorem other_side (x : Move D H pos u m o rd w a) (read : DerivativeRead D H pos t i h n j e)
    (hw : H.X.In w (some 1,sm c p)) (he : H.X.In e (some 1,sm c p)) :
    Issuer.other u = block t+j ∧ h = block u%2 := by
  obtain ⟨ct,l,r⟩ := operand_span read he
  obtain ⟨cu,lo,hi⟩ := x.dest hw
  unfold Compute.landing at lo hi
  omega

theorem outgoing (x : Put D H pos u m g k y) (z : Move D H pos t i o rd w a)
    (hy : H.X.In y (some 1,sm c p)) (hr : H.X.In rd (some 1,sm c p)) :
    block u = block t ∧ g ≠ block u%2 := by
  obtain ⟨ct,l,r⟩ := z.source hr
  obtain ⟨cu,lo,hi⟩ := x.span hy
  unfold origin at lo hi
  split_ifs at lo hi <;> omega

theorem apart_copy (x : Move D H pos t i o rd w a) (z : Move D H pos u j o' rd' w' a')
    (hw : H.X.In w (some 1,sm c p)) (hr : H.X.In rd' (some 1,sm c p)) : False := by
  obtain ⟨_,l,_⟩ := x.dest hw
  obtain ⟨_,_,r⟩ := z.source hr
  unfold Compute.landing at l
  omega

end Lachesis.Backward.Main.Exchange
#print axioms Lachesis.Backward.Main.Exchange.Writer.unique
