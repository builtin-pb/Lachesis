import Kernels.MoeDispatch.Send.Layout

/-! # Partition by workspace byte

The partition does not depend on the current call. A change of stride
can move the payload boundaries, but no payload can ever reach a map
or a return row. -/

namespace Lachesis.Dispatch
open Front

inductive Area where
  | clock | done | sent | count | dispatch | maps | payload | combine | returns
  | tensor (p : Nat)
  deriving DecidableEq

namespace Area
variable {c m x b r s p y : Nat}

def atByte (c m b : Nat) :=
  if 8 ≤ m then tensor ((m-8)%7)
  else if b < 4 then clock
  else if b < 8 then done
  else if b < 40 then sent
  else if b < 128 then count
  else if b < At.ranks then dispatch
  else if b < At.payload c then maps
  else if b < At.array c c 4 then payload
  else if b < At.contributions c then combine
  else returns

theorem private_at (j r b : Nat) (hp : p < 7) : atByte c (localMem j r p) b = tensor p := by
  unfold atByte localMem
  rw [ite_eq_left (by omega)]; congr 1; omega

theorem private_eq {a d j k : Nat} (hr : r < 8) (hs : s < 8) (ha : a < 7) (hd : d < 7)
    (he : localMem j r a = localMem k s d) : j=k ∧ r=s ∧ a=d := by
  unfold localMem at he
  omega

theorem at_clock (hm : m < 8) (hb : b < 4) : atByte c m b = clock := by
  simp [atByte,hm.not_ge,hb]

theorem at_done (hm : m < 8) (hb : b < 4) : atByte c m (At.done+b) = done := by
  unfold atByte At.done
  split_ifs <;> first | rfl | omega

theorem at_sent (hm : m < 8) (hr : r < 8) (hb : b < 4) : atByte c m (At.sent r+b) = sent := by
  unfold atByte At.sent
  split_ifs <;> first | rfl | omega

theorem at_count (hm : m < 8) (hr : r < 8) (hb : b < 4) :
    atByte c m (At.received x r+b) = count := by
  unfold atByte At.received
  split_ifs <;> first | rfl | omega

theorem at_dispatch (hm : m < 8) (hr : r < 8) (hb : b < 4) :
    atByte c m (At.dispatch r+b) = dispatch := by
  unfold atByte At.dispatch At.ranks
  split_ifs <;> first | rfl | omega

theorem at_maps (hm : m < 8) (lo : At.ranks ≤ b) (hi : b < At.payload c) :
    atByte c m b = maps := by
  unfold atByte
  unfold At.ranks at *
  split_ifs <;> first | rfl | omega

theorem at_payload (hm : m < 8) (lo : At.payload c ≤ b) (hi : b < At.array c c 4) :
    atByte c m b = payload := by
  have a := At.ranks_le c
  have d := At.indices_le c
  unfold atByte
  unfold At.ranks at *
  split_ifs <;> first | rfl | omega

theorem at_combine (hm : m < 8) (hr : r < 8) (hb : b < 4) :
    atByte c m (At.combine c r+b) = combine := by
  have a := At.ranks_le c
  have d := At.indices_le c
  have h := At.combine_le c
  have := At.payload_le c c 4
  unfold atByte
  unfold At.combine At.ranks at *
  split_ifs <;> first | rfl | omega

theorem at_returns (hm : m < 8) (lo : At.contributions c ≤ b) : atByte c m b = returns := by
  have a := At.ranks_le c
  have d := At.indices_le c
  have h := At.combine_le c
  have := At.payload_le c c 4
  unfold atByte
  unfold At.combine At.ranks at *
  split_ifs <;> first | rfl | omega

theorem at_map (hm : m < 8) (off : x=At.ranks ∨ x=At.indices c)
    (hx : y < c) (hr : r < 8) (hb : b < 4) : atByte c m (x+(32*y+4*r)+b) = maps := by
  have a := At.ranks_le c
  have d := At.indices_le c
  apply at_maps hm <;> omega

theorem at_array (hm : m < 8) (hs : s ≤ c) (hp : p < 4)
    (lo : At.array c s p ≤ b) (hi : b < At.array c s (p+1)) : atByte c m b = payload := by
  apply at_payload hm ((At.payload_le c s p).trans lo)
  have h : At.array c s (p+1) ≤ At.array c s 4 := At.array_le hp le_rfl
  rw [At.payload_end] at h ⊢
  omega

end Area
end Lachesis.Dispatch
#print axioms Lachesis.Dispatch.Area.at_array
