import Kernels.FA4Backward.Main.ComputeValue

/-! # The written halves in tensor and shared memory

Each tensor store carries sixteen pairs. Each shared spill carries
the same sixteen dS pairs in four vectors. The rank chooses which
half stays local and which goes to the copy source. Both truncations
to a 32-bit store preserve both bf16 halves. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script
open FA4Causal (spot)
open FA4Causal.V (halfOf)

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

variable {S : Launches} {t : S.Thread} {j k : Nat}

theorem Transfer.packedWords (r : Transfer) :
    outValues 1855 r.scores.p.y = (List.range 16).map (r.pWords 0) ∧
    outValues 2031 r.scores.p.z = (List.range 16).map (r.pWords 1) ∧
    products 2187 r.lo.a.s = (List.range 16).map (r.dWords 0) ∧
    products 2359 r.hi.a.s = (List.range 16).map (r.dWords 1) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem Transfer.exchange (r : Transfer) (t : S.Thread) :
    other t r.lo.a.s r.hi.a.s = r.dWords (1-block t%2) := by
  rcases (show block t%2 = 0 ∨ block t%2 = 1 by omega) with h|h <;> rw [other,h] <;> rfl

theorem stored_half (p : Nat → Nat) (j : Nat) :
    bits (p (j/2) % 2^32) (16*(j%2)) 16 = halfOf p j := by
  unfold halfOf bits
  rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with h|h <;> rw [h] <;> omega

theorem tensor_word (t : S.Thread) (m pc c : Nat) (u : Told) (p : Nat → Nat) (hk : k < 16) :
    ((Reduce.tcWrite t m pc c u ((List.range 16).map p)).unit[0]?).bind (·[k]?) =
      some ⟨[(some 1,.cell (block t) (tid t%128) (c+k))],.write .weak (p k % 2^32)⟩ := by
  rw [show tid t%128 = 32*(warp t%4)+lane t by unfold warp lane; omega]
  interval_cases k <;> rfl

private theorem vector_word (t : S.Thread) (o a : Nat) (p : Nat → Nat) (hk : k < 4) :
    ((Reduce.spill t o (pieceWords p a)).own[0]?).bind (·[k]?) =
      some (.acc ⟨sharedBytes (block t) (o+k*4) 4,.write .weak (p (4*a+k) % 2^32)⟩) := by
  interval_cases k <;> rfl

/-- Byte `y` in a stored bf16 derivative, in the swizzle used by
the shared A operand of dQ. The base is 181248 or 197632 locally,
132096 before the exchange. -/
theorem shared_word (t : S.Thread) (o : Nat) (p : Nat → Nat) (hj : j < 32) :
    let x := offset t o (j/8) + (j/2%4)*4
    (((stores t o p)[j/8]?).bind (fun a => a.own[0]?)).bind (·[j/2%4]?) =
      some (.acc ⟨sharedBytes (block t) x 4,.write .weak (p (j/2) % 2^32)⟩) ∧
    ∀ y < 2, x + 2*(j%2)+y =
      o + spot (tid t%128) (32*Final.group t+j) y := by
  intro x
  constructor
  · rw [stores,List.getElem?_map,List.getElem?_range (by omega : j/8 < 4),
        Option.map_some,Option.bind_some]
    have key := vector_word t (offset t o (j/8)) (j/8) p (k:=j/2%4) (by omega)
    rw [show 4*(j/8)+j/2%4 = j/2 by omega] at key
    exact key
  intro y hy
  have atByte := piece t o (j:=j/8) (r:=j%8) (by omega) (by omega) hy
  rw [show 32*Final.group t+8*(j/8)+j%8 = 32*Final.group t+j by omega] at atByte
  unfold x
  omega

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.tensor_word
#print axioms Lachesis.Backward.Main.Compute.shared_word
