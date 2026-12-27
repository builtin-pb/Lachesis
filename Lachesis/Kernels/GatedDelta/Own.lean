import Kernels.GatedDelta.State

/-! # Which bytes of shared memory a thread's own line reaches

The threads that invert and those that keep the state reach the inverses, the weights, the values and the output by
loads and stores of their own and by `ldmatrix` and `stmatrix`, whose rows other lanes name. The bodies say where; here
they are asked line by line. -/

namespace Lachesis.GatedDelta

/-- The operation of the line `pc`. -/
def Code.at_ (pc : Nat) : List Code → Option Op
  | [] => none
  | .op q o :: as => bif Nat.beq q pc then some o else at_ pc as
  | .run .. :: as => at_ pc as

namespace Own

/-- What thread `p` of the block does with these buffers in its body from chunk `n` on. -/
def code (p n : Nat) : List Code :=
  if p < 128 then Inverse.part2 p 0 n ++ Inverse.kept p 0 n ++ Inverse.weighed p 0 n
  else State.values (p-128) 0 n ++ State.stored (p-128) 0 n

def op (p n pc : Nat) : Option Op := Code.at_ pc (code p n)

/-- The offset that thread `p` names. -/
def addr (p n pc : Nat) : Nat := match op p n pc with
  | some (.ld _ o _) | some (.st _ o _) | some (.ldm _ o _) | some (.stm _ o _) => o
  | _ => 0

/-- The row's lane and the byte in the row of each of the elements that lane `l` moves. -/
def rows (l : Fin 32) (tr : Bool) (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun m => (List.range 2).map fun h => matrixCoord l 2 tr m h

/-- The runs of bytes, each with its length. -/
def spans (p n pc : Nat) : List (Nat × Nat) := match op p n pc with
  | some (.ld w _ rs) | some (.st w _ rs) => (List.range rs.length).map fun i => (addr p n pc + i*w, w)
  | some (.ldm tr _ rs) | some (.stm tr _ rs) => (rows (Fin.ofNat 32 p) tr rs.length).map fun r => (addr (32*(p/32) + r.1) n pc + r.2, 2)
  | _ => []

end Own
end Lachesis.GatedDelta
