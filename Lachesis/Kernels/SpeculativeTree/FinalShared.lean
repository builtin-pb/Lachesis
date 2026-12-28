import Kernels.SpeculativeTree.ChunkTrace

/-! # The static scalar, static plane and dynamic shared objects in final -/

namespace Lachesis.SpeculativeTree.FinalShared
open Front Flow AllReduce

private def stem := "_ZZN6sglang25multi_cta_verify_sampling20pv_tree_final_kernelILj4ELb1EfiEEvPT2_PKT1_S6_S6_PKlPKfPKijjjjjE"
def scalarName : Nat → String
  | 0 => stem ++ "3s_u"
  | 1 => stem ++ "11s_aggregate"
  | _ => stem ++ "7s_chunk"
def planeName : Nat → String
  | 0 => stem ++ "9relu_sums"
  | 1 => stem ++ "16thresholded_sums"
  | _ => stem ++ "9max_valid"
def dynName := "_ZN6sglang25multi_cta_verify_sampling10smem_finalE"

variable {S : Launches}
def bytes (t : S.Thread) (name : String) (o : Nat) :=
  sharedBytes t.1.val t.2.1.val name o 4

def read (t : S.Thread) (name : String) (o : Nat) (y : Val) : Record :=
  ⟨[[.acc ⟨bytes t name o,.read .weak .ret y⟩]],[]⟩

def write (t : S.Thread) (name : String) (o v : Nat) : Record :=
  ⟨[[.acc ⟨bytes t name o,.write .weak v⟩]],[]⟩

end Lachesis.SpeculativeTree.FinalShared
