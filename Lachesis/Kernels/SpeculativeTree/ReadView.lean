import Kernels.SpeculativeTree.PlaneWriter
import Kernels.SpeculativeTree.ReadKind
import Kernels.SpeculativeTree.ChunkExit

/-! # Every global read names either an initialized view or a scratch word -/

namespace Lachesis.SpeculativeTree.History
open Front Exec Chunk CoarseStage
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  (H : History S programs n calls) {t : S.Thread} {x : Batch}
  {b c i j z : Nat} {e : H.E} {v : Val} {a : Tensor}

inductive ReadView (x : Batch) (t : S.Thread) : List Location → Prop
  | input {a : Tensor} {i z : Nat} (hi : i < x.length a)
      (hv : S.launches[t.1].ℓ.Holds (x.addr a i) a.width z)
      (sep : ¬CanWrite t.1.val a) :
      ReadView x t (arrayBytes (S:=S) S.launches[t.1].ℓ x t a (a.width*i) a.width)
  | metadata {b j m : Nat} (ht : t.1.val%3 ≠ 0) (hb : b < x.size) (hj : j < 3)
      (hm : m = 4 ∨ m = 8) :
      ReadView x t (arrayBytes (S:=S) S.launches[t.1].ℓ x t .metadata (8*(3*b+j)) m)
  | plane {b c s : Nat} (ht : t.1.val%3 = 2) (hb : b < x.size) (hc : c < x.chunks)
      (hs : s < 3) :
      ReadView x t (arrayBytes (S:=S) S.launches[t.1].ℓ x t (if s < 2 then .sums else .valid)
        (4*slot x b s c) 4)

include H in
theorem token_view (ht : t.1.val%3 ≠ 0) (hb : b < (calls (t.1.val/3)).size)
    (hz : z < (calls (t.1.val/3)).vocab) (ha : a = .target ∨ a = .draft) :
    let x := calls (t.1.val/3)
    ReadView x t (arrayBytes (S:=S) S.launches[t.1].ℓ x t a (4*(row x b*x.vocab+z)) 4) := by
  intro x
  let i := x.cell b (path x b).stop z
  have inside : i < x.rows*x.vocab := Batch.cell_lt hb (Batch.pathFacts (H.inputs t.1) hb).stop hz
  rcases ha with rfl|rfl
  · exact .input (a:=.target) (i:=i) inside
      (H.input_word t.1 .target i (by simp) inside).1 (by simp [CanWrite])
  · exact .input (a:=.draft) (i:=i) inside
      ((H.inputs t.1).zero _ inside) (by simp [CanWrite,ht])

end Lachesis.SpeculativeTree.History
