import Kernels.SpeculativeTree.WalkTransfer
import Kernels.SpeculativeTree.ChunkTransfers

/-! # What chunk and final see from the walk, including unchanged draft zeros -/
namespace Lachesis.SpeculativeTree.History
open Front Exec Chunk
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  (H : History S programs n calls) {t : S.Thread} {a : Tensor} {b i m z : Nat}
  {v : Val} {e : H.E}

theorem read_metadata (ht : t.1.val%3 ≠ 0) (hb : b < (calls (t.1.val/3)).size)
    (hi : i < 3) (hm : m = 4 ∨ m = 8) {q k}
    (he : H.X.ev e = .own t q k (.acc ⟨arrayBytes (S:=S) S.launches[t.1].ℓ
      (calls (t.1.val/3)) t .metadata (8*(3*b+i)) m,.read .weak .ret v⟩)) :
    v = .num (metaValue (calls (t.1.val/3)) b i) := by
  have h := H.inputs t.1
  have bound : 3*b+i < (calls (t.1.val/3)).length .metadata := by
    have := h.sizes.2.1; change _ < 3*1024; omega
  apply H.walk_read (i:=3*b+i) ht he bound (by omega) (by change m ≤ 8; omega) (.inl rfl)
    _ hb (fun _ => walk_metadata hi)
  have off := Chunk.off_lt h hb
  have row := (Chunk.row_lt h hb).trans_le h.batch.2
  have dep := (Batch.pathFacts h hb).cap
  have := h.depth.2.1
  unfold metaValue
  split
  · exact off.trans_le (by rcases hm with rfl|rfl <;> decide)
  split <;> rcases hm with rfl|rfl <;> norm_num <;> omega

theorem read_token (ht : t.1.val%3 ≠ 0) (hb : b < (calls (t.1.val/3)).size)
    (hz : z < (calls (t.1.val/3)).vocab) (ha : a = .target ∨ a = .draft) {q k}
    (he : H.X.ev e = .own t q k (.acc ⟨arrayBytes (S:=S) S.launches[t.1].ℓ
      (calls (t.1.val/3)) t a (4*(row (calls (t.1.val/3)) b*(calls (t.1.val/3)).vocab+z))
      4,.read .weak .ret v⟩)) :
    v = .num (token (calls (t.1.val/3)) b a z) := by
  let x := calls (t.1.val/3)
  let p := (path x b).stop
  let i := x.cell b p z
  have hx := H.inputs t.1
  have hp : p < x.nodes := (Batch.pathFacts hx hb).stop
  have hi : i < x.rows*x.vocab := Batch.cell_lt hb hp hz
  have word := H.input_word t.1 .target i (by simp) hi
  have tgt : (x.tree b).prob p z = S.launches[t.1].ℓ.word (x.addr .target i) :=
    hx.target b hb p hp z hz
  rcases ha with rfl|rfl
  · have eq := H.immutable (i:=i) he (Or.inl (by simp [InputView])) hi word.1 word.2
    rw [token,if_pos (by simp)]
    exact eq.trans (congrArg Val.num tgt.symm)
  have bound : i < x.length .draft := hi
  by_cases mark : (p,z) ∈ (path x b).rejected
  · have eq : v = .num ((x.tree b).prob p z) := by
      apply H.walk_read (i:=i) ht he bound (by decide) le_rfl (.inr rfl) _ hb
        (fun y => (walk_draft (p:=p) hx hb hz).trans (and_iff_right mark))
      rw [tgt]
      exact word.2
    rw [eq]
    exact congrArg _ (ite_eq_left (Or.inr mark)).symm
  have zero : v = .num 0 := by
    apply H.load_init (i:=i) he bound (hx.zero i hi) (by decide)
    apply H.read_from_init
    intro f hw ni ov
    obtain ⟨u,_,_,_,_,life,_,own,mem⟩ :=
      H.walk_overlap (i:=i) he bound le_rfl (.inr rfl) hw ni ov
    have same := life.resolve_right (by simp)
    rw [←same] at own mem
    have lhs : x.owner .draft i = b := by
      exact (congrArg (·/x.nodes) (major (b:=x.row b p) hz)).trans (major hp)
    rw [←own,lhs] at mem
    exact (mark ((walk_draft (p:=p) hx hb hz).mp mem).1).elim
  rw [zero]
  exact congrArg _ (ite_eq_right (fun h => mark (h.resolve_left (by simp)))).symm

theorem transfers : Chunk.Transfers H := by
  constructor
  · intro t ht x b e q k i v he hi
    rw [H.read_metadata (b:=b) (i:=i) (by omega) (Chunk.bounds H ht).1 (by omega) (.inl rfl) he]
    interval_cases i <;> rfl
  · intro t ht x b e q k z v a he hz ha
    exact H.read_token (by omega) (Chunk.bounds H ht).1 hz ha he

end Lachesis.SpeculativeTree.History
#print axioms Lachesis.SpeculativeTree.History.transfers
