import Kernels.SpeculativeTree.ChunkInitial
import Kernels.SpeculativeTree.ChunkUntil

/-! # All chunk writes to global memory lie in the sum or valid arrays

No hypothesis about the input vectors or any barrier is used here.
In particular a speculative read cannot cause an out-of-range store to
supply that same read in another thread. -/

namespace Lachesis.SpeculativeTree.Chunk
open Front Exec Raw
variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}

private theorem bounded {H : History S programs n calls} (ht : t.1.val%3 = 1)
    {e : H.E} {i k y r} (he : H.X.ev e = .own t (t,i) k y)
    (hr : (H.runs t)[i]? = some r) : Bounded (calls (t.1.val/3)) t r := by
  obtain ⟨P⟩ := H.of_issued t (fun _ => True)
  have pc := first ht P he (List.getElem?_eq_some_iff.mp hr).1
  have p := vector_start H ht (T:=P.toTrack) P.start (fun _ _ => trivial)
  by_cases hi : i < 28
  · have hcut : i < P.cut := by omega
    rw [← Option.some.inj ((P.agree _ hcut).symm.trans hr)]
    exact (head_clear (p.path.at_step (Nat.zero_le _) hi).2).1.bounded
  have lo : 28 ≤ P.cut := by omega
  obtain ⟨z,run⟩ := issues_at_cut P lo
  have reach : reach t (P.state 28) := by
    left
    rw [p.here.pc]
    split <;> decide
  have kn := (p.keep (location (calls (t.1.val/3)) t)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩).here.kn
  apply suffix H ht reach kn run
  exact List.mem_of_getElem? (i:=i-28) (by rw [List.getElem?_drop,Nat.add_sub_of_le (by omega),hr])

theorem write (H : History S programs n calls) (ht : t.1.val%3 = 1)
    {e : H.E} {q k op ls} (he : H.X.ev e = .own t q k (.acc ⟨ls,op⟩))
    (hw : op.writes) (hg : ∃ l ∈ H.X.fp e, H.X.space l = .global) :
    let x := calls (t.1.val/3)
    ∃ a i, (a = Tensor.sums ∨ a = .valid) ∧ i < x.length a ∧
      ls = arrayBytes (S:=S) S.launches[t.1].ℓ x t a (a.width*i) a.width := by
  obtain ⟨i,j,rfl,hm⟩ := H.own he
  simp only [ownAt,Option.bind_eq_some_iff] at hm
  obtain ⟨r,hr,st,hs,hj⟩ := hm
  rcases bounded ht he hr ⟨ls,op⟩
    (List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩) hw with h|h
  · obtain ⟨l,hl,hg⟩ := hg
    rw [fp_own he] at hl
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hl
    obtain ⟨a,rfl,locality⟩ := h y hy
    rw [H.graph.space] at hg
    exact (locality ((Launches.space_byte t.1 a).symm.trans hg)).elim
  · exact h

#print axioms write
end Lachesis.SpeculativeTree.Chunk
