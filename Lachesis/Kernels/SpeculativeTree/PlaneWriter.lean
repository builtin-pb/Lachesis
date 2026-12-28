import Kernels.SpeculativeTree.WalkReplies
import Kernels.SpeculativeTree.ChunkReady
import Kernels.SpeculativeTree.ChunkGlobal
import Kernels.SpeculativeTree.CoarseStageBits

/-! # The three chunk outputs have a unique producing block and lane -/

namespace Lachesis.SpeculativeTree.History
open Front Exec Chunk CoarseStage
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  (H : History S programs n calls) {t u : S.Thread} {x : Batch} {a : Tensor}
  {b c s i j : Nat} {e f : H.E}

include H in
theorem chunk_lane {k : Nat} (hk : k < n) (hb : b < (calls k).size)
    (hc : c < (calls k).chunks) :
    ∃ t : S.Thread, t.1.val = 3*k+1 ∧ t.2.1.val = b*(calls k).chunks+c ∧ t.2.2.val = 0 := by
  let κ : Fin S.launches.length := ⟨3*k+1,by rw [H.stream.1]; omega⟩
  have g : κ.val%3 = 1 := by dsimp [κ]; omega
  have eq : κ.val/3 = k := by dsimp [κ]; omega
  have hx := H.inputs κ
  rw [eq] at hx
  have hz : b*(calls k).chunks+c < S.launches[κ].ℓ.nctas := by
    change _ < PTX.vol _
    rw [(H.chunk_shape g).1,eq]
    simp only [PTX.vol,Nat.mul_one]
    rw [Nat.mul_comm (calls k).chunks]
    exact (hx.slot_lt hb hc).1
  have hu : 0 < S.launches[κ].ℓ.nthreads := by
    change _ < PTX.vol _
    rw [(H.chunk_shape g).2.1]
    decide
  exact ⟨⟨κ,⟨_,hz⟩,⟨_,hu⟩⟩,rfl,rfl,rfl⟩

include H in
theorem chunk_bound (g : t.1.val%3 = 1) (hs : s < 3) :
    let x := calls (t.1.val/3)
    t.2.1.val < x.size*x.chunks ∧
    outIndex x t s < x.length (if s < 2 then .sums else .valid) := by
  intro x
  have h := H.inputs t.1
  have bound : t.2.1.val < x.size*x.chunks := by
    rw [Nat.mul_comm]
    exact ((H.thread_lt t).2.1 g).1
  have hm : x.size*x.chunks ≤ 1024*512 := Nat.mul_le_mul h.sizes.2.1 h.width.2.2
  refine ⟨bound,?_⟩
  interval_cases s <;> simp [outIndex,Batch.length] <;> omega

theorem plane_value (ht : t.2.1.val = b*x.chunks+c) (hc : c < x.chunks) (s : Nat) :
    outIndex x t s = slot x b s c ∧ outValue x t s = plane x b s c := by
  have small : (b*x.chunks+c)%x.chunks = c := by
    rw [Nat.mul_comm b,Nat.mul_add_mod,Nat.mod_eq_of_lt hc]
  simp only [outIndex,slot,outValue,plane,batch,chunk,ht,small,major hc,and_self]

theorem plane_bound {k : KLaunch} (h : x.Inputs k) (hb : b < x.size)
    (hc : c < x.chunks) (hs : s < 3) :
    slot x b s c < x.length (if s < 2 then .sums else .valid) := by
  obtain ⟨_,_⟩ := h.slot_lt hb hc
  interval_cases s <;> simp [slot,Batch.length] <;> omega

private theorem plane_unique {d : Nat} (ht : t.2.1.val < x.size*x.chunks)
    (hb : b*x.chunks+c < x.size*x.chunks) (hs : s < 3) (hd : d < 3)
    (ha : (if d < 2 then Tensor.sums else .valid) = (if s < 2 then Tensor.sums else .valid))
    (hi : outIndex x t d = slot x b s c) : d = s ∧ t.2.1.val = b*x.chunks+c := by
  interval_cases s <;> interval_cases d <;> simp [outIndex,slot] at ha hi ⊢ <;> omega

theorem plane_seen (ready : H.Ready) (ht : t.1.val%3 = 1)
    (hb : b < (calls (t.1.val/3)).size)
    (hc : c < (calls (t.1.val/3)).chunks)
    (hs : s < 3)
    {q k} {op : Op Empty .thread} (hw : op.writes) (hg : ∃ l ∈ H.X.fp e, H.X.space l = .global)
    (he : H.X.ev e = .own t q k (.acc ⟨arrayBytes (S:=S) S.launches[t.1].ℓ
      (calls (t.1.val/3)) t (if s < 2 then .sums else .valid)
      (4 * slot (calls (t.1.val/3)) b s c) 4,op⟩)) :
    let x := calls (t.1.val/3)
    t.2.2.val = 0 ∧ t.2.1.val = b*x.chunks+c ∧
    H.Stored e t (outputAt x t s) (if s < 2 then .sums else .valid)
      (slot x b s c) (plane x b s c) ∧
      ∃ y, (H.runs t)[outputAt x t s]? = some ⟨[[y]],[]⟩ := by
  intro x
  obtain ⟨hz,d,hd,put,rec⟩ := seen_global (Chunk.ready H.transfers ready _) ht he hw hg
  have bnd := H.chunk_bound ht hd
  have h := H.inputs t.1
  have eq : (if s < 2 then Tensor.sums else .valid).width = 4 := by split <;> rfl
  obtain ⟨ha,hi⟩ := Stored.index H put (q:=q) (k:=k) (op:=op) (by rw [eq]; exact he)
    bnd.2 (plane_bound h hb hc hs)
  obtain ⟨rfl,cta⟩ := plane_unique bnd.1 (h.slot_lt hb hc).1 hs hd ha hi
  rw [hi,(plane_value cta hc d).2] at put
  exact ⟨hz,cta,put,rec⟩

end Lachesis.SpeculativeTree.History
