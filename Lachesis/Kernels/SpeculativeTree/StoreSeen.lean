import Kernels.SpeculativeTree.GlobalSafe
import Kernels.SpeculativeTree.StoreList
import Kernels.SpeculativeTree.FineGlobal

/-! # Identify the issuing lane of every global word -/
namespace Lachesis.SpeculativeTree.History
open Front Exec Chunk CoarseStage
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  (H : History S programs n calls) {t : S.Thread} {e : H.E} {a : Tensor} {i : Nat}

set_option maxHeartbeats 650000 in
theorem store_seen (ready : H.Ready) (P : Fine.Plans H) (ok : P.Aligned)
    {q k ls op} (he : H.X.ev e = .own t q k (.acc ⟨ls,op⟩))
    (hw : op.writes) (hg : ∃ l ∈ H.X.fp e, H.X.space l = .global) :
    let x := calls (t.1.val/3)
    ∃ j a i v, H.Stored e t j a i v ∧ i < x.length a ∧
      (t.2.1.val,t.2.2.val) = owner x t.1.val a i ∧
      (∃ y, (H.runs t)[j]? = some ⟨[[y]],[]⟩) ∧
      ∃ b < x.size, Store.mk (t.1.val%3) t.2.1.val t.2.2.val a i v ∈ stores x b := by
  intro x
  have h := H.inputs t.1
  have hv := h.chunks.2.2.2
  have cases : t.1.val%3 = 0 ∨ t.1.val%3 = 1 ∨ t.1.val%3 = 2 := by omega
  rcases cases with ht|ht|ht
  · obtain ⟨hb,j,a,i,v,hw,st⟩ := H.walk_stored ht he hw
    obtain ⟨hi,req⟩ := walk_word h hb hw
    have hu := ((H.thread_lt t).1 ht).2
    have c : t.2.1.val = request t / 32 := by unfold request; omega
    have u : t.2.2.val = request t % 32 := by unfold request; omega
    refine ⟨_,_,_,_,st,hi,?_,st.walk_record ht,_,hb,(mem_stores hv).mpr (.inl ⟨a,i,v,hw,?_⟩)⟩
    · simp only [x,owner,ht,↓reduceIte,req]; exact Prod.ext c u
    · rw [ht]; exact congrArg₂ (fun z y => Store.mk 0 z y a i v) c u
  · obtain ⟨lead,s,hs,st,rec⟩ := Chunk.seen_global (Chunk.ready H.transfers ready _) ht he hw hg
    obtain ⟨bound,hi⟩ := H.chunk_bound ht hs
    obtain ⟨hb,hc,_⟩ := Chunk.bounds H ht
    change t.2.1.val < x.size*x.chunks at bound
    have cta : t.2.1.val = batch x t*x.chunks+chunk x t := by
      unfold batch chunk
      rw [Nat.mul_comm]
      exact (Nat.div_add_mod _ _).symm
    obtain ⟨oi,ov⟩ := plane_value cta hc s
    refine ⟨_,_,_,_,st,hi,?_,rec,_,hb,
      (mem_stores hv).mpr (.inr (.inl ⟨_,hc,s,hs,?_⟩))⟩
    · have mod : outIndex x t s % (x.size*x.chunks) = t.2.1.val := by
        unfold outIndex; split <;> simp [Nat.mod_eq_of_lt bound]
      simp only [owner,ht,show (1:Nat) ≠ 0 by decide,↓reduceIte]; exact Prod.ext mod.symm lead
    · rw [ht,oi,ov]
      exact congrArg₂ (fun z y => Store.mk 1 z y (if s < 2 then .sums else .valid)
        (slot x (batch x t) s (chunk x t)) (plane x (batch x t) s (chunk x t))) cta lead
  · obtain ⟨lead,st,rec⟩ := Fine.seen_global P ok ht he hw hg
    have hb := ((H.thread_lt t).2.2 ht).1
    have stop := (Batch.pathFacts h hb).stop
    refine ⟨_,_,_,_,st,Batch.row_lt hb stop,?_,rec,_,hb,(mem_stores hv).mpr (.inr (.inr ?_))⟩
    · simp [x,owner,ht,lead,row,Batch.row,major stop]
    · rw [ht,lead]

theorem writers (ready : H.Ready) (P : Fine.Plans H) (ok : P.Aligned) : H.Writers := by
  intro t e q k op a i he hi hw
  have width : 0 < a.width := by cases a <;> decide
  have bl : a.width*i+a.width ≤ (calls (t.1.val/3)).bytes a := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
  have hg : ∃ l ∈ H.X.fp e, H.X.space l = .global := by
    have non : (H.X.fp e).length ≠ 0 := by rw [fp_own he]; simpa [Ev.fp,arrayBytes] using width.ne'
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil (H.X.fp e) (fun h => non (by rw [h]; rfl))
    exact ⟨_,hl,H.array_space he bl l hl⟩
  have writes : op.writes := by simpa [Exec.Writes,acc?,he,Warp.writes_mapR] using hw
  obtain ⟨j,b,l,v,st,hl,own,rec,_⟩ := H.store_seen ready P ok he writes hg
  obtain ⟨rfl,rfl⟩ := Stored.index H st he hl hi
  exact ⟨own,j,v,st,rec⟩

end Lachesis.SpeculativeTree.History
