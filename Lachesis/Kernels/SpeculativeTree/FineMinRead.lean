import Kernels.AllReduce.Ring.Thread
import Kernels.SpeculativeTree.FineValue
import Kernels.SpeculativeTree.FineRecorded
import Kernels.SpeculativeTree.FineReset

/-! # The proposed minimum at the two loads of the index

The first read follows the proposals. The read in the epilogue is
also reached when no chunk crosses. In that case the only write is
the sentinel. Both apply to observations before the full run ends. -/

namespace Lachesis.SpeculativeTree.History
open Front Exec
open FinalShared (dynName)
open CoarseStage (crossing)
open Fine (index)
variable {S : Launches} {n : Nat} {calls : Nat → Batch} {x : Batch}
  {H : History S programs n calls} {t u : S.Thread} {j i c : Nat} {r : H.E}

/-- The writes and earlier barriers of one block that supply its index. -/
structure MinPhases (H : History S programs n calls) (t : S.Thread) (x : Batch)
    (d : S.Thread → Fine.Trace) : Prop where
  prior : ∀ u : S.Thread, u.1 = t.1 → u.2.1.val = t.2.1.val →
    ∀ e i k y, H.X.ev e = .own u (u,i) k y → H.barAt u i →
      (H.barIndex u i = 1 ∨ H.barIndex u i = 8 ∧ ∃ c, crossing x t.2.1.val = some c) →
      (d u).Fits x u ∧
      (∀ j r, j < i → (j,r) ∈ ((d u).plan x u).events → (H.runs u)[j]? = some r) ∧
      (H.barIndex u i = 1 → i = (d u).coarse.second) ∧
      (H.barIndex u i = 8 → ∀ c, crossing x u.2.1.val = some c →
        i = ((d u).detail.beforeMin (Fine.coarsePlan (d u).coarse x u) x u c (d u).y).count +
          Fine.minSteps x u c - 1)
  writes : ∀ w l, H.X.Writes w → ¬H.X.IsInit w → l ∈ FinalShared.bytes t dynName 2048 →
    H.X.In w l → ∃ u : S.Thread, u.1 = t.1 ∧ u.2.1.val = t.2.1.val ∧
      ((u.2.2.val = 0 ∧ H.X.ev w = .own u (u,(d u).coarse.second-4) 0
        (.acc ⟨FinalShared.bytes u dynName 2048,.write .weak x.vocab⟩)) ∨
      (∃ i q v c, crossing x t.2.1.val = some c ∧ H.barIndex u i = 8 ∧
        index x t.2.1.val ≤ q ∧ q < 2^31 ∧
        H.X.ev w = .own u (u,i) 0 (.acc ⟨FinalShared.bytes u dynName 2048,
          .rmw (.strong (.relaxed,.relaxed) .gpu) (.atom (.alu (.min 32 true)) [q] 4) (some .ret) v⟩)))

variable {d : S.Thread → Fine.Trace} (p : H.MinPhases t x d) (ht : t.1.val%3 = 2)
  {y : Val}
  (hr : H.X.ev r = .own t (t,j) 0 (.acc ⟨FinalShared.bytes t dynName 2048,.read .weak .ret y⟩))
  (hi : 1 < H.barIndex t j)
  (hc : ∀ c, crossing x t.2.1.val = some c → 8 < H.barIndex t j)

private theorem final_member (H : History S programs n calls) (ht : t.1.val%3 = 2)
    (u : Nat) (hu : u < 1024) :
    ∃ v : S.Thread, v.1 = t.1 ∧ v.2.1.val = t.2.1.val ∧ v.2.2.val = u := by
  have lt : u < S.launches[t.1].ℓ.nthreads := by
    rw [KLaunch.nthreads,(H.final_shape ht).2.1]
    exact hu
  exact ⟨⟨t.1,t.2.1,⟨u,lt⟩⟩,rfl,rfl,rfl⟩

include p ht hr hc in
theorem MinPhases.sent {c : Nat} (h : crossing x t.2.1.val = some c)
    (v : Nat) (hv : v < 1024) (l : Nat) (hl : l < 4)
    (hchange : Fine.changeAt x t.2.1.val c (Chunk.base c v+l)) :
    ∃ a, H.MinAction t a (Chunk.base c v+l) := by
  obtain ⟨u,hu,hb,hw⟩ := final_member H ht v hv
  obtain ⟨a,arr,ord,_⟩ := H.prior_arrival hr hu hb (hc c h) (by simp [tcgen05,hr])
  obtain ⟨i,_,bar,tag,_,he⟩ := H.bar_arrival t arr
  obtain ⟨_,records,_,phase⟩ := p.prior u hu hb a i 2 _ he bar (.inr ⟨by omega,c,h⟩)
  have h' : crossing x u.2.1.val = some c := by rw [hb,h]
  have ch : Fine.changeAt x u.2.1.val c (Chunk.base c u.2.2.val+l) := by rw [hw,hb];exact hchange
  obtain ⟨e,m⟩ := proposal_written he (phase (tag.symm.trans ord) c h') records h'
    (by omega) hl ch
  refine ⟨e,?_⟩
  simpa only [MinAction,FinalShared.bytes,hu,hb,hw] using m

include p ht hr hi hc in
theorem MinPhases.value (hv : x.vocab ≤ 2097152) : y = .num (index x t.2.1.val) := by
  obtain ⟨u,hk,hb,hu⟩ := final_member H ht 0 (by decide)
  obtain ⟨a,arr,ord,_⟩ := H.prior_arrival hr hk hb hi (by simp [tcgen05,hr])
  obtain ⟨i,_,bar,tag,_,he⟩ := H.bar_arrival t arr
  have phase := tag.symm.trans ord
  obtain ⟨fit,records,at1,_⟩ := p.prior u hk hb a i 2 _ he bar (.inl (by omega))
  have eq := at1 phase
  have lt : (d u).coarse.second-4 < i := by have := fit.coarse.order;omega
  obtain ⟨z,hz⟩ := reset_written he eq hu fit records hv
  have early : H.barIndex u ((d u).coarse.second-4) ≤ 1 := (H.barIndex_mono u lt.le).trans phase.le
  have min : H.Minimum t x z r := by
    refine ⟨⟨u,(u,(d u).coarse.second-4),0,?_⟩,⟨?_,?_,?_⟩,min_before_read hz hr hk hb
      (early.trans_lt hi),?_,?_⟩
    · simpa only [FinalShared.bytes,hk,hb] using hz
    · rw [Reads,acc?,hr];rfl
    · rw [Exec.Writes,acc?,hr];exact Bool.false_ne_true
    · rw [fp_own hr];rfl
    · intro w l hw ni hl hit
      obtain ⟨v,hk',hb',hp|hp⟩ := p.writes w l hw ni hl hit
      · have same : v = u := AllReduce.thread_ext (congrArg Fin.val (hk'.trans hk.symm))
          (hb'.trans hb.symm) (hp.1.trans hu.symm)
        subst v
        exact .inl (reset_unique (records _ _ lt ((d u).reset_mem x hu)) hp.2 hz)
      · obtain ⟨m,q,h,c,hc',hm,hq,hbound,he⟩ := hp
        obtain ⟨act,ca,cr⟩ := min_order hz he hr hk hb hk' hb' (by omega) (by have := hc c hc';omega)
        exact .inr ⟨q,act,hq,hbound,ca,cr⟩
    · intro h
      cases how : crossing x t.2.1.val with
      | none => simp [index,how] at h
      | some c => exact min_won how (p.sent ht hr hc how) h
  have eq := min.value ht hv
  simpa [rv,acc?,Op.rv?,Op.mapR,hr] using eq

end Lachesis.SpeculativeTree.History
