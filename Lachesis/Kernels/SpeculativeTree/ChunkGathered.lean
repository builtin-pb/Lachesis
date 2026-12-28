import Kernels.SpeculativeTree.ChunkSharedSafety
import Kernels.SpeculativeTree.ChunkMatched

/-! # A gather reads the subtotal from the current plane

A different write to the same word is either superseded by the
selected store or ordered after the load by the clearing barrier. -/
namespace Lachesis.SpeculativeTree.Chunk
open Front Exec
open AllReduce (sharedBytes)
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread} {s g w j k : Nat} {e : H.E}

theorem Get.value (ok : Through H t.1.val) (y : Get H e t s g w) :
    H.X.rv e = .num ((blockTrace H t y.grid (32*w)).subtotal s % 2^32) := by
  obtain ⟨b,p,same,val⟩ := y.source ok
  obtain ⟨_,hb⟩ := p.ev
  have rd : H.X.Reads e := by
    obtain ⟨_,he⟩ := y.ev
    simp [Reads,acc?,he,Op.reads]
  have wr : H.X.Writes b := by unfold Exec.Writes Exec.acc?; rw [hb]; rfl
  have cover (l) (hl : H.X.In e l) : H.X.In b l := by rw [In,same]; exact hl
  have cause : H.X.Cause b e := by
    have h : H.X.In e (some t.1.val,.byte name (some (t.2.1.val,none)) (32+4*w+0)) := by
      rw [In,y.fp]; exact sharedBytes.mem.mpr ⟨0,by decide,rfl⟩
    exact (p.order (t:=member t (32*w)) ok y ⟨_,cover _ h,h⟩).1 le_rfl
  have ne : b ≠ e := by intro h; exact y.not_write (h ▸ wr)
  have src := H.read_from_noninit wr (not_init_own hb) ne cause cover
  refine Eq.trans (H.ok.rv_eq rd ?_ same (.inr ⟨_,8,val,?_,?_⟩)) val
  · have rf := src (by
      rintro f wf nf diff ⟨l,hl,hf⟩
      have h : l ∈ smem t w := by rw [←y.fp]; exact hl
      obtain ⟨i,_,rfl⟩ := sharedBytes.mem.mp h
      obtain ⟨u,m,hu,q⟩ := put_of ok y.grid nf wf hf
      have ok' : Through H u.1.val := by rw [hu]; exact ok
      rcases lt_trichotomy m s with h|rfl|h
      · exact .inl (q.before ok' p ⟨_,hf,cover _ hl⟩ h)
      · exact (diff (q.unique ok' p ⟨_,hf,cover _ hl⟩)).elim
      · exact .inr ((q.order ok' y ⟨_,hf,hl⟩).2 h))
    intro l hl
    obtain ⟨f,h⟩ := H.ok.wf.rf_total _ _ rd hl
    rw [←rf _ _ h]
    exact h
  · intro l hl
    rw [y.fp] at hl
    obtain ⟨i,_,rfl⟩ := sharedBytes.mem.mp hl
    rw [H.graph.space]
    simp only [Launches.prog,Option.bind_some,List.getElem?_eq_getElem t.1.isLt,Option.elim_some]
    rfl
  · rw [y.fp]
    exact Nat.mod_lt _ (by decide : 0 < 2^32)

theorem fetched_hit (u : Told) (hj : j < width g) :
    ((fetched (S:=S) t g u).own[0]?).bind (·[j]?) =
      some (.acc ⟨smem t (firstWord g+j),.read .weak .ret (u.own j)⟩) := by
  simp only [fetched,readVec,List.getElem?_cons_zero,Option.bind_some,List.getElem?_map,
    List.getElem?_zipIdx,AllReduce.sharedVec,List.getElem?_range hj,Option.map_some,
    Nat.zero_add,smem]
  rw [show 32+4*firstWord g+j*4 = 32+4*(firstWord g+j) by omega]

theorem before_output (x : Batch) (t : S.Thread) (ht : t.2.2.val = 0)
    (hs : s < 3) (hg : g < 9) {a : Nat} (ha : a < 3) :
    readAt x t s g < outputAt x t a := by
  have h : g + firstWord g ≤ 36 := by interval_cases g <;> decide
  interval_cases s <;> interval_cases a <;>
    simp [readAt,readStart,outputAt,at274,at231,at222,at179,at150,at107,readerCost,ht] <;> omega

theorem gathered (ok : Through H t.1.val) (ht : t.1.val%3 = 1)
    (hz : t.2.2.val = 0)
    {a : Nat} (ha : a < 3) {y}
    (he : H.X.ev e = .own t (t,outputAt (calls (t.1.val/3)) t a) k y)
    (cut : outputAt (calls (t.1.val/3)) t a < (view H t ht).lane.cut) :
    Shared (blockTrace H t ht) := by
  intro s hs w lo hi
  let x := calls (t.1.val/3)
  let Q := view H t ht
  let g := group w
  let j := w-firstWord g
  obtain ⟨hg,hf,hj⟩ := read_slot w lo hi
  have early := before_output x t hz hs hg ha
  have at_ := Q.walk.path.record (Trace.mem_events.mpr
    (.inr (.inr (.inr (.inr (.inr (.inl ⟨hz,s,hs,g,hg,rfl,rfl⟩)))))))
  let v := ((Q.d.collect s).read g).own j
  have hit : ownAt H.runs t (readAt x t s g) 0 j =
      some (.acc ⟨smem t w,.read .weak .ret v⟩) := by
    rw [ownAt,Q.lane.agree _ (early.trans cut),at_.2.2]
    have h := fetched_hit (t:=t) ((Q.d.collect s).read g) hj
    rw [Nat.add_sub_of_le hf] at h
    exact h
  obtain ⟨f,hf⟩ := H.earlier he (.inl early) hit
  have data : Get H f t s g w := ⟨ht,hz,hs,hg,hi,_,hf⟩
  have hv := data.value ok
  rw [rv,acc?,hf] at hv
  rw [block_zero H ht hz]
  exact hv

theorem output_correct (ok : Through H t.1.val) (ht : t.1.val%3 = 1)
    (hz : t.2.2.val = 0) (hs : s < 3) {y}
    (he : H.X.ev e = .own t (t,outputAt (calls (t.1.val/3)) t s) k y)
    (cut : outputAt (calls (t.1.val/3)) t s < (view H t ht).lane.cut)
    (tb : H.X.tcgen05 e = false) :
    let x := calls (t.1.val/3)
    Correct (view H t ht).d x (batch x t) (chunk x t) := by
  let x := calls (t.1.val/3)
  have high : 4 < H.barIndex t (outputAt x t s) := by
    rw [(view H t ht).phase cut.le,output_phase x t hs]; decide
  have hm := matched ok ht he high tb
  have hg := gathered ok ht hz hs he cut
  intro z
  rw [← block_zero H ht hz]
  apply Trace.correct _ hm hg (bounds (t:=t) H ht).2.1 (H.inputs t.1).chunks.2.1
  intro u hu
  have hf := (view H (member t u) ht).fits
  dsimp only at hf
  rw [member_val H ht hu] at hf
  exact hf

end Lachesis.SpeculativeTree.Chunk
#print axioms Lachesis.SpeculativeTree.Chunk.output_correct
