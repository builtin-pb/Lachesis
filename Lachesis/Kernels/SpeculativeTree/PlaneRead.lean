import Kernels.SpeculativeTree.PlaneWriter
import Kernels.SpeculativeTree.FinePhaseTransfers

/-! # Each copied value comes from the current request's chunk, even on reuse of scratch -/
namespace Lachesis.SpeculativeTree.History
open Front Exec Chunk CoarseStage
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  (H : History S programs n calls) {t u : S.Thread}
  {b c s i j : Nat} {e f : H.E} {v : Val}

private theorem plane_width (s : Nat) :
    (if s < 2 then Tensor.sums else .valid).width = 4 := by split <;> rfl

set_option maxHeartbeats 550000 in
theorem plane_read (ready : H.Ready) (ht : t.1.val%3 = 2)
    (hb : b < (calls (t.1.val/3)).size)
    (hc : c < (calls (t.1.val/3)).chunks)
    (hs : s < 3)
    {q k} (he : H.X.ev e = .own t q k (.acc ⟨arrayBytes (S:=S) S.launches[t.1].ℓ
      (calls (t.1.val/3)) t (if s < 2 then .sums else .valid)
      (4 * slot (calls (t.1.val/3)) b s c) 4,.read .weak .ret v⟩)) :
    v = .num (plane (calls (t.1.val/3)) b s c) := by
  let x := calls (t.1.val/3)
  let a : Tensor := if s < 2 then .sums else .valid
  let i := slot x b s c
  have hw : a.width = 4 := plane_width s
  have h := H.inputs t.1
  have bound : i < x.length a := plane_bound h hb hc hs
  have bl : 4*i+4 ≤ x.bytes a := by
    rw [←Nat.mul_succ,Batch.bytes,hw]; exact Nat.mul_le_mul_left _ bound
  have hz : plane x b s c < 256^4 := plane_lt h.chunks.2.2.2 b s hs c
  obtain ⟨u,g,cta,lane⟩ := H.chunk_lane (H.stream.index t.1.isLt) hb hc
  have same : t.1.val/3 = u.1.val/3 := by omega
  have early : u.1.val < t.1.val := by omega
  have gu : u.1.val%3 = 1 := by omega
  have past := past_array (H:=H) (by omega) he (by omega : 4*i < x.bytes a) (by decide)
  obtain ⟨_,_,d,ex⟩ := H.grid_exit early he (by simp) (fun _ => past)
  obtain ⟨w,put⟩ := issued_global (Chunk.ready H.transfers ready _) gu lane ex s hs
  obtain ⟨oi,ov⟩ := plane_value cta hc s
  rw [←same,oi,ov] at put
  have eh : H.X.ev e = .own t q k (.acc ⟨arrayBytes (S:=S) S.launches[t.1].ℓ
      x t a (a.width*i) 4,.read .weak .ret v⟩) := by rw [hw]; exact he
  apply transfer eh bound (by decide) hw.ge hz early same (w:=w)
  · refine ⟨⟨_,put⟩,?_⟩
    intro f j hf ne
    have bu : i < (calls (u.1.val/3)).length a := by rw [←same]; exact bound
    have gl : ∃ l ∈ H.X.fp f, H.X.space l = .global := by
      have bd : a.width*i+a.width ≤ (calls (u.1.val/3)).bytes a := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ bu
      have hit : ∃ l, l ∈ H.X.fp f := by
        rw [fp_own hf,Ev.fp,hw]
        exact ⟨_,List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨0,List.mem_range.mpr (by decide),rfl⟩,rfl⟩⟩
      obtain ⟨l,hl⟩ := hit
      exact ⟨l,hl,H.array_space hf bd _ hl⟩
    obtain ⟨_,_,h',_,rec⟩ := H.plane_seen (e:=f) (b:=b) (c:=c) (s:=s) ready gu
      (by rw [←same]; exact hb) (by rw [←same]; exact hc) hs
      (q:=(u,j)) (k:=0) (op:=.write .weak (plane x b s c)) rfl gl
      (by unfold Stored at hf; rw [←same] at hf; rw [←same,←plane_width s]; exact hf)
    have r := (Prod.mk.inj (Event.own.inj (hf.symm.trans h')).2.1).2
    rw [←same] at r rec
    rw [r] at hf
    exact (ne (hf.unique put rec)).elim
  · intro y hy ni ov
    obtain ⟨r,q',k',op,can,hi,_,hr⟩ := H.overlap_word eh bound hw.ge hy ni ov
    have gr : r.1.val%3 = 1 := by
      unfold a at can
      split at can <;> simpa [CanWrite] using can
    have wr : op.writes := by simpa [Exec.Writes,acc?,hr,Warp.writes_mapR] using hy
    obtain ⟨l,hl,hl'⟩ := ov
    have gl : ∃ l ∈ H.X.fp y, H.X.space l = .global := ⟨l,hl',H.array_space he bl _ hl⟩
    obtain ⟨_,s',hs',posted,_⟩ := seen_global (Chunk.ready H.transfers ready _) gr hr wr gl
    obtain ⟨ha,hidx⟩ := Stored.index H posted hr (H.chunk_bound gr hs').2 hi
    rw [ha,hidx] at posted
    refine ⟨_,_,_,posted,?_⟩
    intro eq
    obtain ⟨l0,block,got,_⟩ := H.plane_seen (e:=y) (b:=b) (c:=c) (s:=s) ready gr
      (by rw [←eq]; exact hb) (by rw [←eq]; exact hc) hs (q:=q') (k:=k') wr gl
      (by rw [←eq,←plane_width s]; rw [←eq] at hr; exact hr)
    refine ⟨AllReduce.thread_ext (by omega) (by rw [←eq] at block; exact block.trans cta.symm)
      (l0.trans lane.symm),?_⟩
    have op_eq := (Access.mk.inj (Ev.acc.inj (Event.own.inj (posted.symm.trans got)).2.2.2)).2
    have raw := (Op.write.inj op_eq).2
    exact raw.trans (congrArg (fun n => plane (calls n) b s c) eq.symm)

theorem fine_transfers (ready : H.Ready) : Fine.Transfers H := by
  constructor
  · intro t ht x b e q k i v he hi
    have hb : b < x.size := ((H.thread_lt t).2.2 ht).1
    rw [H.read_metadata (b:=b) (i:=i) (m:=if i = 1 then 4 else 8) (by omega) hb hi
      (by split <;> simp) he]
    unfold source
    rw [show (3*b+i)%3=i by omega]
    interval_cases i <;> rfl
  · intro t ht x b e q k v he
    have hb : b < x.size := ((H.thread_lt t).2.2 ht).1
    obtain ⟨mem,bound⟩ := H.input_word t.1 .finalCoin b (by simp) hb
    rw [(H.inputs t.1).finalCoin b hb]
    exact H.immutable (i:=b) he (.inr (.inl rfl)) hb mem bound
  · intro t ht x b c e q k s v he hc hs
    exact H.plane_read ready ht ((H.thread_lt t).2.2 ht).1 hc hs he
  · intro t ht x b e q k z v a he hz ha
    exact H.read_token (by omega) ((H.thread_lt t).2.2 ht).1 hz ha he

end Lachesis.SpeculativeTree.History
#print axioms Lachesis.SpeculativeTree.History.fine_transfers
