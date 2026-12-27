import Kernels.SparseAttention.GeometryTransfer
import Kernels.SparseAttention.BoxPair

/-! # A selected byte from one gather4 instruction

Live coordinates share the same filtered index on source and destination.
Out-of-pool coordinates use the independent fill event. -/

namespace Lachesis.SparseAttention.Box
open Front

variable {k : KLaunch} {d : KDecoded} {E : Type} {X : Exec (ids (Thread k) Nat Nat Loc) E}
    {runs : Thread k → List Rec} {th : Thread k} {rd unit : E} {v : Val}
    {off m r t s j e y phase : Nat} {xs : List Tree.Item} {pos : Nat → Nat} {fp : List Loc}

def fromPool (k : KLaunch) (r t u g i : Nat) :=
  ((indices 4 64).filter (live k r t u g)).map fun q => hostAt k (fetched k r t u g i q)

theorem gathered (H : Setup k d) (exe : (k.prog d).Executes runs X) (ha : X.Admitted)
    (hj : j < 64) (he : e < 512) (hy : y < 2)
    (hw : slot k r (64*t+j) < pool k → k.Written (Arr.kv.addr k + 1152*slot k r (64*t+j)) 1152)
    (site : Soft.Site xs off m (Tree.gather k th.1 r t s (j/4%4) (j/16) (e/64) phase .done))
    (atRun : Tree.Positions (runs th) xs pos)
    (orig : Original X (fromPool k r t (j/4%4) (j/16) (e/64)))
    (read : X.ev rd = .unit unit ⟨fp,.read .weak (.feed .src) v⟩)
    (hit : sm th.1 (Layout.kv s j e y) ∈ fp)
    (order : TransferOrder X rd th (pos off) .bulkMb (sm th.1 (Layout.kv s j e y))) :
    cache k d (slot k r (64*t+j)) e < 2^16 ∧
      Layout.ByteOf X rd (sm th.1 (Layout.kv s j e y)) (cache k d (slot k r (64*t+j)) e) y := by
  obtain ⟨issue,load,copy,zero,val,head,loadEv,copyEv,fill⟩ := tile_events exe site atRun
  obtain ⟨_,_,_,hq,whereAt,isLive,sourceAt⟩ := gather_at k r t s hj he hy
  unfold cache
  split
  · rename_i alive
    rw [decide_eq_true alive] at isLive
    obtain ⟨z,atSrc,atDst⟩ := gather_paired hq isLive th.1 s (e/64)
    rw [whereAt] at atDst
    rw [sourceAt] at atSrc
    obtain ⟨N,word,bytes⟩ := copied exe ha.wf loadEv copyEv (by
      intro l hl
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hl
      exact ⟨_,rfl⟩) orig
    have w := hw alive
    have h := written_half H w (a := Arr.kv.addr k + 2*(576*slot k r (64*t+j)+e)) (by omega)
    have b := written_byte H w (a := Arr.kv.addr k + 2*(576*slot k r (64*t+j)+e)+y) (by omega)
    exact ⟨h.1,transfer ha read hit head copyEv rfl word atDst
      ((bytes z _ _ atSrc b.1 b.2).trans (h.2 y hy).symm) order⟩
  · rename_i bad
    rw [decide_eq_false bad] at isLive
    let lf := ((indices 4 64).filter fun q => !live k r t (j/4%4) (j/16) q).map
      fun q => sm th.1 (landed s (j/4%4) (j/16) (e/64) q)
    have z : sm th.1 (Layout.kv s j e y) ∈ lf :=
      List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨hq,by simp only [isLive,Bool.not_false]⟩,congrArg (sm th.1) whereAt⟩
    obtain ⟨j',hz⟩ := List.mem_iff_getElem?.mp z
    have ev := fill (List.ne_nil_of_mem z)
    exact ⟨by decide,transfer ha read hit head ev rfl (N := 0) (by rw [Exec.wv,Exec.acc?,ev]) hz
      (by simp [Val.part,bits]) order⟩

end Lachesis.SparseAttention.Box
