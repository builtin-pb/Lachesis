import Kernels.SparseAttention.BankRow

/-! # Locating each direct barrier operation in the scheduled row -/

namespace Lachesis.SparseAttention.Progress
open Front

variable {k : KLaunch} {t : Thread k} {z : Job} {x : Point} {j : Nat}

theorem inIssuer (hw : Issuer t) (h : x ∈ issuer k z) : x ∈ row t z := by
  simp [row,other,hw.1,hw.2,h]

theorem inGather (hw : Gatherer t) (h : x ∈ electedGather k (wp t-4) z) : x ∈ row t z := by
  simp [row,other,gathers,ite_eq_right (not_lt.mpr hw.1),hw.2.1,hw.2.2,h]

theorem inSchedule (hw : wp t = 9) (hl : ln t = 8) (h : x ∈ scheduler k z) :
    x ∈ row t z := by
  simp [row,other,hw,hl,h]

theorem inMask (hw : wp t = 9) (hl : ln t < 8) (hj : j < tiles k z.r)
    (h : x ∈ mask (ln t) (z.I+j)) : x ∈ row t z := by
  have hm : x ∈ masks k (ln t) z :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,h⟩)
  simp [row,other,hw,hl,hm]

theorem inRotary (hw : 10 ≤ wp t) (hj : j < tiles k z.r)
    (h : x ∈ rotary (t.2.val-320) z.p (z.I+j) j) : x ∈ row t z := by
  have hm : x ∈ rotaries k (t.2.val-320) z :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,h⟩)
  simp [row,other,show ¬wp t < 4 by omega,show ¬wp t < 8 by omega,
    show wp t ≠ 9 by omega,show wp t ≠ 8 by omega,hm]

theorem inCredit (hw : Gatherer t) (hj : j < tiles k z.r)
    (h : x ∈ gather k (wp t-4) z.r z.p (z.I+j) j) : x ∈ row t z :=
  inGather hw (List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,h⟩)))

theorem inQuery (hw : Issuer t) (h : x ∈ query z.p z.I) : x ∈ row t z :=
  inIssuer hw (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))

theorem inTurn (hw : Issuer t) (hj : j < tiles k z.r)
    (h : x ∈ turn z.p (z.I+j) j) : x ∈ row t z :=
  inIssuer hw (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,h⟩))))

theorem inScore (hw : Issuer t) (hj : j < tiles k z.r)
    (h : x ∈ score z.p (z.I+j) j) : x ∈ row t z :=
  inTurn hw hj (List.mem_append_left _ h)

theorem inProduct (hw : Issuer t) (hj : j < tiles k z.r)
    (h : x ∈ product (z.I+j) (z.pv k j)) : x ∈ row t z := by
  unfold Job.pv at h
  split at h
  · rename_i e
    apply inIssuer hw
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    rwa [Job.endTile,← e,← Nat.add_assoc,Nat.add_sub_cancel]
  · rename_i e
    refine inTurn (j := j+1) hw (by omega) (List.mem_append_right _ ?_)
    rwa [ite_eq_right (by omega),← Nat.add_assoc,Nat.add_sub_cancel]

theorem inConsumer (hw : wp t < 4) (hj : j < tiles k z.r)
    (h : x ∈ beforeScale t (z.I+j) j ++ [afterScale t (z.I+j)]) : x ∈ row t z := by
  rw [row,ite_eq_left hw]
  exact .tail _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,h⟩)))

theorem inReply (hr : Shield.Reader t) (h : x ∈ reply k (CLC.chair t) z) :
    x ∈ row t z := by
  unfold Shield.Reader at hr
  unfold CLC.chair at h
  unfold row other
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  split_ifs at h ⊢ <;>
    first | omega | simp only [gathers,masks,issuer,rotaries,scheduler,List.mem_cons,
      List.mem_append,h,or_true]
  · right
    rwa [show 257+ln t=265 by omega] at h
  · rcases hr with h|⟨_,e⟩|h <;> first | contradiction | omega

end Lachesis.SparseAttention.Progress
