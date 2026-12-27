import Kernels.DeepSeekRouter.Scan.Rounds

/-! # Lifting observed stores through the two shared arrays

An offset store is preceded by both four-word reads of the warp
totals. Each of those words is traced to a completed warp reduction. -/

namespace Lachesis.Router.Cluster.Watch
open Front Exec AllReduce

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    (D : Watch H) {V : Values A.ℓ} (hist : HistogramReads H V) (supplied : FromStores D)
    {t : S.Thread} {i k c p : Nat} {e : H.E} {x : Ev Location} {v : Val}

include hist

theorem replies_at (ht : t.1.val = 1) (ev : H.X.ev e = .own t (t,i) k x)
    (lim : i ≤ (D.path t).cut) (after : totalAt t A.ℓ (D.view t ht).d ≤ i) :
    ∀ n < 5, (D.view t ht).s.Sent t V n := by
  intro n hn
  have prior : shufflesAt t A.ℓ (D.view t ht).d + 4*n < i := by
    unfold totalAt at after
    omega
  exact D.sent hist ht hn (prior.trans_le lim) (fun _ hit => H.earlier ev (.inl prior) hit)

include supplied

theorem scan_read (ht : t.1.val = 1)
    (ev : H.X.ev e = .own t (t,i) 0 (.acc ⟨Region.scan.word c p,.read .weak .ret v⟩)) :
    v = .num (V.scanValue (p*32+31) 5) := by
  obtain ⟨u,hu,_,rfl,last,val,a,ea⟩ := supplied.vector ht ev
  have lim := (D.before hu ea rfl).le
  have hh := D.hist_at hist hu ea lim (by unfold totalAt; omega)
  have hs := D.replies_at hist hu ea lim (Nat.le_add_right _ _)
  have lane : warp u * 32 + 31 = tid u := by unfold warp lastLane at *; omega
  rw [val,Sheet.scanned,Sheet.sweep_eq H hu (D.view u hu).good hh le_rfl hs,lane,
    Nat.mod_eq_of_lt (V.scan_small H.contract (limits H hu).2 _)]

theorem vector_at (ht : t.1.val = 1) (ev : H.X.ev e = .own t (t,i) k x)
    (lim : i ≤ (D.path t).cut) (after : tileAt t A.ℓ (D.view t ht).d ≤ i)
    {o m : Nat} {w : VectorRead}
    (hit : (m,readVec (scanVec t o) .weak w.told) ∈ (D.view t ht).s.events t A.ℓ (D.view t ht).d)
    (j : Nat) (hj : j < 4) :
    w.told.own j = .num (V.scanValue ((o+j)*32+31) 5) := by
  obtain ⟨_,lt,recd⟩ := ((D.view t ht).front.path.record hit)
  have earlier := lt.trans_le after
  obtain ⟨a,h⟩ := H.earlier ev (n:=0) (j:=j)
    (z:=.acc ⟨Region.scan.word (rank t) (o+j),.read .weak .ret (w.told.own j)⟩) (.inl earlier)
    (by rw [ownAt,(D.path t).agree _ (earlier.trans_le lim),recd]; exact Demand.element _ _ _ hj)
  exact D.scan_read hist supplied ht h

theorem scan_at (ht : t.1.val = 1) (ev : H.X.ev e = .own t (t,i) k x)
    (lim : i ≤ (D.path t).cut) (after : tileAt t A.ℓ (D.view t ht).d ≤ i) :
    (D.view t ht).s.Exact t V := by
  let Y := D.view t ht
  have prior : totalAt t A.ℓ Y.d ≤ i := by
    have order := timeline t A.ℓ Y.d
    change tileAt t A.ℓ Y.d ≤ i at after
    omega
  refine ⟨D.hist_at hist ht ev lim (by unfold totalAt at prior; exact (Nat.le_add_right _ _).trans prior),
    D.replies_at hist ht ev lim prior,?_⟩
  intro j hj
  have small := V.scan_small H.contract (show j*32+31 < 256 by omega) 5
  unfold Sheet.warps warpSums VectorRead.get AllReduce.reply
  split
  · have h := D.vector_at hist supplied ht ev lim after (w:=Y.s.low) (o:=0)
      (m:=vectorAt t A.ℓ Y.d+1) (by simp [Sheet.events,vectorEvents,Y]) j ‹_›
    rw [h,Nat.zero_add,Val.loaded,Nat.mod_eq_of_lt small]
  have h := D.vector_at hist supplied ht ev lim after (w:=Y.s.high) (o:=4)
    (m:=vectorAt t A.ℓ Y.d+12) (by simp [Sheet.events,vectorEvents,Y]) (j-4) (by omega)
  rw [h,Nat.add_sub_of_le (by omega : 4 ≤ j),Val.loaded,Nat.mod_eq_of_lt small]

theorem shared_read (ht : t.1.val = 1) {b : Region}
    (ev : H.X.ev e = .own t (t,i) 0 (.acc ⟨b.word c p,.read .weak .ret v⟩)) :
    v = .num (V.contents b c p) := by
  cases b with
  | hist => exact hist ht ev
  | scan => exact D.scan_read hist supplied ht ev
  | offsets =>
    obtain ⟨u,hu,rfl,rfl,val,a,ea⟩ := supplied.lookup ht ev
    let Y := D.view u hu
    have ok := D.scan_at hist supplied hu ea (D.before hu ea rfl).le
      (Y.finish.ge.trans (Nat.le_add_right _ _))
    obtain ⟨hr,he⟩ := limits H hu
    rw [val,ok.offset H hu Y.good,Nat.mod_eq_of_lt (Demand.base_bound H.contract V hr he)]
    rfl

end Lachesis.Router.Cluster.Watch
