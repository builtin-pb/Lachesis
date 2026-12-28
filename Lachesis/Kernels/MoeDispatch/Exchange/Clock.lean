import Kernels.MoeDispatch.Exchange.Initial
import Kernels.MoeDispatch.Launch.Address
import Kernels.MoeDispatch.Launch.Grid

/-!
# The phase word on one rank

Prepare reserves both wire tags at once. The stored phase is the even tag
of this call. Every later call starts after all local uses of this one.
-/

namespace Lachesis.Dispatch.Exchange
open Front Exec

variable {S : Launches} {C : Calls} (H : History S C)

structure Clock where
  tick : Nat → Nat → H.E → Prop
  update : ∀ {i r w}, tick i r w → ∃ t : S.Thread, ∃ e p k q m v x,
    t.1.val = launch i 0 r ∧
    H.X.ev e = .own t p k (.acc ⟨heapBytes t.1.val r 0 4,.read .weak .ret v⟩) ∧
    H.X.ev w = .own t q m (.acc ⟨heapBytes t.1.val r 0 4,
      .write .weak ((v.loaded 4 x + 2)%2^32)⟩) ∧ H.X.po e w
  writes : ∀ {r e l}, r < 8 → l ∈ globalBytes r 0 4 →
    H.X.Writes e → ¬H.X.IsInit e → H.X.In e l → ∃ i, tick i r e
  once : ∀ {i r x y}, tick i r x → tick i r y → x = y
  finished : ∀ {i r}, i < C.count → r < 8 →
    (∀ t : S.Thread, t.1.val = launch i 0 r → ∃ q k e, H.X.ev e = .own t q k .exit) →
    ∃ w, tick i r w

namespace Clock
variable {H} (K : Clock H) {r i j : Nat} {w v e : H.E}

theorem post (hr : r < 8) (hw : K.tick i r w) :
    H.X.Writes w ∧ ¬H.X.IsInit w ∧ H.X.fp w = globalBytes r 0 4 ∧
      H.X.launchAt w = launch i 0 r := by
  obtain ⟨t,_,_,_,_,_,_,_,idx,_,ev,_⟩ := K.update hw
  exact ⟨by simp [Writes,acc?,ev,Op.writes],not_init_own ev,
    H.heap_own ev (H.buffers_at t.1 hr).memory,(H.own_launch ev).trans idx⟩

theorem earlier {k l : Nat} (hr : r < 8) (lt : i < j)
    (x : k = launch i 0 r) (y : l = launch j 0 r) :
    k < l ∧ k%8 = l%8 ∧ (k/48 < l/48 ∨ k/8%6 ≤ 2 ∧ l/8%6 ≠ 1) := by
  unfold launch at x y
  omega

theorem before (hr : r < 8) (hw : K.tick i r w) (hv : K.tick j r v) (lt : i < j) :
    w ≠ v ∧ H.X.Cause w v := by
  obtain ⟨u,_,_,_,_,_,_,_,hu,_,x,_⟩ := K.update hw
  obtain ⟨t,_,_,_,_,_,_,_,ht,_,y,_⟩ := K.update hv
  obtain ⟨le,rank,prev⟩ := earlier hr lt hu ht
  have xu : H.X.thOf w = some u := by simp [thOf,x]
  have yt : H.X.thOf v = some t := by simp [thOf,y]
  exact ⟨H.prior_ne xu yt le,
    H.stream_cause xu yt le rank prev (by simp [Plain,tcgen05,issueOf,y]) (proxy_own y)⟩

theorem co (hr : r < 8) (hw : K.tick i r w) (hv : K.tick j r v) (lt : i < j) :
    H.X.co w v := by
  obtain ⟨ww,_,fw,_⟩ := K.post hr hw
  obtain ⟨wv,_,fv,_⟩ := K.post hr hv
  obtain ⟨ne,cause⟩ := K.before hr hw hv lt
  refine H.ok.co_of_cause ww wv ?_ ne cause
  exact ⟨byte r 0,by rw [In,fw]; exact .head _,by rw [In,fv]; exact .head _⟩

/-- If a phase read follows update i, every byte comes from that update
or a later one. -/
theorem lower (hr : r < 8) (hw : K.tick i r w) (before : H.X.Cause w e)
    (fp : H.X.fp e = globalBytes r 0 4) (nw : ¬H.X.Writes e) {l} (rf : H.X.rf v l e) :
    ∃ j, i ≤ j ∧ K.tick j r v := by
  obtain ⟨wr,_,vl,el⟩ := H.ok.wf.rf_wf _ _ _ rf
  rw [In,fp] at el
  obtain ⟨ww,ni,fw,_⟩ := K.post hr hw
  have wl : H.X.In w l := by rwa [In,fw]
  have we : w ≠ e := fun eq => nw (eq ▸ ww)
  obtain ⟨j,hv⟩ := K.writes hr el wr (fun init => H.ok.no_read_init rf init ww wl ni we before) vl
  refine ⟨j,le_of_not_gt fun lt => ?_,hv⟩
  have co := K.co hr hv hw lt
  exact H.ok.no_read_overwritten rf ww wl (fun eq => H.ok.wf.co_irrefl _ (eq ▸ co)) we before co

theorem full (hr : r < 8) (hw : K.tick i r w) (before : H.X.Cause w e)
    (fp : H.X.fp e = globalBytes r 0 4) (nw : ¬H.X.Writes e)
    (after : ∀ j v, i < j → K.tick j r v → H.X.Cause e v)
    {l} (hit : H.X.In e l) (read : H.X.Reads e) : H.X.rf w l e := by
  obtain ⟨v,rf⟩ := H.ok.wf.rf_total e l read hit
  obtain ⟨j,le,hv⟩ := K.lower hr hw before fp nw rf
  rcases le.eq_or_lt with rfl|lt
  · rwa [K.once hw hv]
  exact (H.ok.not_cause_rf rf (after _ _ lt hv)).elim

theorem received (hr : r < 8) (hw : K.tick i r w) (read : H.X.Reads e)
    (fp : H.X.fp e = globalBytes r 0 4) (src : ∀ l, H.X.In e l → H.X.rf w l e)
    (value : H.X.wv w = .num (tag C.before (2*i+1))) : H.X.rv e = .num (tag C.before (2*i+1)) := by
  have fw := (K.post hr hw).2.2.1
  exact (H.ok.rv_eq read src (fw.trans fp.symm)
    (.inr ⟨_,8,value,by rw [fp]; exact AllReduce.globalBytes.eight H.graph,by
      rw [fp,AllReduce.globalBytes.length]; exact tag_lt _ _⟩)).trans value

end Clock
end Lachesis.Dispatch.Exchange
