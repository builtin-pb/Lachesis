import Kernels.MoeDispatch.Exchange.Initial
import Kernels.MoeDispatch.Launch.Address
import Kernels.MoeDispatch.Launch.Grid

/-!
# The phase word on one rank

Prepare and stage advance the same word once each. Their successive
updates are separated by ordinary starts, even when one of the readers
in between can take an early start.
-/

namespace Lachesis.Dispatch.Exchange
open Front Exec

variable {S : Launches} {C : Calls} (H : History S C)

def updater (i r : Nat) := launch (i/2) (4*(i%2)) r

@[simp] theorem prepare_at (j r : Nat) : updater (2*j) r = launch j 0 r := by
  unfold updater launch
  omega

@[simp] theorem stage_at (j r : Nat) : updater (2*j+1) r = launch j 4 r := by
  unfold updater launch
  omega

def updateRead (i : Nat) : Strength Rd :=
  if i%2 = 0 then .weak else .strong .relaxed .gpu

def updateWrite (i : Nat) : Strength Wr :=
  if i%2 = 0 then .weak else .strong .relaxed .gpu

structure Clock where
  tick : Nat → Nat → H.E → Prop
  update : ∀ {i r w}, tick i r w → ∃ t : S.Thread, ∃ e p k q m v x,
    t.1.val = updater i r ∧
    H.X.ev e = .own t p k (.acc ⟨heapBytes t.1.val r 0 4,.read (updateRead i) .ret v⟩) ∧
    H.X.ev w = .own t q m (.acc ⟨heapBytes t.1.val r 0 4,
      .write (updateWrite i) ((v.loaded 4 x + 1)%2^32)⟩) ∧ H.X.po e w
  writes : ∀ {r e l}, r < 8 → l ∈ globalBytes r 0 4 →
    H.X.Writes e → ¬H.X.IsInit e → H.X.In e l → ∃ i, tick i r e
  once : ∀ {i r x y}, tick i r x → tick i r y → x = y
  finished : ∀ {i r}, i/2 < C.count → r < 8 →
    (∀ t : S.Thread, t.1.val = updater i r → ∃ q k e, H.X.ev e = .own t q k .exit) →
    ∃ w, tick i r w

namespace Clock
variable {H} (K : Clock H) {r i j : Nat} {w v e : H.E}

theorem post (hr : r < 8) (hw : K.tick i r w) :
    H.X.Writes w ∧ ¬H.X.IsInit w ∧ H.X.fp w = globalBytes r 0 4 ∧
      H.X.launchAt w = updater i r := by
  obtain ⟨t,_,_,_,_,_,_,_,idx,_,ev,_⟩ := K.update hw
  exact ⟨by simp [Writes,acc?,ev,Op.writes],not_init_own ev,
    H.heap_own ev (H.buffers_at t.1 hr).memory,(H.own_launch ev).trans idx⟩

theorem earlier {k l : Nat} (hr : r < 8) (lt : i < j)
    (x : k = updater i r) (y : l = updater j r) :
    k < l ∧ k%8 = l%8 ∧ (k/48 < l/48 ∨ k/8%6 ≤ 2 ∧ l/8%6 ≠ 1) := by
  unfold updater launch at x y
  have kdiv : k/8/6 = k/48 := Nat.div_div_eq_div_mul k 8 6
  have ldiv : l/8/6 = l/48 := Nat.div_div_eq_div_mul l 8 6
  have parts : k/48 = i/2 ∧ l/48 = j/2 := by omega
  rcases Nat.mod_two_eq_zero_or_one i with ip|ip <;> rcases Nat.mod_two_eq_zero_or_one j with jp|jp <;> omega

theorem co (hr : r < 8) (hw : K.tick i r w) (hv : K.tick j r v) (lt : i < j) :
    H.X.co w v := by
  obtain ⟨u,_,_,_,_,_,_,_,hu,_,x,_⟩ := K.update hw
  obtain ⟨t,_,_,_,_,_,_,_,ht,_,y,_⟩ := K.update hv
  obtain ⟨le,rank,prev⟩ := earlier hr lt hu ht
  have xu : H.X.thOf w = some u := by simp [thOf,x]
  have yt : H.X.thOf v = some t := by simp [thOf,y]
  obtain ⟨ww,_,fw,_⟩ := K.post hr hw
  obtain ⟨wv,_,fv,_⟩ := K.post hr hv
  refine H.ok.co_of_cause ww wv ?_ (H.prior_ne xu yt le)
    (H.stream_cause xu yt le rank prev (by simp [Plain,tcgen05,issueOf,y]) (by simp [proxy,y]))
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
    (value : H.X.wv w = .num (tag C.before i)) : H.X.rv e = .num (tag C.before i) := by
  have fw := (K.post hr hw).2.2.1
  exact (H.ok.rv_eq read src (fw.trans fp.symm)
    (.inr ⟨_,8,value,by rw [fp]; exact AllReduce.globalBytes.eight H.graph,by
      rw [fp,AllReduce.globalBytes.length]; exact tag_lt _ _⟩)).trans value

end Clock
end Lachesis.Dispatch.Exchange
