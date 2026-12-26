import Kernels.TopkMask.SignalScript
import Kernels.TopkMask.ResetClock

/-! # Matching the host schedule to the script

A post consists of the three operations of a nonfinal meeting and the
barrier immediately after the poll. Only the k's through that row
are needed to locate it. -/

namespace Lachesis.TopkMask.History.Trace
open Front
set_option Elab.async false
variable {S : Launches} {H : History S} {t : S.Thread} {i u j n : Nat} {T : H.Trace t}

def Knows (T : H.Trace t) (i : Nat) : Prop :=
  ∀ j < i, (T.seq.atRow j).limit = .num (k S.launches[t.1].ℓ (assigned t j))

structure Post (T : H.Trace t) (i u : Nat) extends
    Signal.Site t T.seq.full (Sites.phase S.launches[t.1].ℓ (t.2.1.val/3) i + u)
      (Sites.slot S.launches[t.1].ℓ (t.2.1.val/3) i u) where
  lead : t.2.2.val = 0
  live : i < T.seq.count
  valid : u < Sites.signals S.launches[t.1].ℓ (t.2.1.val/3) i
  known : T.Knows (i+1)

theorem knows (T : H.Trace t) {e : H.E} {s : Nat} {x}
    (he : H.X.ev e = .own t (t,T.path.pos j) s x) (hj : j < T.path.count)
    (hi : i < T.seq.count) (lt : T.seq.kPos i < j) : T.Knows (i+1) := by
  intro b hb
  exact T.earlier_limit he hj (by omega) (lt_of_le_of_lt (T.seq.increasing.monotone (by omega)) lt)

namespace Knows
variable (h : T.Knows (i+1))
include h

theorem selected (r : Radix.Row T i) :
    Sites.ordinary S.launches[t.1].ℓ (t.2.1.val/3) i :=
  (T.value r.live (h i (by omega))).2 ▸ r.ordinary

theorem copied (r : Copy.Row T i) :
    ¬Sites.ordinary S.launches[t.1].ℓ (t.2.1.val/3) i := by
  rw [←(T.value r.live (h i (by omega))).2]
  exact r.copied

theorem setup (r : Radix.Row T i) (lead : t.2.2.val = 0) :
    ∃ a : Post T i 0, a.index = r.setupIndex 3 := by
  obtain ⟨phase,meets⟩ := T.counters r.live.le (fun j hj => h j (by omega))
  have live := T.seq.valid_at r.live
  unfold assigned at live
  have site : ∃ a : Signal.Site t T.seq.full
      (Sites.phase S.launches[t.1].ℓ (t.2.1.val/3) i + 0)
      (Sites.slot S.launches[t.1].ℓ (t.2.1.val/3) i 0), a.index = r.setupIndex 3 := by
    rw [Sites.phase,Sites.slot,Sites.delay,ite_eq_left live,ite_eq_left (h.selected r),
      ite_eq_left rfl,Nat.add_zero,←phase,←meets]
    exact r.setup_signal lead
  obtain ⟨a,eq⟩ := site
  exact ⟨⟨a,lead,r.live,by rw [Sites.signals,ite_eq_left (h.selected r)]; decide,h⟩,eq⟩

theorem copy (r : Copy.Row T i) (lead : t.2.2.val = 0) :
    ∃ a : Post T i 0, a.index = r.index 0 := by
  obtain ⟨phase,meets⟩ := T.counters r.live.le (fun j hj => h j (by omega))
  have live := T.seq.valid_at r.live
  unfold assigned at live
  have site : ∃ a : Signal.Site t T.seq.full
      (Sites.phase S.launches[t.1].ℓ (t.2.1.val/3) i + 0)
      (Sites.slot S.launches[t.1].ℓ (t.2.1.val/3) i 0), a.index = r.index 0 := by
    rw [Sites.phase,Sites.slot,Sites.delay,ite_eq_left live,ite_eq_right (h.copied r),
      Nat.add_zero,Nat.add_zero,←phase,←meets]
    exact r.signal lead
  obtain ⟨a,eq⟩ := site
  exact ⟨⟨a,lead,r.live,by rw [Sites.signals,ite_eq_right (h.copied r)]; decide,h⟩,eq⟩

theorem digit (r : Radix.Row T i) (lead : t.2.2.val = 0) {d : Nat} (hd : d < 4) :
    ∃ a : Post T i (d+1), a.index = r.index d 3 0 := by
  obtain ⟨phase,meets⟩ := T.counters r.live.le (fun j hj => h j (by omega))
  have live := T.seq.valid_at r.live
  unfold assigned at live
  have site : ∃ a : Signal.Site t T.seq.full
      (Sites.phase S.launches[t.1].ℓ (t.2.1.val/3) i + (d+1))
      (Sites.slot S.launches[t.1].ℓ (t.2.1.val/3) i (d+1)), a.index = r.index d 3 0 := by
    rw [Sites.phase,Sites.slot,Sites.delay,ite_eq_left live,ite_eq_left (h.selected r),
      ite_eq_right (by omega),←phase,←meets,←Nat.add_assoc]
    rw [show (T.seq.atRow i).meets + (7+25*(d+1-1)) =
        (T.seq.atRow i).meets+4+25*d+3 by omega]
    exact r.digit_signal lead hd
  obtain ⟨a,eq⟩ := site
  exact ⟨⟨a,lead,r.live,by rw [Sites.signals,ite_eq_left (h.selected r)]; omega,h⟩,eq⟩

theorem post (lead : t.2.2.val = 0) (live : i < T.seq.count)
    (hu : u < Sites.signals S.launches[t.1].ℓ (t.2.1.val/3) i) : Nonempty (Post T i u) := by
  by_cases sel : (T.seq.atRow i).ordinary t
  · obtain ⟨r⟩ := Radix.Row.exists_of T live sel
    rw [Sites.signals,ite_eq_left (h.selected r)] at hu
    cases u with
    | zero => exact ⟨(h.setup r lead).choose⟩
    | succ d => exact ⟨(h.digit r lead (d := d) (by omega)).choose⟩
  · obtain ⟨r⟩ := Copy.Row.exists_of T live sel
    rw [Sites.signals,ite_eq_right (h.copied r)] at hu
    obtain rfl : u = 0 := by omega
    exact ⟨(h.copy r lead).choose⟩

end Knows

namespace Post

theorem earlier (a : Post T i u) (b : Post T j n)
    (lt : Sites.phase S.launches[t.1].ℓ (t.2.1.val/3) i + u <
      Sites.phase S.launches[t.1].ℓ (t.2.1.val/3) j + n) : a.index + 3 < b.index :=
  a.toSite.after (by rw [b.clock]; exact Sites.slot_order (T.seq.valid_at a.live) a.valid b.valid lt)

theorem unique (a : Post T i u) (b : Post T j n)
    (eq : Sites.phase S.launches[t.1].ℓ (t.2.1.val/3) i + u =
      Sites.phase S.launches[t.1].ℓ (t.2.1.val/3) j + n) : a.index = b.index := by
  obtain ⟨rfl,rfl⟩ := Sites.phase_inj a.valid b.valid eq
  exact a.toSite.unique b.toSite

end Post
end Lachesis.TopkMask.History.Trace
#print axioms Lachesis.TopkMask.History.Trace.Knows.post
