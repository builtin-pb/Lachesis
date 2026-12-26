import Kernels.TopkMask.DigitClock
import Kernels.TopkMask.RadixPoint

/-! # Block order for the two ends of the scan

The leader's initial seed follows staging. The pivot read follows
all four passes and precedes the first meeting of the masking tail. -/

namespace Lachesis.TopkMask.Radix
open Front
set_option Elab.async false
variable {S : Launches} {H : History S} {t : S.Thread} {i j n : Nat}
  {e : H.E} {x : Ev (Option Nat × Loc)}

namespace Row
variable {T : H.Trace t} {r : Row T i}

theorem width (r : Row T i)
    (lim : (T.seq.atRow i).limit = .num (k S.launches[t.1].ℓ (assigned t i))) :
    Sites.width S.launches[t.1].ℓ (t.2.1.val/3) i = 111 := by
  have sel := r.ordinary
  rw [(T.value r.live lim).2] at sel
  have h := T.seq.valid_at r.live
  unfold assigned at h
  rw [Sites.width,ite_eq_left h,ite_eq_left sel]

theorem work_clock (r : Row T i) (clean : ¬H.X.Failed) {k : Nat}
    (seen : T.seq.kPos i + 1 + j < T.path.count)
    (he : H.X.ev e = .own t (t,T.path.pos (T.seq.kPos i + 1 + j)) k x)
    (le : j ≤ (T.seq.atRow i).actions.length)
    (hw : weight ((T.seq.atRow i).actions.take j) = n) (hn : n ≤ 104) :
    H.barIndex t (T.path.pos (T.seq.kPos i + 1 + j)) =
      Sites.start S.launches[t.1].ℓ (t.2.1.val/3) i + n := by
  obtain ⟨lim,ht⟩ := T.work_time r.live le seen he
  have bd : n ≤ Sites.width S.launches[t.1].ℓ (t.2.1.val/3) i := by rw [r.width lim]; omega
  rw [T.clock clean seen he,ht,hw,Sites.sites,Sites.within bd]
  unfold Sites.elapsed
  omega

theorem setup_weight (r : Row T i) (j : Nat) (hj : j ≤ r.first.length) :
    weight ((T.seq.atRow i).actions.take (r.stage.length + j)) = weight (r.first.take j) := by
  have sw : weight r.stage = 0 := weight.none t (fun _ => stage_quiet)
  rw [r.eq,List.append_assoc,List.append_assoc,weight.before,sw,Nat.zero_add,
    List.take_append_of_le_length hj]

theorem mask_weight (r : Row T i) (j : Nat) :
    weight ((T.seq.atRow i).actions.take
      (r.stage.length + r.first.length + blockStart r.passes 4 + j)) =
      104 + weight (r.last.take j) := by
  have sw : weight r.stage = 0 := weight.none t (fun _ => stage_quiet)
  rw [r.eq,blockStart,←List.length_append,←List.length_append,weight.before,
    weight.append,weight.append,sw,weight.setup r.setup,
    weight.repeat_blocks r.passes 25 (fun d hd => weight.digit (r.pass hd))]

theorem SetupAt.location (a : r.SetupAt 348 e x) (clean : ¬H.X.Failed) :
    ¬H.barAt t (T.path.pos (r.setupIndex a.j)) ∧
    H.barIndex t (T.path.pos (r.setupIndex a.j)) = Sites.start S.launches[t.1].ℓ (t.2.1.val/3) i + 1 := by
  have hj := a.initial.1
  have ht := a.initial.2
  have len := (List.getElem?_eq_some_iff.mp a.hit).1
  constructor
  · apply T.not_bar a.seen (r.setup_get a.hit)
    have h := a.hit
    rw [hj,r.initial_get ht] at h
    rw [← (Prod.mk.inj (Option.some.inj h)).2]
    intro _ _ _
    exact Lane.Quiet.writes
  · refine r.work_clock clean a.seen a.event ?_ ?_ (by decide)
    · rw [r.eq,List.length_append,List.length_append,List.length_append]
      omega
    · rw [r.setup_weight a.j len.le,hj]
      obtain ⟨v,_,_,_,_,_,_,eq⟩ := r.setup
      rw [eq]
      exact weight.bar t Site.keys (T.seq.atRow i).meets v

theorem MaskAt.location (a : r.MaskAt 585 e x) (clean : ¬H.X.Failed) :
    ¬H.barAt t (T.path.pos (r.maskIndex a.j)) ∧
    H.barIndex t (T.path.pos (r.maskIndex a.j)) = Sites.start S.launches[t.1].ℓ (t.2.1.val/3) i + 104 := by
  have hj := a.pivot
  have len := (List.getElem?_eq_some_iff.mp a.hit).1
  constructor
  · apply T.not_bar a.seen (r.mask_get a.hit)
    have h := a.hit
    obtain ⟨y,_,_,_,_,_,_,_,_,_,_,eq⟩ := r.mask
    rw [hj,eq] at h
    change some (585,Action.reads [Lane.sharedWord t 2048] y) = _ at h
    rw [← (Prod.mk.inj (Option.some.inj h)).2]
    intro _ _ _
    exact Lane.Quiet.reads
  · refine r.work_clock clean a.seen a.event ?_ ?_ (by decide)
    · rw [r.eq,blockStart,List.length_append,List.length_append,List.length_append]
      omega
    · rw [r.mask_weight,hj,List.take_zero,weight.nil,Nat.add_zero]

end Row

namespace Crew
variable {T : ∀ t, H.Trace t} {κ : Fin S.launches.length} {c : Nat} {A : Crew T κ c i}

theorem Point.location (point : A.Point j n e x) (clean : ¬H.X.Failed) (hj : j < 1024) :
    ∃ a k, H.X.ev e = .own (A.thread j) (A.thread j,a) k x ∧ ¬H.barAt (A.thread j) a ∧
      H.barIndex (A.thread j) a = Sites.start S.launches[κ].ℓ (c/3) i + n := by
  have st : Sites.start S.launches[(A.thread j).1].ℓ ((A.thread j).2.1.val/3) i =
      Sites.start S.launches[κ].ℓ (c/3) i := by
    rw [A.cta j hj]
    exact congrArg (fun a : Fin S.launches.length => Sites.start S.launches[a].ℓ (c/3) i) (A.launch j hj)
  rw [← st]
  cases point with
  | setup h => exact ⟨_,_,h.event,h.location clean⟩
  | digit h => exact ⟨_,_,h.event,h.nonbar,h.clock clean⟩
  | pivot h => exact ⟨_,_,h.event,h.location clean⟩

end Crew
end Lachesis.TopkMask.Radix
#print axioms Lachesis.TopkMask.Radix.Crew.Point.location
