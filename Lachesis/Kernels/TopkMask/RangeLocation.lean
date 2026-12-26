import Kernels.TopkMask.RangeTouch
import Kernels.TopkMask.RangeClock
import Kernels.TopkMask.RangeSource
import Kernels.TopkMask.SharedClock

/-! # No races in the staged array

Each write has the time of the first barrier in its turn. A read
has a strictly intermediate time. Two writes at the same time and
word are therefore the very same event. -/

namespace Lachesis.TopkMask
open Front Exec
set_option Elab.async false
variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t} {t u : S.Thread}
    {i n m k l o p j b : Nat} {e f : H.E} {op op' : Op Empty .thread}

theorem Radix.Row.stage_eq {s : H.Trace t} (r : Radix.Row s i) :
    (s.seq.atRow i).actions = Stage.script t (assigned t i) Script.finish
      (s.seq.atRow i).meets r.o ++
        (r.first ++ (List.range 4).flatMap r.passes ++ r.last) := by
  rw [r.eq]; simp only [List.append_assoc,Radix.Row.stage]

namespace History

private theorem key_position (T : ∀ t, H.Trace t)
    (clean : ¬H.X.Failed)
    (he : H.X.ev e = .own t (t,n) k (.acc ⟨Lane.sharedWord t o,op⟩)) (ho : 2080 ≤ o) :
    ¬H.barAt t n ∧ ∃ i,
      (H.barIndex t n = Sites.start S.launches[t.1].ℓ (t.2.1.val/3) i ∧
        ∃ j b, Stage.Wrote T i e t j b) ∨
      (¬H.X.Writes e ∧ Sites.start S.launches[t.1].ℓ (t.2.1.val/3) i < H.barIndex t n ∧
        H.barIndex t n < Sites.start S.launches[t.1].ℓ (t.2.1.val/3) (i+1)) := by
  obtain ⟨_,i,⟨r⟩,pos⟩ := (T t).shared_turn he
  have head : SharedHead t (.acc ⟨Lane.sharedWord t o,op⟩) smem o := rfl
  rcases pos r with ⟨_,⟨s⟩⟩|⟨bad,_⟩|use
  · obtain ⟨_,_,_,_,_,eq⟩ := head.staging s.hit s.own
    have hw : H.X.Writes e := by rw [Writes,acc?,he,eq]; rfl
    obtain ⟨j,b,w⟩ := Stage.wrote_of T r.live r.stage_eq s.hit s.own s.seen s.event hw
    have index := (Prod.mk.inj (Event.own.inj (he.symm.trans w.event)).2.1).2
    obtain ⟨quiet,time⟩ := w.clock clean
    rw [index]
    exact ⟨quiet,i,.inl ⟨time,j,b,w⟩⟩
  · omega
  · have all : r.Uses o e op := .inr use
    obtain ⟨a,k',eq,no,lo,hi⟩ := all.location clean
    obtain rfl := (Prod.mk.inj (Event.own.inj (he.symm.trans eq)).2.1).2
    refine ⟨no,i,.inr ⟨?_,lo,hi⟩⟩
    have read : ∃ j < Lane.countVisits t, ∃ y, Ev.acc ⟨Lane.sharedWord t o,op⟩ =
        .acc ⟨Lane.keyWord t j,.read .weak .ret y⟩ := by
      rcases use with ⟨_,_,_,⟨d⟩⟩|⟨_,⟨a⟩⟩
      · exact (head.digit d.access).2.2 ho
      · exact (head.mask r.mask (List.mem_of_getElem? a.hit) a.own).2.2 ho
    obtain ⟨_,_,_,get⟩ := read
    simp [Writes,acc?,he,get,Op.writes]

theorem shared_common (he : H.X.ev e = .own t (t,n) k (.acc ⟨Lane.sharedWord t o,op⟩))
    (hf : H.X.ev f = .own u (u,m) l (.acc ⟨Lane.sharedWord u o,op'⟩))
    (hk : t.1 = u.1) (hc : t.2.1.val = u.2.1.val) : H.X.Overlap e f := by
  let b : Option Nat × Loc := (some t.1.val,.byte smem (some (t.2.1.val,none)) (o+0))
  have first : H.X.In e b := by rw [In,shared_fp he]; exact List.mem_cons_self
  refine ⟨b,first,?_⟩
  rw [In,shared_fp hf,Lane.sharedWord,←hc,←congrArg Fin.val hk]
  exact List.mem_cons_self

theorem key_order (H : History S) {e f : H.E} (clean : ¬H.X.Failed)
    (he : H.X.ev e = .own t (t,n) k (.acc ⟨Lane.sharedWord t o,op⟩))
    (hf : H.X.ev f = .own u (u,m) l (.acc ⟨Lane.sharedWord u o,op'⟩))
    (ho : 2080 ≤ o) (hw : H.X.Writes e)
    (hk : t.1 = u.1) (hc : t.2.1.val = u.2.1.val) (ne : e ≠ f) :
    H.X.Cause e f ∨ H.X.Cause f e := by
  let T := fun t => Classical.choice (H.trace t)
  obtain ⟨na,i,⟨ha,_,_,a⟩|⟨bad,_⟩⟩ := key_position T clean he ho
  case inr => exact (bad hw).elim
  obtain ⟨nb,j,other⟩ := key_position T clean hf ho
  rcases lt_trichotomy (H.barIndex t n) (H.barIndex u m) with lt|eq|gt
  · exact .inl (shared_order he hf hk hc lt na)
  · rw [ha,Radix.same_start i hk hc] at eq
    rcases other with ⟨hb,_,_,b⟩|⟨_,lo,hi⟩
    · obtain rfl := (Sites.start_strict _ _).injective (eq.trans hb)
      exact (ne (H.key_unique a b (shared_common he hf hk hc)).2.2.2).elim
    · rw [←eq] at lo hi
      have lt := (Sites.start_strict _ _).lt_iff_lt.mp lo
      exact (not_le_of_gt hi ((Sites.start_strict _ _).monotone (Nat.succ_le_of_lt lt))).elim
  · exact .inr (shared_order hf he hk.symm hc.symm gt nb)

theorem key_writer (T : ∀ t, H.Trace t) (clean : ¬H.X.Failed)
    (he : H.X.ev e = .own t (t,n) k (.acc ⟨Lane.sharedWord t o,op⟩))
    (ho : 2080 ≤ o) (w : H.E) (hw : H.X.Writes w)
    (over : H.X.Overlap w e) (hi : ¬H.X.IsInit w) :
    ∃ i u n b, Stage.Wrote T i w u n b := by
  obtain ⟨l,hl,hr⟩ := over
  rw [In,shared_fp he] at hr
  have hs : H.X.space l = .shared := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
    exact H.shared_space _ _ _ _
  obtain ⟨u,m,k',op',h|⟨p,h,hal⟩⟩ := H.shared_access hi (.inr hw) hl hs
  · rw [In,flag_fp h] at hl
    exact (Lane.flag_disjoint hl hr).elim
  rw [In,shared_fp h] at hl
  obtain rfl := Radix.Access.shared_offset hal ((T t).shared_turn he).1 hl hr
  obtain ⟨_,i,⟨_,n,b,s⟩|⟨bad,_⟩⟩ := key_position T clean h ho
  · exact ⟨i,u,n,b,s⟩
  · exact (bad hw).elim

end History
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.History.key_order
#print axioms Lachesis.TopkMask.History.key_writer
