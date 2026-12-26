import Kernels.TopkMask.DigitClock

/-! # Recovering a completed prefix in every peer

An event past a barrier requires an arrival by each member of the
block. An arrival witnesses all earlier actions, even when that peer's
run ends part way through this very barrier. -/

namespace Lachesis.TopkMask
open Front Exec
set_option Elab.async false
variable {S : Launches} {H : History S} {t u : S.Thread} {T : H.Trace t}
  {i n j pc : Nat} {z : Record} {e : H.E} {x : Ev (Option Nat × Loc)}

theorem weight.take_mono (xs : Actions) : Monotone fun i => weight (xs.take i) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [List.take_add_one,weight.append]
  exact Nat.le_add_right _ _

namespace History.Trace

structure Reached (T : H.Trace t) (n : Nat) where
  j : Nat
  seen : j < T.path.count
  bar : H.barAt t (T.path.pos j)
  ord : H.barIndex t (T.path.pos j) = n
  e : H.E
  x : Ev (Option Nat × Loc)
  event : H.X.ev e = .own t (t,T.path.pos j) 2 x

theorem reached (T : H.Trace t) {k : Nat} (he : H.X.ev e = .own u (u,i) k x)
    (hk : t.1 = u.1) (hc : t.2.1.val = u.2.1.val) (lt : n < H.barIndex u i) :
    Nonempty (T.Reached n) := by
  let lone : (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).Lone
      ((S.prog.env u).bar 0) := by rw [bar]; infer_instance
  obtain ⟨p,hp,⟨pc,m,v,hr⟩,eq⟩ := H.barIndex_before u lt
  have wait : ownAt H.runs u p 3 0 = some (.acc ⟨[(S.prog.env u).bar 0],
      .read (.strong .acquire .cta) (.wait (.past (v.own 2).phase)) (v.own 3)⟩) := by
    rw [ownAt,hr]; rfl
  obtain ⟨w,hw⟩ := H.earlier he (.inl hp) wait
  have hw' := Lane.waits hw hr
  rw [eq] at hw'
  obtain ⟨a,arr,ord⟩ := (H.barWord u).arrived H.ok hw' t (by rw [H.cta_location,hc,hk])
  obtain ⟨b,_,atB,tag,_,ha⟩ := H.bar_arrival u arr
  obtain ⟨j,hj,_,_,_,_,rfl,_⟩ := T.cover ha
  exact ⟨⟨j,hj,atB,tag.symm.trans ord,a,_,ha⟩⟩

namespace Reached
variable (a : T.Reached n)

theorem time (clean : ¬H.X.Failed) :
    Lane.barriersBefore (Sites.sites t) (weight (T.seq.full.take (a.j+1))) = n+1 := by
  obtain ⟨p,m,v,hv⟩ := a.bar
  have hm : ∃ o y, ownAt H.runs t (T.path.pos a.j) 0 0 =
      some (.meet ((S.prog.env t).meet full m) o y) := by rw [ownAt,hv]; exact ⟨_,_,rfl⟩
  obtain ⟨o,y,hm⟩ := hm
  obtain ⟨_,he⟩ := H.earlier a.event (.inr ⟨rfl,show 0 < 2 by decide⟩) hm
  obtain ⟨m',r,hr,meet⟩ := (H.aligned clean).locate he (.inr ⟨_,_,_,rfl⟩)
  have isBar : Lane.IsBar (Sites.sites t m') := by
    cases meet with
    | bar line _ => exact line
    | shuffle _ rep =>
      have len := congrArg (fun r : Record => r.own.length) (Option.some.inj (hr.symm.trans hv))
      cases rep <;> simp [Bar.arrival,barEvs,Lane.record,StepOut.fail,syncEvs] at len
  have idx := Lane.index_of_meet hr meet.rendezvous
  have clk := T.counted a.seen a.event
  obtain ⟨j,hj,p',v',_,get,eq,_⟩ := T.cover a.event
  obtain rfl := T.path.inc.injective eq
  obtain rfl := Option.some.inj ((T.get a.seen get).symm.trans hr)
  have exchange : Lane.exchanges v' := by
    obtain ⟨o,y,h⟩ := meet.rendezvous
    exact ⟨_,o,y,h⟩
  rw [weight.next get,ite_eq_left exchange,←clk,idx,Lane.barriersBefore,ite_eq_left isBar,
    ←idx,clk,← T.clock clean a.seen a.event,a.ord]

theorem past (clean : ¬H.X.Failed) (h : Lane.barriersBefore (Sites.sites t)
    (weight (T.seq.full.take j)) ≤ n) : j ≤ a.j := by
  by_contra! lt
  have le := Lane.barriers_mono (Sites.sites t) (weight.take_mono T.seq.full
    (show a.j+1 ≤ j from lt))
  rw [a.time clean] at le
  exact Nat.not_succ_le_self _ (le.trans h)

theorem prior (clean : ¬H.X.Failed) (h : Lane.barriersBefore (Sites.sites t)
    (weight (T.seq.full.take j)) ≤ n)
    (hit : T.seq.full[j]? = some (pc,z)) (q : Lane.Quiet z) : j < a.j := by
  rcases (a.past clean h).lt_or_eq with lt | rfl
  · exact lt
  · exact (T.not_bar a.seen hit q a.bar).elim

include a in
theorem limits (clean : ¬H.X.Failed) (hi : i < T.seq.count)
    (hi' : Sites.start S.launches[t.1].ℓ (t.2.1.val/3) i ≤ n) :
    (T.seq.atRow i).limit = .num (k S.launches[t.1].ℓ (assigned t i)) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have m := (T.counters hi.le fun j hj => ih j hj (hj.trans hi)
      ((Sites.start_strict _ _ hj).le.trans hi')).2
    have le : Lane.barriersBefore (Sites.sites t) (weight
        (T.seq.full.take (T.seq.kPos i + 1 + 0))) ≤ n := by
      rw [T.work_weight hi (Nat.zero_le _),m,List.take_zero,weight.nil,Nat.add_zero]
      exact hi'
    exact T.earlier_limit a.event a.seen hi (a.past clean le)

end Reached
end History.Trace
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.History.Trace.Reached.limits
