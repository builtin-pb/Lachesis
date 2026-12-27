import Kernels.GatedDelta.JournalOfWord
import Kernels.GatedDelta.ProtocolOther

/-! # An arrival after a meeting follows the warp's earlier waits

All lanes of a warp have the same waits and meetings in the same order.
So a lane at a meeting has done all the waits that another lane did
before it. -/

namespace Lachesis.GatedDelta
open Front Flow Exec Protocol

variable {k : KLaunch} {d : KDecoded}

/-- Two cuts of a list, each before a meeting and with equally many meetings before, are one. -/
theorem one_cut {α : Type} {P : α → Bool} {p q r s : List α} {a b : α} (e : p ++ a :: r = q ++ b :: s) (ha : P a = true) (hb : P b = true)
    (h : p.countP P = q.countP P) : p = q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons b q => simp at e; obtain ⟨rfl, -⟩ := e; simp [List.countP_cons, ha] at h
  | cons a p ih =>
    cases q with
    | nil => simp at e; obtain ⟨rfl, -⟩ := e; simp [List.countP_cons, hb] at h
    | cons b q =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      rw [ih e (by simpa [List.countP_cons] using h)]

theorem filter_at {α : Type} {p : α → Bool} {l : List α} {n : Nat} {a : α} (h : l[n]? = some a) (ha : p a = true) :
    (l.filter p)[((l.take n).filter p).length]? = some a := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  have e : l.filter p = (l.take n).filter p ++ l[n] :: (l.drop (n+1)).filter p := by
    conv_lhs => rw [← List.take_append_drop n l, List.drop_eq_getElem_cons lt, List.filter_append, List.filter_cons, ite_eq_left ha]
  rw [e, List.getElem?_append_right le_rfl]
  simp

def _root_.Lachesis.GatedDelta.MbOp.asks : MbOp → Bool
  | .wait .. => true
  | .arrive .. => false

/-- The wait that lies ahead. -/
def Beat.ask : Beat → Option MbOp
  | .op o => some o
  | _ => none

/-- The wait that a record has. -/
def asked (y : Option Tree.Item) : Option MbOp := (Tree.mark y).filter MbOp.asks

namespace Protocol

open private lane_waits from Kernels.GatedDelta.ProtocolOther

/-- The waits of a warp are every lane's. -/
theorem script_waits (k : KLaunch) (c w l l' : Nat) (e e' : Bool) :
    (script k c w l e).filter (·.2.seat.isNone) = (script k c w l' e').filter (·.2.seat.isNone) := by
  have body (n i : Nat) : ((body w l e n).map (Prod.mk i)).filter (·.2.seat.isNone) = ((body w l' e' n).map (Prod.mk i)).filter (·.2.seat.isNone) := by
    have := congrArg (List.map (Prod.mk i)) (lane_waits w n l l' e e')
    rw [List.filter_map, List.filter_map]; exact this
  simp only [script, List.filter_append, List.filter_flatMap, body]

theorem Tick.asks (t : Tick) (i s : Nat) : (t.op i s).asks = t.seat.isNone := by
  unfold Tick.op; cases t.seat <;> rfl

variable {c w lane line i : Nat} {elect : Bool} {xs : List (Option Tree.Item)} {t : Tick}

theorem asked_eq {xs : List (Option Tree.Item)} : xs.filterMap asked = (xs.filterMap Tree.mark).filter MbOp.asks := by
  rw [List.filter_filterMap]; rfl

/-- The place of a wait among the waits. -/
theorem AtTick.among (h : AtTick k c w lane elect Tree.mark xs line i t) (front : xs.filterMap Tree.mark <+: trace k c w lane elect) (ask : t.seat = none) :
    ((script k c w lane elect).filter (·.2.seat.isNone))[((xs.take line).filterMap asked).length]? = some (i, t) := by
  have e := filter_at (p := (·.2.seat.isNone)) h.spot (by simp [ask])
  have pre : (xs.take line).filterMap Tree.mark <+: trace k c w lane elect := ((List.take_prefix line xs).filterMap _).trans front
  rw [List.prefix_iff_eq_take, script_map, ← List.map_take] at pre
  rw [← e, asked_eq]
  congr 1
  conv_lhs => rw [pre]
  rw [List.filter_map, List.length_map]
  congr 2
  exact funext fun p => Tick.asks ..

end Protocol

namespace Paths
variable {P : Paths k d} {H : History k d} {h : ∀ t, P.Halt H t} {bs : Nat → Nat → List Beat}

namespace Ledger
variable (L : Ledger h bs) {t u : Thread k} {i : Nat} {x : Tree.Item}

/-- The waits that a thread has done are those no longer due, and since the last it has met its warp if it says so. -/
theorem done : ∀ {i : Nat}, i ≤ (h t).pre.length → ∃ pre, (L.due t 0).beats = pre ++ (L.due t i).beats ∧ pre.filterMap Beat.ask = ((h t).tags.take i).filterMap asked ∧
    ((L.due t i).met = true → ∃ j < i, ∃ x, L.At t j x ∧ x.Good ∧ x.act.meets = 1 ∧ ((h t).tags.take j).filterMap asked = ((h t).tags.take i).filterMap asked) := by
  intro i
  induction i with
  | zero => exact fun _ => ⟨[], rfl, rfl, fun e => by rw [L.first] at e; cases e⟩
  | succ i ih =>
    intro le
    obtain ⟨pre, e1, e2, e3⟩ := ih (by omega)
    rcases L.whole (t := t) (i := i) (by omega) with ⟨tag, e⟩ | ⟨x, hx, tag, good⟩
    · have same : ((h t).tags.take (i+1)).filterMap asked = ((h t).tags.take i).filterMap asked := by
        rw [List.take_add_one, tag]; simp [asked, Tree.mark]
      rw [same, e]
      refine ⟨pre, e1, e2, fun m => ?_⟩
      obtain ⟨j, lt, r⟩ := e3 m
      exact ⟨j, by omega, r⟩
    have K := hx.keeps
    have next : ((h t).tags.take (i+1)).filterMap asked = ((h t).tags.take i).filterMap asked ++ (asked (some x)).toList := by
      rw [List.take_add_one, tag]; cases e : asked (some x) <;> simp [e]
    have quiet (no : asked (some x) = none) : ((h t).tags.take (i+1)).filterMap asked = ((h t).tags.take i).filterMap asked := by simp [next, no]
    have old (no : asked (some x) = none) (m : (L.due t i).met = true) : ∃ j < i+1, ∃ x, L.At t j x ∧ x.Good ∧ x.act.meets = 1 ∧
        ((h t).tags.take j).filterMap asked = ((h t).tags.take (i+1)).filterMap asked := by
      obtain ⟨j, lt, r⟩ := e3 m
      exact ⟨j, by omega, by rw [quiet no]; exact r⟩
    have ask : asked (some x) = x.act.tick.filter MbOp.asks := rfl
    generalize ha : x.act = a at K
    rw [ha] at ask
    generalize hs : L.due t i = s, hs' : L.due t (i+1) = s' at K
    rw [hs] at e1 old
    cases K with
    | quiet q => rw [q.1] at ask; exact ⟨pre, e1, by rw [quiet ask, e2], old ask⟩
    | fence => exact ⟨pre, e1, by rw [quiet ask, e2], old ask⟩
    | init | handle => exact ⟨pre, e1, by rw [quiet ask, e2], old ask⟩
    | @meet _ _ _ _ _ y g =>
      rw [g.tick] at ask
      have : y.ask = none := by cases y <;> first | rfl | exact g.shape.elim
      exact ⟨pre ++ [y], by simp [e1], by simp [quiet ask, e2, this], fun _ => ⟨i, by omega, x, hx, good, by rw [ha, g.one], (quiet ask).symm⟩⟩
    | start => exact ⟨pre ++ [.bar .start], by simp [e1], by simp [quiet ask, e2, Beat.ask], fun m => by cases m⟩
    | @wait w m => exact ⟨pre ++ [.op (.wait w m)], by simp [e1], by rw [next, ask, List.filterMap_append, e2]; rfl, fun m => by cases m⟩
    | arrive g _ _ last =>
      rw [g.1] at ask
      rcases last with rfl | ⟨-, rfl⟩
      · exact ⟨pre, e1, by rw [quiet ask, e2], old ask⟩
      · exact ⟨pre ++ [.back _], e1.trans (List.append_cons ..), by simp [quiet ask, e2, Beat.ask], old ask⟩

variable {L} in
/-- A meeting that is not a failure waits for the warp. -/
theorem At.joins (hx : L.At t i x) (one : x.act.meets = 1) (ok : x.recd.fails = false) :
    ∃ (n : Nat) (s : Strength Rd) (v : Val), (x.recd.own[n]?).bind (·[0]?) = some (Ev.acc ⟨[Loc.meet t.1 (wp t) full x.m], .read s (.wait (.reached 32)) v⟩) := by
  have D := hx.does
  have K := hx.keeps
  generalize x.act = a at D K one
  generalize L.due t i = s, L.due t (i+1) = s' at K
  cases K with
  | quiet q => rw [q.2.1] at one; cases one
  | arrive q => rw [q.2.1] at one; cases one
  | fence | init | wait | handle => cases one
  | meet g => obtain ⟨i, -, -, ⟨s, v, e⟩, -⟩ := g.comes D (.inl ok); exact ⟨i+1, s, v, e⟩
  | start =>
    obtain ⟨_, e, -⟩ := D
    rw [show x.recd = _ from e] at ok ⊢
    rw [(Tree.meetRecord_ok ok).2.2.2]
    exact ⟨1, _, _, rfl⟩

/-- **Two lanes at one meeting have done the same waits.** -/
theorem even {j j' : Nat} {x x' : Tree.Item} (hc : t.1 = u.1) (hw : wp t = wp u) (hx : L.At t j x) (one : x.act.meets = 1) (hx' : L.At u j' x') (one' : x'.act.meets = 1)
    (hm : x.m = x'.m) : ((h t).tags.take j).filterMap asked = ((h u).tags.take j').filterMap asked := by
  have ahead {t : Thread k} {j : Nat} {x : Tree.Item} (hx : L.At t j x) (one : x.act.meets = 1) : ∃ y bs, (L.due t j).beats = y :: bs ∧ y.meets = true := by
    have K := hx.keeps
    generalize x.act = a at K one
    generalize L.due t j = s, L.due t (j+1) = s' at K
    cases K with
    | quiet q => rw [q.2.1] at one; cases one
    | arrive q => rw [q.2.1] at one; cases one
    | @meet _ _ _ _ _ y g => exact ⟨y, _, rfl, by cases y <;> first | rfl | exact g.shape.elim⟩
    | start => exact ⟨_, _, rfl, rfl⟩
    | fence | init | wait | handle => cases one
  obtain ⟨p, e1, e2, -⟩ := L.done hx.le
  obtain ⟨p', e1', e2', -⟩ := L.done hx'.le
  obtain ⟨y, r, b, hy⟩ := ahead hx one
  obtain ⟨y', r', b', hy'⟩ := ahead hx' one'
  rw [← e2, ← e2']
  have c := hx.count
  have c' := hx'.count
  unfold Due.meets at c c'
  rw [e1, List.countP_append] at c
  rw [e1', List.countP_append] at c'
  rw [b] at e1; rw [b'] at e1'
  rw [one_cut (e1.symm.trans (Eq.trans (by rw [L.first, L.first, hc, hw]) e1')) hy hy' (by omega)]

end Ledger

theorem Halt.joined (h : ∀ t, P.Halt H t) (kept : P.Kept bs) (c : Fin k.nctas) : (journal h kept c).Joined := by
  obtain ⟨L⟩ := Halt.ledger h kept.root
  intro s t a w m y n p ha hop cross sel ask hw hi hr
  have hop' := (s.waiting ask).1
  obtain ⟨T, i, hc, tw, tl, te, at_, hn⟩ := ha
  rw [hop] at hn
  -- the arrival, and the meeting before it
  obtain ⟨y1, hy1, mark⟩ := at_.item
  obtain ⟨x, -, hx, tick⟩ := L.tagged hy1 mark
  have here := hx.here tick (by rw [hn]; exact congrArg _ hop.symm)
  have met : (L.due T i).met = true := by
    have K := hx.keeps
    rw [show t.tick.op t.i (prior k c t.i) = _ from hop] at tick
    generalize x.act = a at K tick
    generalize L.due T i = s, L.due T (i+1) = s' at K
    cases K with
    | quiet q => rw [q.1] at tick; cases tick
    | meet g => rw [g.tick] at tick; cases tick
    | fence | init | start | wait | handle => cases tick
    | arrive g j _ _ => cases g.1.symm.trans tick; exact j (by rw [tw]; exact cross)
  obtain ⟨-, -, -, back⟩ := L.done hx.le
  obtain ⟨j, lt, x1, hx1, good, one, e1⟩ := back met
  obtain ⟨r, st, v, hj⟩ := hx1.joins one good.1
  obtain ⟨b, hb⟩ := here j lt.le (p := r) (q := 0) (z := _) (by rw [ownAt, hx1.runs]; exact hj)
  -- the lane of `s` at that meeting
  have room : 32 * s.w + s.lane < k.nthreads := by have := H.setup.nthreads; have := s.lt; have : s.w < 12 := sel.1; omega
  let U : Thread k := (c, ⟨32 * s.w + s.lane, room⟩)
  have uw : wp U = s.w := by have := s.lt; change (32 * s.w + s.lane) / 32 = _; omega
  have ul : ln U = s.lane := by have := s.lt; change (32 * s.w + s.lane) % 32 = _; omega
  obtain ⟨j', x2, e, p2, z2, hx2, m2, one2, he, -⟩ := L.met hb (u := U) hc.symm (by rw [uw, tw, hw])
  have even := L.even (t := T) (u := U) hc (by rw [uw, tw, hw]) hx1 one hx2 one2 m2.symm
  have front {t : Thread k} (ht : t.1 = c) := (journal h kept c).front ht
  -- `s` among the waits
  have fT : (h T).tags.filterMap Tree.mark <+: trace k c t.w t.lane t.elect := by
    rw [← tw, ← tl, ← te]; exact front hc
  have fU : (h U).tags.filterMap Tree.mark <+: trace k c s.w s.lane s.elect := by
    have e := sel.2
    rw [← uw, ← ul] at e ⊢
    rw [e]; exact front rfl
  have mem : (s.i, s.tick) ∈ script k c t.w t.lane t.elect := by
    have := (List.mem_filter (p := fun q : Nat × Tick => q.2.seat.isNone)).2 ⟨on_script.2 s.mem, by simp [hop']⟩
    rw [script_waits k c s.w s.lane t.lane s.elect t.elect, hw] at this
    exact (List.mem_filter.1 this).1
  obtain ⟨n', ltn, spot⟩ := at_.prior t.lt fT (on_script.1 mem) (.inr ⟨hi, hr⟩)
  have rank := spot.among fT hop'
  rw [← hw, script_waits k c s.w t.lane s.lane t.elect s.elect] at rank
  have less : (((h T).tags.take n').filterMap asked).length < (((h U).tags.take j').filterMap asked).length := by
    rw [← even, e1]
    obtain ⟨y2, h2, mk2⟩ := spot.item
    change (h T).tags[n']? = _ at h2
    have : ((h T).tags.take (n'+1)).filterMap asked <+: ((h T).tags.take i).filterMap asked := (List.take_prefix_take_left (by omega)).filterMap _
    have := this.length_le
    rw [List.take_add_one, h2, List.filterMap_append, List.length_append] at this
    have one : asked y2 = some (s.tick.op s.i (prior k c s.i)) := by
      rw [asked, mk2, Option.filter_some, Tick.asks, hop']; rfl
    simp [one] at this
    omega
  obtain ⟨n2, hn2, y2, h2, mk2, len⟩ := from_mark (List.getElem?_eq_getElem less)
  rw [List.length_take] at hn2
  have lt2 : n2 < j' := (lt_min_iff.1 hn2).1
  rw [List.getElem?_take_of_lt lt2] at h2
  rw [List.take_take, Nat.min_eq_left lt2.le] at len
  obtain ⟨mk3, isw⟩ := Option.filter_eq_some_iff.1 mk2
  obtain ⟨i3, t3, spot3, op3⟩ := locateTick fU h2 mk3
  have rank3 := spot3.among fU (by rw [← op3, Tick.asks] at isw; simpa using isw)
  rw [len] at rank3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (rank3.symm.trans rank))
  -- its event
  obtain ⟨y3, h3, mk3⟩ := spot3.item
  obtain ⟨x3, -, hx3, tick3⟩ := L.tagged h3 mk3
  have done := hx3.record tick3
  rw [show s.tick.op s.i (prior k c s.i) = _ from ask] at done
  obtain ⟨q, hq, -⟩ := done.prior he lt2
  exact ⟨q, U, n2, rfl, uw, ul, by rw [Journal.elect, uw, ul]; exact sel.2.symm, spot3, by rw [hq, ← ask]⟩

end Paths
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Paths.Halt.joined
