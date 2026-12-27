import Kernels.GatedDelta.HangHead
import Kernels.GatedDelta.ProtocolRequired

/-! # Where a stalled thread stands in its script

A thread has done what its script says before its place, and at a word
it stands at the script's next line. -/

namespace Lachesis.GatedDelta
open Front Flow Exec Protocol

variable {k : KLaunch} {d : KDecoded} {P : Paths k d} {bs : Nat → Nat → List Beat}

namespace Paths.Ledger
variable {H : History k d} {h : ∀ t, P.Halt H t} (L : Paths.Ledger h bs) {t : Thread k} {i : Nat} {op : MbOp}

include L in
/-- The mark of a record that the execution has whole is an event. -/
theorem happen {y : Option Tree.Item} (hy : (h t).tags[i]? = some y) (mark : Tree.mark y = some op) : ∃ e, name H e = position t i op := by
  obtain ⟨x, rfl, hx, tick⟩ := L.tagged hy mark
  have lt : i < (h t).pre.length := (List.getElem?_eq_some_iff.1 hy).1.trans_eq (Tree.records (h t).path).1.symm
  have direct {p : Nat} {z : Ev Loc} (hz : x.recd.own[p]? = some [z]) : ∃ e, name H e = .own t i p 0 ∧ H.X.ev e = .own t (t, i) p z := by
    obtain ⟨e, he⟩ := (h t).here i lt i le_rfl (p := p) (q := 0) (z := z) (by rw [ownAt, hx.runs, Option.bind_some, hz]; rfl)
    obtain ⟨i', j, e1, hn, hj⟩ := Prog.own_name (names H) he
    obtain rfl := (Prod.mk.inj e1).2
    rw [ownAt, hx.runs, Option.bind_some, hz] at hj
    cases j with
    | zero => exact ⟨e, hn, he⟩
    | succ j => simp at hj
  obtain ⟨r, hr, rec⟩ := hx.record tick
  obtain rfl := Option.some.inj (hx.runs.symm.trans hr)
  cases op with
  | wait w m =>
    obtain ⟨_, _, -, h1⟩ := rec
    obtain ⟨e, he, -⟩ := direct h1; exact ⟨e, he⟩
  | arrive w m p =>
    obtain ⟨v, hv⟩ := rec
    have D := hx.does
    have K := hx.keeps
    generalize x.act = a at D K tick
    generalize L.due t i = s, L.due t (i+1) = s' at K
    cases K with
    | quiet q => rw [q.1] at tick; cases tick
    | meet g => rw [g.tick] at tick; cases tick
    | fence | init | start | handle | wait => cases tick
    | arrive g _ _ _ =>
      cases g.1.symm.trans tick
      have G := g.2.2 D
      unfold position
      cases hs : signal (wp t) w p with
      | none => simp only [hs] at hv ⊢; obtain ⟨e, he, -⟩ := direct hv; exact ⟨e, he⟩
      | some j =>
        simp only [hs] at hv G ⊢
        obtain ⟨_, _, e0, -, -, all⟩ := G
        obtain ⟨s0, -, h0⟩ := direct (p := 0) (by rw [e0]; rfl)
        obtain ⟨a, s1, c, ha, hs1, nm, hc⟩ := H.units h0 hr hv (by rw [ownAt, hx.runs, Option.bind_some, e0]; rfl)
        obtain ⟨t', i', u', j', x', b', y', hx', hs', hb', hc', hn'⟩ := L.unit ha
        have hh := hs1.symm.trans hs'
        simp only [Event.own.injEq, Prod.mk.injEq] at hh
        obtain ⟨rfl, ⟨-, rfl⟩, -⟩ := hh
        rw [hx'.unique hx] at hb'
        rcases all _ _ _ hb' with ⟨rfl, rfl⟩ | q
        · exact ⟨a, hn'⟩
        exfalso
        have q := q.1
        have e1 := (Access.mk.inj hc).2
        have e2 := (Access.mk.inj hc').2
        obtain ⟨fc, oc⟩ := c
        obtain ⟨fb, ob⟩ := b'
        cases oc <;> simp [Access.signal, _root_.Lachesis.Op.mapR] at e1
        obtain ⟨rfl, rfl, -, -⟩ := e1
        cases ob <;> simp [_root_.Lachesis.Op.mapR] at e2
        obtain ⟨rfl, -⟩ := e2
        simp [mild] at q

end Paths.Ledger

namespace Stall
variable {S : Stall k d} {h : ∀ t, P.Halt S.H t} {L : Paths.Ledger h bs} {t u : Thread k} {kept : P.Kept bt} {bt : Nat → Nat → List Beat}

/-- How many lines of its script a thread has done, and how many waits. -/
def lines (h : ∀ t, P.Halt S.H t) (t : Thread k) : Nat := ((h t).tags.filterMap Tree.mark).length
def asks (h : ∀ t, P.Halt S.H t) (t : Thread k) : Nat := ((h t).tags.filterMap asked).length

/-- The script of a thread. -/
abbrev lined (t : Thread k) : List (Nat × Tick) := script k t.1 (wp t) (ln t) (decide (elected t))

theorem AtWord.line {w : MbWord} {m : Nat} (a : AtWord L t w m) : ∃ i z, (lined t)[lines h t]? = some (i, z) ∧ z.op i (prior k t.1 i) = .wait w m := by
  obtain ⟨x, _, _, _, s, tick, -⟩ := a
  obtain ⟨next, last⟩ := s.last
  obtain ⟨rest, e, pr⟩ := Tree.project (h t).path (P.project t)
  rw [last] at pr
  cases pr with
  | @ask _ _ rest sub =>
    rw [tick] at e
    have := congrArg (·[lines h t]?) e
    simp only [lines, List.getElem?_append_right le_rfl, Nat.sub_self] at this
    rw [script_map, List.getElem?_map] at this
    obtain ⟨⟨i, z⟩, h1, h2⟩ := Option.map_eq_some_iff.1 this
    exact ⟨i, z, h1, h2⟩

/-- What a thread has done of its script is an event. -/
theorem event_of (kept : P.Kept bt) (L : Paths.Ledger h bs) {c : Fin k.nctas} {s : Place k c} (hc : t.1 = c) (hw : wp t = s.w) (hl : ln t = s.lane) (sel : s.Selected (Paths.Halt.journal h kept c).lead) {n : Nat}
    (spot : (lined t)[n]? = some (s.i, s.tick)) (lt : n < lines h t) : ∃ e, (Paths.Halt.journal h kept c).atEvent s e := by
  have front := (Paths.Halt.journal h kept c).front hc
  have he : (Paths.Halt.journal h kept c).elect t = s.elect := by rw [Journal.elect, hw, hl]; exact sel.2.symm
  have el : decide (elected t) = s.elect := by
    rw [← he]; subst hc; simp only [Journal.elect, Paths.Halt.journal, elected, eq_comm (a := ln t)]
  change (h t).tags.filterMap Tree.mark <+: trace k c (wp t) (ln t) ((Paths.Halt.journal h kept c).elect t) at front
  rw [he, hw, hl] at front
  rw [lined, hc, hw, hl, el] at spot
  obtain ⟨rest, front⟩ := front
  have code : ((h t).tags.filterMap Tree.mark)[n]? = some s.op := by
    have : (trace k c s.w s.lane s.elect)[n]? = some s.op := by rw [script_map, List.getElem?_map, spot]; rfl
    rwa [← front, List.getElem?_append_left lt] at this
  obtain ⟨i, _, y, hy, mark, len⟩ := from_mark code
  obtain ⟨e, he'⟩ := L.happen hy mark
  exact ⟨e, t, i, hc, hw, hl, he, ⟨⟨y, hy, mark⟩, by change _[((_ : List _).take i |>.filterMap Tree.mark).length]? = _; exact (congrArg (fun q => (script k c s.w s.lane s.elect)[q]?) len).trans spot⟩, he'⟩

/-- The waits of a script. -/
abbrev waiting (xs : List (Nat × Tick)) : Nat := (xs.filter (·.2.seat.isNone)).length

theorem on_line (h : ∀ t, P.Halt S.H t) (t : Thread k) : (h t).tags.filterMap Tree.mark <+: trace k t.1 (wp t) (ln t) (decide (elected t)) := by
  obtain ⟨rest, e, -⟩ := Tree.project (h t).path (P.project t)
  exact ⟨rest, e.symm⟩

/-- Up to each record a thread has done the waits of the lines that it has done. -/
theorem asks_take (h : ∀ t, P.Halt S.H t) (t : Thread k) (j : Nat) : (((h t).tags.take j).filterMap asked).length = waiting ((lined t).take (((h t).tags.take j).filterMap Tree.mark).length) := by
  have pre : ((h t).tags.take j).filterMap Tree.mark = ((lined t).take (((h t).tags.take j).filterMap Tree.mark).length).map fun p => p.2.op p.1 (prior k t.1 p.1) := by
    rw [List.map_take, ← script_map]; exact List.prefix_iff_eq_take.1 (((List.take_prefix ..).filterMap _).trans (on_line h t))
  rw [asked_eq]
  conv_lhs => rw [pre]
  rw [List.filter_map, List.length_map]
  exact congrArg (fun f => (((lined t).take _).filter f).length) (funext fun p => Tick.asks ..)

theorem asks_lines (h : ∀ t, P.Halt S.H t) (t : Thread k) : asks h t = waiting ((lined t).take (lines h t)) := by
  have := asks_take h t (h t).tags.length
  rwa [List.take_length] at this

/-- The waits that lie ahead. -/
abbrev ops (l : List Beat) : Nat := (l.filterMap Beat.ask).length

theorem ops_key (l : List Beat) : ops (l.filter Beat.key) = ops l := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> first | exact ih | exact congrArg Nat.succ ih

theorem asks_rem (L : Paths.Ledger h bs) (t : Thread k) : ops (bs t.1 (wp t)) = asks h t + ops (rem L t) := by
  obtain ⟨pre, e1, e2, -⟩ := L.done (t := t) le_rfl
  rw [L.first, List.take_of_length_le (Tree.records (h t).path).1.symm.le] at *
  simp only at e1
  rw [ops, e1, List.filterMap_append, List.length_append, e2]; rfl

/-- The waits of warps that work together are one list. -/
theorem squad_waits {c w w' l l' : Nat} {e e' : Bool} (sq : squad w = squad w') :
    (script k c w l e).filter (·.2.seat.isNone) = (script k c w' l' e').filter (·.2.seat.isNone) := by
  have low {w l : Nat} {e : Bool} (h : w < 4) : script k c w l e = script k c 0 (32*w+l) e := by
    simp [script, body, drain, h]
  have mid {w l : Nat} {e : Bool} (h : 4 ≤ w) (h' : w < 8) : script k c w l e = script k c 4 (32*(w-4)+l) e := by
    have : 32*w + l = 32*4 + (32*(w-4)+l) := by omega
    simp only [script, body, drain, show ¬w < 4 by omega, h', ite_true, ite_false, show ¬4 < 4 by omega, show 4 < 8 by omega, this]
  unfold squad at sq
  by_cases a : w < 4
  · have b : w' < 4 := by split_ifs at sq <;> omega
    rw [low a, low b]; exact script_waits ..
  by_cases a' : w < 8
  · have b : 4 ≤ w' ∧ w' < 8 := by split_ifs at sq <;> omega
    rw [mid (by omega) a', mid b.1 b.2]; exact script_waits ..
  · obtain rfl : w = w' := by split_ifs at sq <;> omega
    exact script_waits ..

theorem waiting_mono {xs : List (Nat × Tick)} {n m : Nat} (le : n ≤ m) : waiting (xs.take n) ≤ waiting (xs.take m) :=
  ((List.take_prefix_take_left le).filter _).length_le

theorem waiting_step {xs : List (Nat × Tick)} {n m : Nat} {q : Nat × Tick} (hq : xs[n]? = some q) (w : q.2.seat = none) (lt : n < m) : waiting (xs.take n) < waiting (xs.take m) := by
  refine Nat.lt_of_lt_of_le ?_ (waiting_mono lt)
  rw [waiting, waiting, List.take_add_one, hq, List.filter_append]; simp [w]

end Stall
end Lachesis.GatedDelta
