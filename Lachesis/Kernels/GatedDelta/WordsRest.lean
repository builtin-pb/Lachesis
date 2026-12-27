import Kernels.GatedDelta.WordsAll
import Kernels.GatedDelta.Safety

/-! # What safety asks of an event, whatever its place

An update of an mbarrier stands in its phase's window. An access of no
byte is ordinary and leaves nothing that is owed. -/

namespace Lachesis.GatedDelta
open Front Flow Exec

variable {k : KLaunch} {d : KDecoded}

/-- An update that is defined at a barrier has read nothing that is owed. -/
theorem mb_unowed {x : MbWord} {p : Nat} {v : Val} (h : ((x.mode.upd p).eval v).isSome) : v.owed = false := by
  obtain ⟨v', e⟩ := Option.isSome_iff_exists.1 h
  unfold MbWord.mode Exec.Ring.Mode.upd at e
  cases v <;> first | rfl | (split at e <;> (try split_ifs at e) <;> simp [Upd.eval, Upd.mbStep] at e)

theorem swaps_eq {u : Upd} (h : swaps u = true) : ∃ n, u = .atom .exch [n] 128 := by
  unfold swaps at h; split at h
  · exact ⟨_, rfl⟩
  · cases h

namespace Paths
variable {P : Paths k d} {H : History k d} {h : ∀ t, P.Halt H t} {bs bt : Nat → Nat → List Beat}

namespace Ledger
variable (L : Ledger h bs) {e : H.E}

include L in
/-- Each update of an mbarrier is an arrival, and behind it stands a wait for the phase it reads. -/
theorem in_phase (kept : P.Kept bt) (all : ∀ t i, H.Here t i) : ¬H.X.UnwaitedPhase := by
  rintro ⟨a, hu, live, no⟩
  have hi : ¬H.X.IsInit a := by rintro ⟨l, v, ev⟩; simp [Exec.mbUpdate, Exec.upd?, Exec.acc?, ev] at hu
  obtain ⟨t, i, x, hx, K⟩ := L.kind hi
  cases K with
  | own ev is =>
    rename_i y
    cases y with
    | acc a =>
      obtain ⟨fp, op⟩ := a
      obtain ⟨m, -⟩ := is
      cases op with
      | rmw s u b v => simp [Exec.mbUpdate, Exec.upd?, Exec.acc?, ev, Op.mapR] at hu; rcases hu with ⟨_, _, rfl⟩ | rfl <;> cases s <;> cases b <;> cases m
      | _ => simp [Exec.mbUpdate, Exec.upd?, Exec.acc?, ev, Op.mapR] at hu
    | _ => simp [Exec.mbUpdate, Exec.upd?, Exec.acc?, ev] at hu
  | unit ev from_ is =>
    rename_i s b y
    obtain ⟨fp, op⟩ := b
    obtain ⟨m, -⟩ := is
    cases op with
    | rmw s u b v => simp [Exec.mbUpdate, Exec.upd?, Exec.acc?, ev] at hu; rcases hu with ⟨_, _, rfl⟩ | rfl <;> cases s <;> cases b <;> cases m
    | _ => simp [Exec.mbUpdate, Exec.upd?, Exec.acc?, ev] at hu
  | meet ev is => obtain ⟨_, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ := is <;> simp [Exec.mbUpdate, Exec.upd?, Exec.acc?, ev, Op.mapR] at hu
  | handle _ _ _ ev | seed _ ev => simp [Exec.mbUpdate, Exec.upd?, Exec.acc?, ev, Op.mapR] at hu
  | test tick hn => obtain ⟨_, ev⟩ := (hx.record tick).test hn; simp [Exec.mbUpdate, Exec.upd?, Exec.acc?, ev, Op.mapR] at hu
  | @mark op tick hn =>
    cases op with
    | wait => obtain ⟨_, ev⟩ := (hx.record tick).wait hn; simp [Exec.mbUpdate, Exec.upd?, Exec.acc?, ev, Op.mapR] at hu
    | arrive => exact no ((Halt.sound h kept t.1).seen ⟨t, i, ⟨rfl, _, (hx.mark (all t i)).2.1, tick⟩, hn⟩ live)
  | @tail b p y is ev at_ =>
    obtain ⟨j, v, hy, -⟩ := at_
    have mem := staged hy
    cases b <;> simp only [Beat.tail, barEvs, Tree.allocTail] at mem <;> (try split at mem) <;> simp at mem <;>
      (try rcases mem with rfl | rfl | rfl | rfl | rfl) <;> (try rcases mem with rfl | rfl) <;> (try subst mem) <;> simp [Exec.mbUpdate, Exec.upd?, Exec.acc?, ev, Op.mapR] at hu

include L in
/-- What a copy takes is a number, or a barrier's state: nothing that is owed. -/
theorem source (kept : P.Kept bt) (all : ∀ t i, H.Here t i) (fed : H.X.Fed) {s q : H.E} {fp : List Loc} (ev : H.X.ev e = .unit s ⟨fp, .copy q⟩) : (H.X.rv q).owed = false := by
  obtain ⟨t, i, u, j, x, b', y, hx, -, -, hc, -⟩ := L.unit ev
  obtain ⟨n, hq⟩ : ∃ n, Protocol.name H q = .unit t i u n := by
    obtain ⟨fp', op'⟩ := b'
    have := (Access.mk.inj hc).2
    cases op' <;> simp [Op.mapR] at this
    exact ⟨_, this⟩
  obtain ⟨s', b, evq⟩ : ∃ s b, H.X.ev q = .unit s b := by
    have hv := Protocol.names H q
    rw [hq, Prog.evAt] at hv
    obtain ⟨r, -, hv⟩ := Option.bind_eq_some_iff.1 hv
    obtain ⟨b, -, hv⟩ := Option.map_eq_some_iff.1 hv
    cases h : H.X.ev q <;> rw [h] at hv <;> simp [Event.mapE] at hv
    exact ⟨_, _, rfl⟩
  obtain ⟨t', i', x', hx', K⟩ := L.kind (e := q) (by rintro ⟨l, v, h⟩; rw [evq] at h; cases h)
  cases K with
  | unit ev from_ is =>
    rename_i s b y
    obtain ⟨fp, op⟩ := b
    obtain ⟨m, -⟩ := is
    by_cases rd : H.X.Reads q
    · obtain ⟨n, hn⟩ := fed.value H.ok rd (by
        cases op with
        | read s u v => cases s <;> cases u <;> cases m; simp [Exec.obj, Exec.acc?, ev, Op.obj]
        | rmw s u b v =>
          cases s <;> cases b <;> try cases m
          obtain ⟨n, rfl⟩ := swaps_eq m; simp [Exec.obj, Exec.acc?, ev, Op.obj, Upd.obj]
        | _ => simp [Exec.obj, Exec.acc?, ev, Op.obj])
      rw [hn]; rfl
    · cases op <;> simp [Exec.Reads, Exec.acc?, ev, Op.reads] at rd <;> simp [Exec.rv, Exec.acc?, ev, Op.rv?, Val.owed]
  | test tick hn => obtain ⟨_, ev⟩ := (hx'.record tick).test hn; rw [evq] at ev; cases ev
  | @mark op tick hn =>
    cases op with
    | wait => obtain ⟨_, ev⟩ := (hx'.record tick).wait hn; rw [evq] at ev; cases ev
    | arrive w m p =>
      have T : (Halt.journal h kept t'.1).happened (.arrive w m p) q := ⟨t', i', ⟨rfl, _, (hx'.mark (all t' i')).2.1, tick⟩, hn⟩
      have def_ := ((Halt.sound h kept t'.1).arrived T).2
      obtain ⟨_, _, _, v, acc, -⟩ := T.update
      have := def_ _ (by rw [acc]; rfl)
      exact mb_unowed (x := w) (p := p) (by simpa [Exec.rv, acc, Op.rv?, Op.defined] using this)
  | own ev | meet ev | handle _ _ _ ev | seed _ ev | tail _ ev => rw [evq] at ev; cases ev

/-- An ordinary access of a thread. -/
theorem mild_own {t : Thread k} {q : Thread k × Nat} {p : Nat} {a : Access Loc Empty .thread} (fed : H.X.Fed) (ev : H.X.ev e = .own t q p (.acc a)) (m : mild a.op = true) : H.X.Data e ∧ (H.X.Writes e → (H.X.wv e).owed = false) := by
  obtain ⟨fp, op⟩ := a
  cases op with
  | read s u v =>
    refine ⟨?_, fun w => by simp [Exec.Writes, Exec.acc?, ev, Op.mapR, Op.writes] at w⟩
    cases s <;> cases u <;> cases m <;> simp [Exec.Data, Exec.obj, Exec.strong, Exec.acc?, Exec.scope?, Exec.Reads, Exec.rv, ev, Op.mapR, Op.obj, Op.scope?, Op.rv?, Op.reads, Op.defined] <;> rintro n rfl <;> rfl
  | write s n => cases s <;> cases m; exact ⟨.write ev, fun _ => by simp [Exec.wv, Exec.acc?, ev, Op.mapR, Val.owed]⟩
  | rmw s u b v =>
    cases s <;> cases b <;> try cases m
    obtain ⟨n, rfl⟩ := swaps_eq m
    obtain ⟨v', hv⟩ := fed.value H.ok (r := e) (by simp [Exec.Reads, Exec.acc?, ev, Op.mapR, Op.reads]) (by simp [Exec.obj, Exec.acc?, ev, Op.mapR, Op.obj, Upd.obj])
    obtain rfl : v = .num v' := by rw [← hv]; simp [Exec.rv, Exec.acc?, ev, Op.mapR, Op.rv?]
    exact ⟨⟨by simp [Exec.obj, Exec.acc?, ev, Op.mapR, Op.obj, Upd.obj], by simp [Exec.strong, Exec.scope?, Exec.acc?, ev, Op.mapR, Op.scope?], by simp [Exec.acc?, ev, Op.mapR, Op.defined, Upd.eval]⟩,
      fun _ => by simp [Exec.wv, Exec.acc?, ev, Op.mapR, Upd.eval, Val.owed]⟩
  | _ => cases m

include L in
/-- An ordinary access of a unit. -/
theorem mild_unit (kept : P.Kept bt) (all : ∀ t i, H.Here t i) {s : H.E} {b : Access Loc H.E .unit} (fed : H.X.Fed) (ev : H.X.ev e = .unit s b) (m : mild b.op = true) : H.X.Data e ∧ (H.X.Writes e → (H.X.wv e).owed = false) := by
  obtain ⟨fp, op⟩ := b
  cases op with
  | read s u v =>
    refine ⟨?_, fun w => by simp [Exec.Writes, Exec.acc?, ev, Op.writes] at w⟩
    cases s <;> cases u <;> cases m <;> simp [Exec.Data, Exec.obj, Exec.strong, Exec.acc?, Exec.scope?, Exec.Reads, Exec.rv, ev, Op.obj, Op.scope?, Op.rv?, Op.reads, Op.defined] <;> rintro n rfl <;> rfl
  | write s n => cases s <;> cases m; exact ⟨.unit_write ev, fun _ => by simp [Exec.wv, Exec.acc?, ev, Val.owed]⟩
  | copy q => exact ⟨.copy ev, fun _ => by simpa [Exec.wv, Exec.acc?, ev] using L.source kept all fed ev⟩
  | rmw s u b v =>
    cases s <;> cases b <;> try cases m
    obtain ⟨n, rfl⟩ := swaps_eq m
    obtain ⟨v', hv⟩ := fed.value H.ok (r := e) (by simp [Exec.Reads, Exec.acc?, ev, Op.reads]) (by simp [Exec.obj, Exec.acc?, ev, Op.obj, Upd.obj])
    obtain rfl : v = .num v' := by rw [← hv]; simp [Exec.rv, Exec.acc?, ev, Op.rv?]
    exact ⟨⟨by simp [Exec.obj, Exec.acc?, ev, Op.obj, Upd.obj], by simp [Exec.strong, Exec.scope?, Exec.acc?, ev, Op.scope?], by simp [Exec.acc?, ev, Op.defined, Upd.eval]⟩,
      fun _ => by simp [Exec.wv, Exec.acc?, ev, Upd.eval, Val.owed]⟩

include L in
/-- An access of no byte. -/
theorem empty (kept : P.Kept bt) (all : ∀ t i, H.Here t i) (fed : H.X.Fed) (hi : ¬H.X.IsInit e) (hm : H.X.IsMemOp e) (none : H.X.fp e = []) :
    H.X.Data e ∧ (H.X.Writes e → (H.X.wv e).owed = false) := by
  obtain ⟨t, i, x, hx, K⟩ := L.kind hi
  have mb {c o : Nat} (h : mb c o = []) : False := by have : sm c (o+0) ∈ mb c o := mb_mem.2 ⟨0, by decide, rfl⟩; rw [h] at this; cases this
  cases K with
  | own ev is =>
    rename_i y
    cases y with
    | acc a => exact mild_own fed ev is.1
    | _ => simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, ev] at hm
  | unit ev from_ is => exact L.mild_unit kept all fed ev is.1
  | meet ev is =>
    rw [Exec.fp, ev] at none
    obtain ⟨_, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ := is
    · simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, ev] at hm
    all_goals simp [Ev.fp] at none
  | handle _ _ _ ev => rw [Exec.fp, ev] at none; cases none
  | seed _ ev => rw [Exec.fp, ev] at none; exact (mb none).elim
  | test tick hn => obtain ⟨_, ev⟩ := (hx.record tick).test hn; rw [Exec.fp, ev] at none; exact (mb none).elim
  | mark tick hn => rw [fp_mark (hx.record tick) hn] at none; exact (mb none).elim
  | @tail b p y is ev at_ =>
    obtain ⟨j, v, hy, -⟩ := at_
    have mem := staged hy
    have cells : (rectangle t.1 0 128 512 = []) = False := eq_false fun h => by
      have : Loc.cell t.1 0 (0+0) ∈ rectangle t.1 0 128 512 := mem_rectangle.2 ⟨0, by decide, 0, by decide, rfl⟩
      rw [h] at this; cases this
    rw [Exec.fp, ev] at none
    cases b <;> simp only [Beat.tail, barEvs, Tree.allocTail] at mem <;> (try split at mem) <;> simp at mem <;>
      (try rcases mem with rfl | rfl | rfl | rfl | rfl) <;> (try rcases mem with rfl | rfl) <;> (try subst mem) <;> simp only [Ev.fp, cells, reduceCtorEq] at none <;> cases none

end Ledger
end Paths

/-- **The window.** Every update of an mbarrier waits for its phase. -/
theorem phase (h : Setup k d) (hc : ∀ H : History k d, (walks h).toPaths.Checked H) (H : History k d) (he : (k.prog d).Executes H.runs H.X) (_ : (k.prog d).Runs H.runs) : ¬H.X.UnwaitedPhase := by
  obtain ⟨hh, -⟩ := Paths.Checked.halts (hc H) he
  obtain ⟨L⟩ := Paths.Halt.ledger hh (walks_kept h).root
  exact L.in_phase (walks_kept h) fun t i => .all he t i

/-- **No byte.** An access of an empty footprint is ordinary, and nothing is owed for it. -/
theorem empty (h : Setup k d) (hc : ∀ H : History k d, (walks h).toPaths.Checked H) (H : History k d) (he : (k.prog d).Executes H.runs H.X) (_ : (k.prog d).Runs H.runs)
    (fed : H.X.Fed) {e : H.E} (hi : ¬H.X.IsInit e) (hm : H.X.IsMemOp e) (none : H.X.fp e = []) : H.X.Data e ∧ (H.X.Writes e → (H.X.wv e).owed = false) := by
  obtain ⟨hh, -⟩ := Paths.Checked.halts (hc H) he
  obtain ⟨L⟩ := Paths.Halt.ledger hh (walks_kept h).root
  exact L.empty (walks_kept h) (fun t i => .all he t i) fed hi hm none

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.phase
#print axioms Lachesis.GatedDelta.empty
