import Kernels.GatedDelta.WordsBar
import Kernels.GatedDelta.Script
import Kernels.GatedDelta.JournalOfWord
import Proofs.Kit.Warp.Protect

/-! # The places that a history uses, and the simplest of them

An access of the block is to a buffer, to the host's memory, to an
argument, or to one of the words by which the block is synchronized.
The barriers and the meetings are resources, and the arguments are only
read. -/

namespace Lachesis.GatedDelta
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded}


namespace Paths
variable {P : Paths k d} {H : History k d} {h : ∀ t, P.Halt H t} {bs bt : Nat → Nat → List Beat}

/-- What an event does to the host's memory: an access of its thread, or of a unit that the thread's record issues. -/
inductive Uses (H : History k d) (t : Thread k) (i : Nat) (e : H.E) : Prop
  | own {p : Nat} {a : Access Loc Empty .thread} (ev : H.X.ev e = .own t (t, i) p (.acc a)) (is : mild a.op = true) (host : Host t a.op a.fp)
  | unit {s : H.E} {b : Access Loc H.E .unit} {y : Ev Loc} (ev : H.X.ev e = .unit s b) (from_ : H.X.ev s = .own t (t, i) 0 y) (is : mild b.op = true) (host : Host t b.op b.fp)

namespace Ledger
variable (L : Ledger h bs) {e : H.E} {l : Loc}

include L in
/-- The places of the events. An argument is only read. -/
theorem place (kept : P.Kept bt) (all : ∀ t i, H.Here t i) (hl : H.X.In e l) (hi : ¬H.X.IsInit e) : GatedDelta.Data l ∨ ((∃ n o, l = .heap n o) ∧ ∃ t i, Uses H t i e) ∨ ((∃ i < 31, ∃ o, l = .byte (parName i) none o) ∧ H.X.Data e ∧ ¬H.X.Writes e) ∨
    ∃ t : Thread k, (∃ m, l = .meet t.1 (wp t) full m) ∨ (∃ z : Bar, l = .bar t.1 z.id) ∨ l = .alloc t.1 1 ∨ l = .wg t.1 (wp t / 4) ∨ l ∈ handle t.1 ∨ ∃ w ∈ seeds, l ∈ mb t.1 w.off := by
  have calm {w : Bool} (c : Calm w l) (r : w = false → H.X.Data e ∧ ¬H.X.Writes e) : GatedDelta.Data l ∨ ((∃ n o, l = .heap n o) ∧ ∃ t i, Uses H t i e) ∨
      (∃ i < 31, ∃ o, l = .byte (parName i) none o) ∧ H.X.Data e ∧ ¬H.X.Writes e := by
    cases l with
    | byte v p o =>
      rcases p with _ | ⟨_, _ | _⟩
      · obtain ⟨rfl, i, hi, rfl⟩ := c; exact .inr (.inr ⟨⟨i, hi, o, rfl⟩, r rfl⟩)
      · exact .inl c
      · exact c.elim
    | cell => exact .inl trivial
    | _ => exact c.elim
  have aside {p : Perf} {R : Type} {t : Thread k} {op : _root_.Lachesis.Op R p} {fp : List Loc} (c : Aside t op fp) (hl : l ∈ fp) (u : Host t op fp → ∃ t i, Uses H t i e) (r : op.writes = false → H.X.Data e ∧ ¬H.X.Writes e) := c.elim (fun c => calm (c.2 l hl) r) fun c => .inr (.inl ⟨c.heap hl, u c⟩)
  have wide {A B C D : Prop} (h : A ∨ B ∨ C) : A ∨ B ∨ C ∨ D := h.imp_right (.imp_right .inl)
  obtain ⟨t, i, x, hx, K⟩ := L.kind hi
  have mark {op : MbOp} (tk : x.act.tick = some op) : (Halt.journal h kept t.1).markAt t i op := ⟨rfl, _, (hx.mark (all t i)).2.1, tk⟩
  have only {A B C D : Prop} (h : D) : A ∨ B ∨ C ∨ D := .inr (.inr (.inr h))
  cases K with
  | own ev is =>
    rename_i y
    have hl := hl; rw [Exec.In, Exec.fp, ev] at hl
    cases y with
    | acc a =>
      refine wide (aside is.2 hl (fun c => ⟨t, i, .own ev is.1 c⟩) fun w => ?_)
      obtain ⟨fp, op⟩ := a
      obtain ⟨m, -⟩ := is
      cases op with
      | read s u v => cases s <;> cases u <;> first | exact ⟨.read ev, by simp [Exec.Writes, Exec.acc?, ev, Op.writes]⟩ | cases m
      | nc => cases m
      | _ => first | cases w | cases m
    | meet => exact is.elim
    | _ => simp [Ev.fp] at hl
  | unit ev from_ is =>
    rename_i s b y
    have hl := hl; rw [Exec.In, Exec.fp, ev] at hl
    refine wide (aside is.2 hl (fun c => ⟨t, i, .unit ev from_ is.1 c⟩) fun w => ?_)
    obtain ⟨fp, op⟩ := b
    obtain ⟨m, -⟩ := is
    cases op with
    | read s u v => cases s <;> cases u <;> first | exact ⟨.unit_read ev, by simp [Exec.Writes, Exec.acc?, ev, Op.writes]⟩ | cases m
    | _ => first | cases w | cases m
  | meet ev is =>
    rw [Exec.In, Exec.fp, ev] at hl
    obtain ⟨m, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ := is <;> simp [Ev.fp] at hl <;> exact only ⟨t, .inl ⟨m, hl⟩⟩
  | handle _ _ _ ev => rw [Exec.In, Exec.fp, ev] at hl; exact only ⟨t, .inr (.inr (.inr (.inr (.inl hl))))⟩
  | seed hw ev => rw [Exec.In, Exec.fp, ev] at hl; exact only ⟨t, .inr (.inr (.inr (.inr (.inr ⟨_, hw, hl⟩))))⟩
  | test tick hn =>
    obtain ⟨_, ev⟩ := (hx.record tick).test hn; rw [Exec.In, Exec.fp, ev] at hl
    exact only ⟨t, .inr (.inr (.inr (.inr (.inr ⟨_, mem_seeds _ (Protocol.Journal.present.live (J := Halt.journal h kept t.1) (.inr (.inr ⟨_, _, t, i, mark tick, hn⟩))).1, hl⟩))))⟩
  | @mark op tick hn =>
    rw [Exec.In, fp_mark (hx.record tick) hn] at hl
    refine only ⟨t, .inr (.inr (.inr (.inr (.inr ⟨_, mem_seeds _ (Protocol.Journal.present.live (J := Halt.journal h kept t.1) ?_).1, hl⟩))))⟩
    cases op with
    | wait => exact .inr (.inl ⟨_, _, t, i, mark tick, hn⟩)
    | arrive => exact .inl ⟨_, _, _, t, i, mark tick, hn⟩
  | @tail b p y is ev at_ =>
    obtain ⟨j, v, hy, -⟩ := at_
    rw [Exec.In, Exec.fp, ev] at hl
    have mem : y ∈ (b.tail t x.m x.told v).flatten := by
      obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hy
      exact List.mem_flatten.2 ⟨st, List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩
    cases b with
    | bar z =>
      simp [Beat.tail, barEvs] at mem
      rcases mem with rfl | rfl <;> simp [Ev.fp] at hl <;> exact only ⟨t, .inr (.inl ⟨z, hl⟩)⟩
    | take =>
      simp only [Beat.tail, Tree.allocTail] at mem
      split at mem <;> simp at mem
      · rcases mem with rfl | rfl | rfl | rfl | rfl
        · simp [Ev.fp] at hl; exact only ⟨t, .inr (.inr (.inl hl))⟩
        · simp only [Ev.fp] at hl; obtain ⟨_, _, _, _, e⟩ := mem_rectangle.1 hl; subst e; exact .inl trivial
        · exact only ⟨t, .inr (.inr (.inr (.inr (.inl hl))))⟩
        · simp [Ev.fp] at hl; exact only ⟨t, .inl ⟨_, hl⟩⟩
        · simp [Ev.fp] at hl; exact only ⟨t, .inl ⟨_, hl⟩⟩
      · subst mem; simp [Ev.fp] at hl; exact only ⟨t, .inl ⟨_, hl⟩⟩
    | free =>
      simp only [Beat.tail] at mem
      split at mem <;> simp at mem
      rcases mem with rfl | rfl
      · simp [Ev.fp] at hl; exact only ⟨t, .inr (.inr (.inl hl))⟩
      · simp only [Ev.fp] at hl; obtain ⟨_, _, _, _, e⟩ := mem_rectangle.1 hl; subst e; exact .inl trivial
    | give => simp only [Beat.tail] at mem; split at mem <;> simp at mem; subst mem; simp [Ev.fp] at hl; exact only ⟨t, .inr (.inr (.inl hl))⟩
    | regs => simp [Beat.tail] at mem; subst mem; simp [Ev.fp] at hl; exact only ⟨t, .inr (.inr (.inr (.inl hl)))⟩
    | _ => simp [Beat.tail] at mem

include L in
/-- **A barrier's word is used well.** -/
theorem protect_bar (fit : Members bs) {done : Prop} (c : Nat) (z : Bar) : H.X.Protected (.bar c z.id) done := by
  obtain ⟨_, _, _, _, _, _, _, space, _⟩ := id H.graph
  have R := L.bar_rules fit (z := z) c
  have arr {e m p} (h : (L.plan z c).arr () m p e) : ∃ t q x, H.X.ev e = .own t q 2 (arrival z c x) := by obtain ⟨t, i, x, -, -, e⟩ := h; exact ⟨t, _, x, e⟩
  have wait {e m} (h : (L.plan z c).wait () m e) : ∃ t q x, H.X.ev e = .own t q 3 (passage z c x) := by obtain ⟨t, i, x, -, e⟩ := h; exact ⟨t, _, x, e⟩
  have mode {e : H.E} (hi : ¬H.X.IsInit e) (hl : H.X.In e (.bar c z.id)) : H.X.Reads e ∧ H.X.obj e = true ∧ H.X.fp e = [.bar c z.id] := by
    rcases L.bar_use fit hl hi with ⟨m, p, h⟩ | ⟨m, h⟩
    · obtain ⟨_, _, _, ev⟩ := arr h
      exact ⟨by simp [Exec.Reads, Exec.acc?, ev, arrival, Op.reads], by simp [Exec.obj, Exec.acc?, ev, arrival, Op.obj, Upd.obj], by simp [Exec.fp, ev, arrival, Ev.fp]⟩
    · obtain ⟨_, _, _, ev⟩ := wait h
      exact ⟨by simp [Exec.Reads, Exec.acc?, ev, passage, Op.reads], by simp [Exec.obj, Exec.acc?, ev, passage, Op.obj, Cond.obj], by simp [Exec.fp, ev, passage, Ev.fp]⟩
  refine .resource (by rw [space]; rfl) (fun _ hi hl => ⟨(mode hi hl).1, (mode hi hl).2.1⟩)
    (fun _ _ hi hj hl hl' => .inr ⟨(mode hi hl).2.1, (mode hj hl').2.1, fun l => by rw [Exec.In, Exec.In, (mode hi hl).2.2, (mode hj hl').2.2]⟩) (fun {e} hi hl => ?_) fun _ a hw hi hl _ => ?_
  · rcases L.bar_use fit hl hi with ⟨m, p, h⟩ | ⟨m, h⟩
    · exact ((R.good H.ok e).arr h).defined
    · obtain ⟨_, _, x, ev⟩ := wait h
      have : Acquire H.X e (.past (x.told.own 2).phase) := ⟨_, _, _, _, _, _, ev⟩
      exact (this.returns H.ok).defined
  · rcases L.bar_use fit hl hi with ⟨m, p, h⟩ | ⟨m, h⟩
    · obtain ⟨m', S, hh⟩ := ((R.good H.ok a).arr h).history
      rw [hh.value]; rfl
    · obtain ⟨_, _, _, ev⟩ := wait h; simp [Exec.Writes, Exec.acc?, ev, passage, Op.writes] at hw

include L in
/-- **An argument's byte is used well.** -/
theorem protect_arg (kept : P.Kept bt) (he : (k.prog d).Executes H.runs H.X) {i o : Nat} (hi : i < 31) : H.X.Protected (.byte (parName i) none o) ((k.prog d).Complete H.runs) := by
  have s := H.setup
  obtain ⟨v, hv⟩ : ∃ v, pars[i]? = some v := ⟨_, List.getElem?_eq_getElem (show i < pars.length from hi)⟩
  obtain ⟨-, name, -⟩ := par_shape i hi v hv
  refine he.read_only H.ok ⟨k.arg i / 256 ^ o % 256, ?_⟩ ?_ fun {e} ni hl => ?_
  · rw [← name]
    exact KLaunch.init_arg s.admits (by rw [s.params]; decide +kernel) (by rw [s.params]; exact hv) o
  · rw [he.space, ← name, show ∀ l, (k.prog d).space (host := ({} : HostProgram Nat Loc)) l = d.V.spaceOf l from fun _ => rfl, Warp.param_space (by rw [s.params]; exact List.mem_of_getElem? hv) o]
    simp
  · rcases L.place kept (.all he) hl ni with c | ⟨⟨_, _, c⟩, -⟩ | ⟨-, r⟩ | ⟨t, ⟨_, c⟩ | ⟨_, c⟩ | c | c | c | ⟨_, -, c⟩⟩
    · exact c.elim
    · cases c
    · exact r
    · cases c
    · cases c
    · cases c
    · cases c
    · obtain ⟨_, -, c⟩ := List.mem_map.1 c; simp [sm] at c
    · obtain ⟨_, _, c⟩ := mb_mem.1 c; simp [sm] at c

end Ledger
end Paths
end Lachesis.GatedDelta
