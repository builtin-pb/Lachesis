import Kernels.Sampler.Lockstep.Step
import Proofs.Kit.Memory

/-! # The events of a view, and which write a load of a round reads -/
namespace Lachesis.Lockstep
open Front Exec Phased

/-- An operation of a data access's kind. -/
inductive Does : Op Empty .thread → Kind → Prop
  | read (v) : Does (.read .weak .ret v) .read
  | write (n) : Does (.write .weak n) (.write n)
  | atom (o xs k u) : Does (.rmw (.strong (.relaxed, .relaxed) .gpu) (.atom o xs k) (some .ret) u) (.atom (o, xs) k)

variable {ℓ : KLaunch} {d : KDecoded}

/-- A plain kernel's barrier is the whole CTA's. -/
theorem bar_at (plain : Plain d) {pc : Nat} {b n f} (hc : d.body[pc]? = some (none, .bar b n f)) : BarAt d pc := by
  have ok := plain.at_ hc
  simp only [lineOk] at ok
  split at ok <;> simp_all [BarAt]

/-- A step at a barrier's line is a barrier's record or fails. -/
theorem bar_line {c t : Nat} {s z : TState Reg} {r : StepOut Loc} (h : Valid (ℓ.env d c t) s r z) (hc : BarAt d s.pc)
    (hf : r.fails = false) : r.isBar = true := by
  rcases barSync_step (env := ℓ.env d c t) hc rfl h with ⟨ins, u0, w0, u, w, -, rfl, -⟩ | ⟨ins, -, rfl, -⟩
  · rfl
  · cases hf

/-- A record that stays in its phase and is not its thread's last is at no barrier's line. -/
theorem tape_free {t : Thread ℓ} {rs : List (StepOut Loc)} (x : Track ((ℓ.prog d).env t) rs) {i : Nat} {r r' : StepOut Loc}
    (plain : Plain d) (hr : rs[i]? = some r) (hr' : rs[i + 1]? = some r') (same : rnd rs i = rnd rs (i + 1)) (b n f) :
    ((ℓ.prog d).env t).code[(x.st i).pc]? ≠ some (none, .bar b n f) := by
  intro hc
  have hc : ((ℓ.prog d).env t).code[(x.st i).pc]? = _ := bar_at plain hc
  -- a barrier that fails is not passed
  have live : (x.st (i+1)).pc < ((ℓ.prog d).env t).code.length := by
    rcases x.step hr' with hv | ⟨_, _, _, _, h, _⟩
    · obtain ⟨_, _, h⟩ := stands hv
      exact (List.getElem?_eq_some_iff.mp h).1
    · exact (List.getElem?_eq_some_iff.mp h).1
  rcases x.step hr with hv | ⟨_, _, _, _, hs, eq, _⟩
  swap
  · cases hc.symm.trans hs
    exact (Nat.ne_of_lt live) (congrArg TState.pc eq)
  rcases barSync_step hc rfl hv with ⟨ins, u0, w0, u, w, -, rfl, -⟩ | ⟨ins, -, -, hz⟩
  · have := rnd_succ hr
    rw [ite_eq_left (show StepOut.isBar _ = true from rfl)] at this
    omega
  rw [hz] at live
  exact lt_irrefl _ live

theorem tape_may {t : Thread ℓ} {rs : List (StepOut Loc)} (x : Track ((ℓ.prog d).env t) rs) (plain : Plain d)
    {ok : TState Reg → StepOut Loc → Prop} (hok : ∀ i r, rs[i]? = some r → ok (x.st i) r) {free : Bool} {b j : Nat}
    {r : StepOut Loc} {fp : List Loc} {k : Kind} {l : Loc} (le : b ≤ j) (same : free = true → rnd rs b = rnd rs j)
    (hr : rs[j]? = some r) (ha : Acc r fp k) (hk : k ≠ .read) (hl : l ∈ fp) :
    May ok ((ℓ.prog d).env t) free (x.st b) l := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction m generalizing b with
  | zero => exact .here (hok _ _ hr) ((x.step hr).valid ha.ne) ha hk hl
  | succ m ih =>
    have lt := (List.getElem?_eq_some_iff.mp hr).1
    have hb := List.getElem?_eq_getElem (l := rs) (show b < rs.length by omega)
    have hb' := List.getElem?_eq_getElem (l := rs) (show b + 1 < rs.length by omega)
    have h1 := rnd_le_succ rs b
    have h2 := rnd_mono rs (show b + 1 ≤ b + 1 + m by omega)
    have near : free = true → rnd rs b = rnd rs (b + 1) ∧ rnd rs (b + 1) = rnd rs (b + 1 + m) := fun hf => by
      have := same hf
      rw [show b + (m + 1) = b + 1 + m by omega] at this
      omega
    exact .later (hok _ _ hb) (x.step hb) (fun hf => tape_free x plain hb hb' (near hf).1)
      (ih (b := b + 1) (fun hf => (near hf).2) (by rw [← hr]; congr 1; omega))

namespace View
variable (v : View ℓ d) (plain : Plain d) {t : Thread ℓ} {i j n : Nat} {e w w' : v.E} {fp : List Loc} {k : Kind} {l : Loc}
  {r : StepOut Loc}

/-- Event `e` is an access of record `i` of thread `t`: of the bytes `fp`, of kind `k`. -/
structure Access (e : v.E) (t : Thread ℓ) (i : Nat) (fp : List Loc) (k : Kind) : Prop where
  acc : ∃ r, (v.rs t)[i]? = some r ∧ Acc r fp k
  ev : ∃ op, v.G.ev e = .own t (t, i) 0 (.acc ⟨fp, op⟩) ∧ Does op k
  near : ∀ l ∈ fp, Near t.1 l
  fits : (∀ n, k = .write n → n < 2 ^ (8 * fp.length)) ∧ ∀ x m, k = .atom x m → fp.length = m
  open_ : k ≠ .read → ∀ l ∈ fp, d.V.spaceOf l ≠ .param

/-- Record `i` of thread `t` writes byte `l`. -/
def Wrote (t : Thread ℓ) (i : Nat) (l : Loc) : Prop := ∃ r fp k, (v.rs t)[i]? = some r ∧ Acc r fp k ∧ k ≠ .read ∧ l ∈ fp

namespace Access
variable {v}
theorem wrote (h : v.Access e t i fp k) (hk : k ≠ .read) (hl : l ∈ fp) : v.Wrote t i l :=
  let ⟨r, hr, ha⟩ := h.acc; ⟨r, fp, k, hr, ha, hk, hl⟩
theorem fp_eq (h : v.Access e t i fp k) : v.G.fp e = fp := by
  obtain ⟨op, h', -⟩ := h.ev; simp [Exec.fp, h', Ev.fp]
theorem writes (h : v.Access e t i fp k) : v.G.Writes e ↔ k ≠ .read := by
  obtain ⟨op, h', hd⟩ := h.ev; cases hd <;> simp [Exec.Writes, Exec.acc?, h', Op.writes, Op.mapR]
theorem reads (h : v.Access e t i fp k) : v.G.Reads e ↔ ∀ n, k ≠ .write n := by
  obtain ⟨op, h', hd⟩ := h.ev; cases hd <;> simp [Exec.Reads, Exec.acc?, h', Op.reads, Op.mapR]
theorem memOp (h : v.Access e t i fp k) : v.G.IsMemOp e := by
  by_cases hk : k = .read
  · exact .inl (h.reads.mpr (by rintro n rfl; cases hk))
  · exact .inr (h.writes.mpr hk)
theorem not_init (h : v.Access e t i fp k) : ¬v.G.IsInit e := by
  obtain ⟨op, h, -⟩ := h.ev; rintro ⟨_, _, h'⟩; rw [h] at h'; cases h'
theorem proxy (h : v.Access e t i fp k) : v.G.proxy e = .generic := by
  obtain ⟨op, ev, hd⟩ := h.ev; cases hd <;> simp [Exec.proxy, ev]
theorem turn (h : v.Access e t i fp k) : v.turn e = rnd (v.rs t) i := by
  obtain ⟨op, h, -⟩ := h.ev; exact v.turn_own h
theorem mem (h : v.Access e t i fp k) : v.G.In e l ↔ l ∈ fp := by rw [Exec.In, h.fp_eq]
theorem off (h : v.Access e t i fp k) : v.G.OffWords (fun c => .bar c 0) e := by
  intro u hu
  rcases h.near _ (h.mem.mp hu) with h | ⟨_, _, h⟩ <;> simp at h
theorem cta (h : v.Access e t i fp k) : v.G.ctaOf e = t.1 := by
  obtain ⟨op, h', -⟩ := h.ev; simp [Exec.ctaOf, Exec.thOf, h', v.cta]
end Access

include plain in
theorem access_of {t : Thread ℓ} {i : Nat} {op : Op Empty .thread}
    (he : v.G.ev e = .own t (t, i) 0 (.acc ⟨fp, op⟩)) (hr : (v.rs t)[i]? = some r) {st : List (Ev Loc)} (hs : st ∈ r.own)
    (hm : Ev.acc ⟨fp, op⟩ ∈ st) (hd : Does op k) : v.Access e t i fp k := by
  have sh := v.shape plain hr
  have ha : Acc r fp k := by cases hd <;> [exact ⟨st, hs, _, _, hm⟩; exact ⟨st, hs, _, hm⟩; exact ⟨st, hs, _, _, hm⟩]
  cases sh with
  | data h =>
    cases List.mem_singleton.mp hs
    have := h _ hm
    refine ⟨⟨_, hr, ha⟩, ⟨op, he, hd⟩, ?_, ?_, ?_⟩
    · cases hd <;> cases this <;> assumption
    · cases hd <;> cases this <;> simp_all
    · cases hd <;> cases this <;> simp_all
  | _ => cases k <;> simp [Acc, StepOut.fail, meetRec, barRec] at ha

/-- An access a record makes is an operation of the record's one stage. -/
theorem _root_.Lachesis.Lockstep.Acc.does {V : Vars} {env : Env Reg Loc} {c m pc : Nat} (sh : Shape V env c m pc r) (ha : Acc r fp k) :
    ∃ es op, r.own = [es] ∧ Ev.acc ⟨fp, op⟩ ∈ es ∧ Does op k ∧ ∀ sem w, Ev.acc ⟨fp, .read sem .ret w⟩ ∈ es → sem = .weak := by
  cases sh with
  | @data es h =>
    have weak {fp sem w} (hm : Ev.acc ⟨fp, .read sem .ret w⟩ ∈ es) : sem = .weak := by cases h _ hm; rfl
    cases k <;> obtain ⟨st, hs, _, hm⟩ := ha <;> cases List.mem_singleton.mp hs
    · obtain ⟨_, hm⟩ := hm; cases h _ hm; exact ⟨_, _, rfl, hm, .read _, fun _ _ => weak⟩
    · cases h _ hm; exact ⟨_, _, rfl, hm, .write _, fun _ _ => weak⟩
    · obtain ⟨_, hm⟩ := hm; cases h _ hm; exact ⟨_, _, rfl, hm, .atom _ _ _ _, fun _ _ => weak⟩
  | _ => cases k <;> simp [Acc, StepOut.fail, meetRec, barRec] at ha

include plain in
/-- An access of a record all of whose events are in view is an event. -/
theorem access (hr : (v.rs t)[i]? = some r) (ha : Acc r fp k) (live : i < v.front t) : ∃ e, v.Access e t i fp k := by
  obtain ⟨es, op, hs, hm, hd, -⟩ := ha.does (v.shape plain hr)
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
  obtain ⟨e, -, ev⟩ := v.event (k := 0) (j := j) hr (by rw [hs]; exact hj) live
  exact ⟨e, v.access_of plain ev hr (hs ▸ List.mem_singleton_self _) hm hd⟩

include plain in
/-- A load of one, too, which returns what the event does. -/
theorem loaded (hr : (v.rs t)[i]? = some r) {st : List (Ev Loc)} (hst : st ∈ r.own) {sem : Strength Rd} {w : Val}
    (hm : Ev.acc ⟨fp, .read sem .ret w⟩ ∈ st) (live : i < v.front t) : ∃ e, v.Access e t i fp .read ∧ v.G.rv e = w := by
  obtain ⟨es, -, hs, -, -, weak⟩ := Acc.does (fp := fp) (k := .read) (v.shape plain hr) ⟨st, hst, _, _, hm⟩
  obtain rfl : st = es := by simpa [hs] using hst
  obtain rfl := weak _ _ hm
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
  obtain ⟨e, -, ev⟩ := v.event (k := 0) (j := j) hr (by rw [hs]; exact hj) live
  exact ⟨e, v.access_of plain ev hr hst hm (.read w), by simp [Exec.rv, Exec.acc?, ev, Op.mapR]⟩

/-- An access of an object's word: a meeting's arrival or wait, or the barrier's. -/
inductive Word (e : v.E) (t : Thread ℓ) : Prop
  | arrive {q k μ m u} : v.G.ev e = .own t q k (.acc ⟨[.meet t.1 (t.2.val / 32) μ m], .rmw .weak .rendezvousArrive none u⟩) → Word e t
  | wait {q k μ m n u} : v.G.ev e = .own t q k (.acc ⟨[.meet t.1 (t.2.val / 32) μ m], .read .weak (.wait (.reached n)) u⟩) → Word e t
  | bar {q k u} : v.G.ev e = .own t q k (.acc ⟨[.bar t.1 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0
      (count ℓ) (heavy ℓ d t)) none u⟩) → Word e t
  | past {q k n u} : v.G.ev e = .own t q k (.acc ⟨[.bar t.1 0], .read (.strong .acquire .cta) (.wait (.past n)) u⟩) → Word e t

include plain in
/-- **Every event**: initial, an access of data, an access of an object's word, or none that touches memory. -/
theorem events (e : v.E) (no : ∀ t q k, v.G.ev e ≠ .own t q k .fail) : (∃ l, v.G.ev e = .init l (ℓ.init d l)) ∨ (∃ t i fp k, v.Access e t i fp k) ∨ (∃ t, v.Word e t) ∨
    ∃ t q k, (∃ μ m o ins, v.G.ev e = .own t q k (.meet (.meet t.1 (t.2.val / 32) μ m) o ins)) ∨ v.G.ev e = .own t q k .exit := by
  rcases v.kinds plain e with h | ⟨t, q, k, x, he⟩
  · exact .inl h
  right
  obtain ⟨i, j, r, rfl, -, hr, hx⟩ := v.place he
  have sh := v.shape plain hr
  cases sh with
  | quiet => simp at hx
  | exit =>
    rcases k with _ | k <;> rcases j with _ | j <;> simp at hx
    subst hx; exact .inr (.inr ⟨_, _, _, .inr he⟩)
  | data hd =>
    rcases k with _ | k <;> simp at hx
    have mem := List.mem_of_getElem? hx
    left
    cases hd _ mem with
    | read near => exact ⟨t, i, _, _, v.access_of plain he hr (List.mem_singleton_self _) mem (.read _)⟩
    | write near => exact ⟨t, i, _, _, v.access_of plain he hr (List.mem_singleton_self _) mem (.write _)⟩
    | atom near => exact ⟨t, i, _, _, v.access_of plain he hr (List.mem_singleton_self _) mem (.atom _ _ _ _)⟩
  | meet =>
    rcases k with _ | _ | k <;> rcases j with _ | _ | j <;> simp [meetRec] at hx <;> subst hx
    · exact .inr (.inr ⟨_, _, _, .inl ⟨_, _, _, _, he⟩⟩)
    · exact .inr (.inl ⟨t, .arrive he⟩)
    · exact .inr (.inl ⟨t, .wait he⟩)
  | bad | short | failed =>
    rcases k with _ | _ | _ | k <;> rcases j with _ | _ | j <;> simp [StepOut.fail, meetRec] at hx <;> subst hx
    all_goals first
      | exact (no _ _ _ he).elim
      | exact .inr (.inr ⟨_, _, _, .inl ⟨_, _, _, _, he⟩⟩)
      | exact .inr (.inl ⟨t, .arrive he⟩)
      | exact .inr (.inl ⟨t, .wait he⟩)
  | bar =>
    rcases k with _ | _ | _ | _ | k <;> rcases j with _ | _ | j <;> simp [barRec] at hx <;> subst hx
    · exact .inr (.inr ⟨_, _, _, .inl ⟨_, _, _, _, he⟩⟩)
    · exact .inr (.inl ⟨t, .arrive he⟩)
    · exact .inr (.inl ⟨t, .wait he⟩)
    · exact .inr (.inl ⟨t, .bar he⟩)
    · exact .inr (.inl ⟨t, .past he⟩)

theorem Word.obj {v : View ℓ d} {e : v.E} {t : Thread ℓ} (h : v.Word e t) : v.G.obj e = true ∧
    ∃ l, v.G.fp e = [l] ∧ d.V.spaceOf l = .res ∧ (∀ c, ¬Near c l) ∧ v.G.thOf e = some t := by
  cases h with
  | arrive h | wait h | bar h | past h =>
    refine ⟨by simp [Exec.obj, Exec.acc?, h, Op.obj, Op.mapR, Upd.obj, Cond.obj], _, by rw [Exec.fp, h]; rfl, rfl,
      fun c hn => ?_, by simp [Exec.thOf, h]⟩
    rcases hn with h | ⟨_, _, h⟩ <;> simp at h

/-- The word it is at, which is no data. -/
theorem Word.word {v : View ℓ d} {e : v.E} {t : Thread ℓ} {l : Loc} (h : v.Word e t) (hl : v.G.In e l) :
    v.G.fp e = [l] ∧ d.V.spaceOf l = .res ∧ ∀ c, ¬Near c l := by
  obtain ⟨-, l', fp, sp, far, -⟩ := h.obj
  obtain rfl : l = l' := by simpa [Exec.In, fp] using hl
  exact ⟨fp, sp, far⟩

include plain in
/-- An event at a byte of data is initial or an access. -/
theorem data (h : v.G.In e l) (hl : ∃ c, Near c l) : (∃ l, v.G.ev e = .init l (ℓ.init d l)) ∨ ∃ t i fp k, v.Access e t i fp k := by
  rcases v.events plain e (fun t q k he => by simp [Exec.In, Exec.fp, he, Ev.fp] at h) with h' | h' | ⟨t, w⟩ | ⟨t, q, k, ⟨_, _, _, _, h'⟩ | h'⟩
  · exact .inl h'
  · exact .inr h'
  · exact ((w.word h).2.2 _ hl.choose_spec).elim
  · obtain ⟨c, hn | ⟨_, _, hn⟩⟩ := hl <;> simp [Exec.In, Exec.fp, h', Ev.fp] at h <;> subst h <;> simp at hn
  · simp [Exec.In, Exec.fp, h', Ev.fp] at h

/-- A write that is initial or made by CTA `c` before round `n`. -/
def Past (c n : Nat) (w : v.E) (l : Loc) : Prop :=
  v.G.Writes w ∧ v.G.In w l ∧ (v.G.IsInit w ∨ ∃ t i fp k, v.Access w t i fp k ∧ t.1.val = c ∧ rnd (v.rs t) i < n)

include plain in
theorem cause (ha : v.Access e t i fp k) {t' : Thread ℓ} {j : Nat} {fp' : List Loc} {k' : Kind} (hb : v.Access w t' j fp' k')
    (hc : t.1 = t'.1) (lt : rnd (v.rs t) i < rnd (v.rs t') j) : v.G.Cause e w := by
  obtain ⟨_, ea, -⟩ := id ha.ev
  obtain ⟨_, eb, -⟩ := id hb.ev
  exact (v.rounds plain).cause v.admitted ea eb ha.memOp hb.memOp ha.off hb.off (by rw [v.cta, v.cta, hc])
    (by rw [ha.turn, hb.turn]; exact lt) ha.proxy hb.proxy

include plain in
/-- **A load reads a past write no other past write covers.** -/
theorem source (he : v.Access e t i fp .read) (hl : l ∈ fp) (hrf : v.G.rf w l e)
    (quiet : ∀ t' j, t'.1 = t.1 → (t' = t → j ≤ i) → rnd (v.rs t') j = rnd (v.rs t) i → ¬v.Wrote t' j l)
    (apart : ∀ t' j, t'.1 ≠ t.1 → ¬v.Wrote t' j l) :
    v.Past t.1 (rnd (v.rs t) i) w l ∧ ∀ w', v.Past t.1 (rnd (v.rs t) i) w' l → ¬v.G.co w w' := by
  obtain ⟨hw, -, hwl, -⟩ := v.admitted.wf.rf_wf w l e hrf
  constructor
  · refine ⟨hw, hwl, ?_⟩
    rcases v.data plain hwl ⟨_, he.near l hl⟩ with ⟨l', h⟩ | ⟨t', j, fp', k', ha⟩
    · exact .inl ⟨_, _, h⟩
    right
    have wr := ha.wrote (ha.writes.mp hw) (ha.mem.mp hwl)
    have hc : t'.1 = t.1 := by_contra fun h => apart t' j h wr
    refine ⟨t', j, fp', k', ha, by rw [hc], ?_⟩
    by_contra! big
    rcases big.lt_or_eq with lt | eq
    · exact v.admitted.not_cause_rf hrf (v.cause plain he ha hc.symm lt)
    refine quiet t' j hc (fun same => ?_) eq.symm wr
    subst same
    by_contra! later
    obtain ⟨_, h1, d1⟩ := he.ev
    obtain ⟨_, h2, d2⟩ := ha.ev
    have hro := v.index.part.events
    obtain ⟨_, -, -, -, hro, -⟩ := hro
    exact v.admitted.not_cause_rf hrf (cause_of_po hro h1 h2 (.inl later) (by cases d1 <;> simp) (by cases d2 <;> simp))
  · rintro w' ⟨hw', hl', hp⟩ hco
    rcases hp with hi | ⟨t', j, fp', k', ha, hc, lt⟩
    · have hne : w ≠ w' := by rintro rfl; exact v.admitted.wf.co_irrefl _ hco
      exact v.admitted.co_cycle hco (v.admitted.wf.co_init w' w hi hw ⟨l, hl', hwl⟩ hne.symm)
    · have hne : w' ≠ e := by rintro rfl; exact he.writes.mp hw' rfl
      have hne' : w' ≠ w := by rintro rfl; exact v.admitted.wf.co_irrefl _ hco
      exact v.admitted.co_cycle hco (v.admitted.co_of_cause_rf hrf hw' hl' hne' hne
        (v.cause plain ha he (Fin.ext hc) lt))

end View
end Lachesis.Lockstep
