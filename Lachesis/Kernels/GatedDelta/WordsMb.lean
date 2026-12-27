import Kernels.GatedDelta.WordsPlace

/-! # The bytes of the mbarriers are used well

Each word is set up once, before all else at it. The tests, the waits
and the arrivals after that are steps of one object. -/

namespace Lachesis.GatedDelta
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded}

/-- An update that is defined at a barrier leaves nothing that is owed. -/
theorem mb_owed {x : MbWord} {p : Nat} {v : Val} (h : ((x.mode.upd p).eval v).isSome) : (((x.mode.upd p).eval v).getD v).owed = false := by
  obtain ⟨v', e⟩ := Option.isSome_iff_exists.1 h
  rw [e]
  have step {a : Nat} {b : Int} (e : Upd.mbStep a b v = some v') : v'.owed = false := by
    cases v <;> simp [Upd.mbStep] at e
    obtain ⟨-, rfl⟩ := e; rfl
  unfold MbWord.mode Mode.upd at e
  split at e
  · split_ifs at e <;> exact step e
  · cases v <;> simp [Upd.eval] at e
    obtain ⟨_, -, rfl⟩ := e; rfl

namespace Paths
variable {P : Paths k d} {H : History k d} {h : ∀ t, P.Halt H t} {bs bt : Nat → Nat → List Beat}

namespace Ledger
variable (L : Ledger h bs) {e : H.E} {l : Loc} {w : MbWord} {c : Fin k.nctas}

/-- An event that sets the word up. -/
def Sets (c : Fin k.nctas) (w : MbWord) (e : H.E) : Prop := ∃ (t : Thread k) (i : Nat) (x : Tree.Item) (q : Thread k × Nat) (p : Nat), t.1 = c ∧ L.At t i x ∧ L.Deed t i x e ∧
  H.X.ev e = .own t q p (.acc ⟨mb c w.off, .fresh w.initial⟩)

theorem mb_use (kept : P.Kept bt) (all : ∀ t i, H.Here t i) (hs : w ∈ seeds) (near : l ∈ mb c w.off) (hl : H.X.In e l) (hi : ¬H.X.IsInit e) :
    (L.Sets c w e ∨ (∃ z, Seed (Halt.journal h kept c) w z) ∧
      ((∃ m, (Halt.journal h kept c).tested w m e) ∨ (∃ m, (Halt.journal h kept c).happened (.wait w m) e) ∨ ∃ m p, (Halt.journal h kept c).happened (.arrive w m p) e)) := by
  obtain ⟨t, i, x, hx, deed⟩ := L.low hl (by obtain ⟨_, _, rfl⟩ := mb_mem.1 near; exact fun c => absurd (c rfl) (by have := (seeds_exact.2.2 w hs).1; have := off_aligned w; omega)) hi
  have tick {op : MbOp} (tk : x.act.tick = some op) (hc : t.1 = c) : (Halt.journal h kept c).markAt t i op := ⟨hc, _, (hx.mark (all t i)).2.1, tk⟩
  have set {w' : MbWord} (hw : w' ∈ seeds) (hc : t.1 = c) {op : MbOp} (tk : x.act.tick = some op) {b : H.E} {p : Nat} {y : Ev Loc} (hb : H.X.ev b = .own t (t, i) p y) :
      ∃ z, Seed (Halt.journal h kept c) w' z := L.seed kept hw hc hb (hx.ahead tk)
  cases deed with
  | @init w' ws lead now next ev =>
    rw [Exec.In, Exec.fp, ev] at hl
    obtain ⟨e1, e2⟩ := off_eq hl near
    obtain rfl := Fin.ext e1
    obtain ⟨ws', e3, -⟩ := L.span ev (i := 0) (Nat.zero_le _) le_rfl
    refine .inl ⟨t, i, x, (t, i), 0, rfl, hx, .init lead now next ev, ?_⟩
    rw [← seed_eq (w := w') ?_ hs e2]; · exact ev
    have : w' ∈ L.left t 0 := by rw [e3, left, now]; simp
    rw [left, L.first] at this
    revert this; dsimp only; split <;> simp
  | start _ _ _ ev =>
    obtain ⟨_, _, rfl⟩ := mb_mem.1 near
    rcases ev with ⟨_, ev⟩ | ⟨_, _, ev⟩ <;> · rw [Exec.In, Exec.fp, ev] at hl; cases List.mem_singleton.1 hl
  | @test w' m tk hn =>
    obtain ⟨_, ev⟩ := (hx.record tk).test hn
    rw [Exec.In, Exec.fp, ev] at hl
    obtain ⟨e1, e2⟩ := off_eq hl near
    have hc := Fin.ext e1
    have T : (Halt.journal h kept c).tested w' m e := ⟨t, i, tick tk hc, hn⟩
    have now : (Halt.journal h kept c).present w' := .inr (.inr ⟨_, _, T⟩)
    obtain rfl := seed_eq (mem_seeds w' now.live.1) hs e2
    exact .inr ⟨set hs hc tk ev, .inl ⟨m, T⟩⟩
  | @mark op tk hn =>
    rw [Exec.In, fp_mark (hx.record tk) hn] at hl
    obtain ⟨e1, e2⟩ := off_eq hl near
    have hc := Fin.ext e1
    have T : (Halt.journal h kept c).happened op e := ⟨t, i, tick tk hc, hn⟩
    obtain ⟨b, p, y, hb, -, -⟩ := Protocol.position_issuer hn
    cases op with
    | wait w' m =>
      have now : (Halt.journal h kept c).present w' := .inr (.inl ⟨_, _, T⟩)
      obtain rfl := seed_eq (mem_seeds w' now.live.1) hs e2
      exact .inr ⟨set hs hc tk hb, .inr (.inl ⟨m, T⟩)⟩
    | arrive w' m p =>
      have now : (Halt.journal h kept c).present w' := .inl ⟨_, _, _, T⟩
      obtain rfl := seed_eq (mem_seeds w' now.live.1) hs e2
      exact .inr ⟨set hs hc tk hb, .inr (.inr ⟨m, p, T⟩)⟩

include h L in
/-- **A byte of an mbarrier is used well.** -/
theorem protect_mb (kept : P.Kept bt) (all : ∀ t i, H.Here t i) {done : Prop} (hs : w ∈ seeds) (near : l ∈ mb c w.off) : H.X.Protected l done := by
  classical
  obtain ⟨_, _, _, _, _, hcta, _, space, home, _⟩ := id H.graph
  have cta (t : Thread k) : H.X.cta t = (t.1 : Nat) := by rw [hcta]; rfl
  have sp : H.X.space l = .shared ∧ H.X.home l = (c : Nat) := by
    obtain ⟨_, _, rfl⟩ := mb_mem.1 near; exact ⟨by rw [space]; rfl, by rw [home]; rfl⟩
  have ok := Halt.sound h kept c
  have use {e : H.E} (hl : H.X.In e l) (hi : ¬H.X.IsInit e) : L.Sets c w e ∨ (∃ z, Seed (Halt.journal h kept c) w z) ∧
      ((∃ m, (Halt.journal h kept c).tested w m e) ∨ (∃ m, (Halt.journal h kept c).happened (.wait w m) e) ∨ ∃ m p, (Halt.journal h kept c).happened (.arrive w m p) e) := L.mb_use kept all hs near hl hi
  have one {a b : H.E} (ha : L.Sets c w a) (hb : L.Sets c w b) : a = b := by
    obtain ⟨t, i, x, q, p, hc, hx, deed, ev⟩ := ha
    obtain ⟨t', i', x', q', p', hc', hx', deed', ev'⟩ := hb
    exact L.seed_once (hc.trans hc'.symm) ev hx deed ev' hx' deed'
  have mode {e : H.E} (r : (∃ m, (Halt.journal h kept c).tested w m e) ∨ (∃ m, (Halt.journal h kept c).happened (.wait w m) e) ∨ ∃ m p, (Halt.journal h kept c).happened (.arrive w m p) e) :
      H.X.Reads e ∧ H.X.obj e = true ∧ H.X.originCta e = c ∧ (∀ x ∈ H.X.acc? e, x.2.defined) ∧ (H.X.wv e).owed = false := by
    rcases r with ⟨m, T⟩ | ⟨m, T⟩ | ⟨m, p, T⟩
    · obtain ⟨t, i, mark, hn⟩ := id T
      obtain ⟨_, ev⟩ := mark.record.test hn
      exact ⟨by simp [Exec.Reads, Exec.acc?, ev, Op.reads], by simp [Exec.obj, Exec.acc?, ev, Op.obj, Cond.obj], by
        simp only [Exec.originCta, Exec.ctaOf, Exec.thOf, ev, cta]; exact congrArg Fin.val mark.1, ok.test_defined T, by simp [Exec.wv, Exec.acc?, ev, Val.owed]⟩
    · obtain ⟨t, i, mark, hn⟩ := id T
      obtain ⟨_, ev⟩ := mark.record.wait hn
      exact ⟨by simp [Exec.Reads, Exec.acc?, ev, Op.reads], by simp [Exec.obj, Exec.acc?, ev, Op.obj, Cond.obj], by
        simp only [Exec.originCta, Exec.ctaOf, Exec.thOf, ev, cta]; exact congrArg Fin.val mark.1, (T.wait.returns H.ok).defined, by simp [Exec.wv, Exec.acc?, ev, Val.owed]⟩
    · obtain ⟨t, i, mark, hn⟩ := id T
      have M := T.update.modifies (Mode.upd_obj ..)
      have def_ := (ok.arrived T).2
      refine ⟨M.reads, M.obj, ?_, def_, ?_⟩
      · obtain ⟨b, u, y, hb, is, -⟩ := Protocol.position_issuer hn
        have hc : (t.1 : Nat) = c := congrArg Fin.val mark.1
        rcases is with rfl | is
        · simp only [Exec.originCta, Exec.ctaOf, Exec.thOf, hb, cta]; exact hc
        · cases ev : H.X.ev e <;> simp [Exec.issueOf, ev] at is
          subst is
          simp only [Exec.originCta, ev, Exec.ctaOf, Exec.thOf, hb, cta]; exact hc
      · rw [M.value]
        refine mb_owed ?_
        obtain ⟨_, _, _, v, acc, -⟩ := T.update
        have := def_ _ (by rw [acc]; rfl)
        simpa [Exec.rv, acc, Op.rv?, Op.defined] using this
  -- what sets a word up comes before all else
  have first {a b : H.E} (ha : L.Sets c w a) (hb : ∃ z, Seed (Halt.journal h kept c) w z) (hl : H.X.In a l) (hl' : H.X.In b l) (hi : ¬H.X.IsInit b) (ne : a ≠ b) : H.X.Cause a b := by
    obtain ⟨z, S⟩ := hb
    obtain ⟨_, _, _, _, _, -, -, -, ev⟩ := id ha
    have : a = z := by
      rcases S.use hl near (not_init_own ev) with e | ⟨-, -, -, e⟩
      · exact e
      · obtain ⟨m, p, T⟩ := e (by simp [Exec.Writes, Exec.acc?, ev, Op.writes])
        have := (mode (.inr (.inr ⟨m, p, T⟩))).1
        simp [Exec.Reads, Exec.acc?, ev, Op.reads] at this
    subst this
    rcases S.use hl' near hi with e | ⟨e, -⟩
    · exact absurd e.symm ne
    · exact e
  have orig {a : H.E} (hl : H.X.In a l) (hi : ¬H.X.IsInit a) : H.X.originCta a = c := by
    rcases use hl hi with ⟨t, _, _, _, _, hc, -, -, ev⟩ | ⟨-, r⟩
    · simp only [Exec.originCta, Exec.ctaOf, Exec.thOf, ev, cta]; exact congrArg Fin.val hc
    · exact (mode r).2.2.1
  have plain {a : H.E} (ha : L.Sets c w a) : ¬H.X.Reads a ∧ (∀ x ∈ H.X.acc? a, x.2.defined) ∧ (H.X.wv a).owed = false := by
    obtain ⟨_, _, _, _, _, -, -, -, ev⟩ := ha
    exact ⟨by simp [Exec.Reads, Exec.acc?, ev, Op.reads], by simp [Exec.acc?, ev, Op.mapR, Op.defined], by simp [Exec.wv, Exec.acc?, ev, Op.mapR, Val.owed]⟩
  refine ⟨fun {a b} ne hw hm hi hi' hl hl' _ => ?_, fun {r _} rd hi ho hl _ _ => ?_, fun _ {e} hi _ hl => ?_, fun {a b} co _ ob wo hi hl hl' => ?_, fun _ _ _ _ _ _ => by rw [sp.1]; simp,
    fun _ {e} hr => (hr.2.2.2 ((orig hr.2.1 hr.not_init).trans sp.2.symm)).elim, fun _ _ {a} _ hi hl _ => ?_⟩
  · rcases use hl hi with A | ⟨SA, ra⟩ <;> rcases use hl' hi' with B | ⟨SB, rb⟩
    · exact (ne (one A B)).elim
    · exact .inr (.inl (first A SB hl hl' hi' ne))
    · exact .inr (.inr (.inl (first B SA hl' hl hi ne.symm)))
    · obtain ⟨z, S⟩ := SA
      obtain ⟨_, _, ev⟩ := id S.ev
      have far {b : H.E} (rd : H.X.Reads b) (hl : H.X.In b l) (hi : ¬H.X.IsInit b) : H.X.fp b = mb c w.off := by
        rcases S.use hl near hi with rfl | ⟨-, e, -⟩
        · simp [Exec.Reads, Exec.acc?, ev, Op.reads] at rd
        · exact e
      exact .inl (.inr ⟨(mode ra).2.1, (mode rb).2.1, fun l => by rw [Exec.In, Exec.In, far (mode ra).1 hl hi, far (mode rb).1 hl' hi']⟩)
  · rcases use hl hi with A | ⟨-, r⟩
    · exact ((plain A).1 rd).elim
    · rw [(mode r).2.1] at ho; cases ho
  · rcases use hl hi with A | ⟨-, r⟩
    exacts [(plain A).2.1, (mode r).2.2.2.1]
  · rcases use hl' hi with B | ⟨-, r⟩
    swap; · exact wo.2 (mode r).1
    have ne : a ≠ b := by rintro rfl; exact H.ok.wf.co_irrefl _ co
    by_cases ia : H.X.IsInit a
    · obtain ⟨l', v, ev⟩ := ia
      obtain rfl : l = l' := by simpa [Exec.In, Exec.fp, ev] using hl
      obtain ⟨_, hz⟩ := H.initial l
      rw [Exec.wv, H.graph.init_unique ev hz, hz] at ob
      obtain ⟨_, _, rfl⟩ := mb_mem.1 near
      cases ob
    · rcases use hl ia with A | ⟨SA, -⟩
      · exact ne (one A B)
      · exact H.ok.co_cycle co (H.ok.co_of_cause wo.1 (H.ok.wf.co_wf _ _ co).1 ⟨l, hl', hl⟩ ne.symm (first B SA hl' hl ia ne.symm))
  · rcases use hl hi with A | ⟨-, r⟩
    exacts [(plain A).2.2, (mode r).2.2.2.2]

end Ledger
end Paths
end Lachesis.GatedDelta
