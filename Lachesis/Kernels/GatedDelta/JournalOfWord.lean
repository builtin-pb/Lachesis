import Kernels.GatedDelta.JournalOfStart
import Kernels.GatedDelta.ProtocolSound
import Proofs.Kit.Cut
import Proofs.Kit.Copy

/-! # The journal of a block, and that it is sound

The words of the mbarriers are touched by the initialization, which is
one event for each word, and by the marked records. So one word's events
are its initialization, its arrivals and its reads, all of one block and
all behind the initialization. -/

namespace Lachesis.GatedDelta
open Front Flow Exec

variable {k : KLaunch} {d : KDecoded}

theorem off_aligned (w : MbWord) : w.off % 8 = 0 := by
  obtain ⟨x, b, j⟩ := w
  cases x <;> simp only [MbWord.off, Channel.base] <;> omega

theorem off_eq {c c' : Nat} {w w' : MbWord} {l : Loc} (h : l ∈ mb c w.off) (h' : l ∈ mb c' w'.off) : c = c' ∧ w.off = w'.off := by
  obtain ⟨i, hi, rfl⟩ := mb_mem.1 h
  obtain ⟨j, hj, e⟩ := mb_mem.1 h'
  have := off_aligned w; have := off_aligned w'
  simp [sm] at e
  exact ⟨e.1, by omega⟩

theorem seed_eq {w w' : MbWord} (h : w ∈ seeds) (h' : w' ∈ seeds) (e : w.off = w'.off) : w = w' :=
  List.inj_on_of_nodup_map seeds_exact.1 h h' e

section
variable {H : History k d} {c : Fin k.nctas}

/-- One event of block `c`, of a scope that reaches the block's threads. -/
def Near (H : History k d) (c : Fin k.nctas) (e : H.E) : Prop :=
  H.X.ctaOf e = c.val ∧ (H.X.scope? e = some .cta ∨ H.X.scope? e = some .cluster) ∧ H.X.proxy e = .generic

theorem Near.strong {a b : H.E} (ha : Near H c a) (hb : Near H c b) (fp : H.X.fp a = H.X.fp b) : H.X.MorallyStrong a b := by
  obtain ⟨ca, sa, pa⟩ := ha
  obtain ⟨cb, sb, pb⟩ := hb
  refine ⟨.inr ⟨?_, ?_⟩, pa.trans pb.symm, fun _ _ => ⟨fun l => by rw [Exec.In, Exec.In, fp], .inl (by simp)⟩⟩
  · rcases sa with sa | sa <;> simp [Exec.ScopeIncludes, sa, ca, cb, Exec.cluOf]
  · rcases sb with sb | sb <;> simp [Exec.ScopeIncludes, sb, ca, cb, Exec.cluOf]

/-- What the events at a word are, in a block one of whose threads has come past the barrier. -/
structure Seed (J : Protocol.Journal H c) (w : MbWord) (z : H.E) : Prop where
  ev : ∃ u r, H.X.ev z = .own u r 0 (.acc ⟨mb c w.off, .fresh w.initial⟩)
  use : ∀ {e l}, H.X.In e l → l ∈ mb c w.off → ¬H.X.IsInit e → e = z ∨ H.X.Cause z e ∧ H.X.fp e = mb c w.off ∧ Near H c e ∧
    (H.X.Writes e → ∃ m p, J.happened (.arrive w m p) e)

theorem Seed.reads {J : Protocol.Journal H c} {w : MbWord} {z b : H.E} (S : Seed J w z) (r : H.X.Reads b) (fp : H.X.SameFp b z) (hi : ¬H.X.IsInit b) :
    H.X.Cause z b ∧ H.X.fp b = mb c w.off ∧ Near H c b := by
  obtain ⟨u, q, ev⟩ := S.ev
  have near : sm c w.off ∈ mb c w.off := mb_mem.2 ⟨0, by decide, rfl⟩
  rcases S.use ((fp _).2 (by rw [Exec.In, Exec.fp, ev]; exact near)) near hi with rfl | ⟨h1, h2, h3, -⟩
  · simp [Exec.Reads, Exec.acc?, ev, Op.reads] at r
  · exact ⟨h1, h2, h3⟩

end

namespace Paths
variable {P : Paths k d} {H : History k d} {h : ∀ t, P.Halt H t} {bs : Nat → Nat → List Beat}

namespace Ledger
variable (L : Ledger h bs) {t u : Thread k} {i : Nat} {x : Tree.Item} {op : MbOp}

theorem tagged {y : Option Tree.Item} (hy : (h t).tags[i]? = some y) (mark : Tree.mark y = some op) : ∃ x, y = some x ∧ L.At t i x ∧ x.act.tick = some op := by
  obtain ⟨x, rfl, tick⟩ := Option.bind_eq_some_iff.1 mark
  have lt : i < (h t).pre.length := by
    have := (List.getElem?_eq_some_iff.1 hy).1
    exact this.trans_eq (Tree.records (h t).path).1.symm
  rcases L.whole lt with ⟨no, -⟩ | ⟨x', hx, tag, -⟩
  · rw [hy] at no; cases no
  · obtain rfl : x = x' := Option.some.inj (Option.some.inj (hy.symm.trans tag))
    exact ⟨x, rfl, hx, tick⟩

end Ledger

/-- The journal of a block: each thread's path through the records that the execution has whole. -/
def Halt.journal (h : ∀ t, P.Halt H t) (kept : P.Kept bs) (c : Fin k.nctas) : Protocol.Journal H c where
  lead w := k.leader c w full % 32
  xs t := (h t).tags
  front := by
    intro t ht
    subst c
    obtain ⟨rest, e, -⟩ := Tree.project (h t).path (P.project t)
    have p : (h t).tags.filterMap Tree.mark <+: _ := ⟨rest, e.symm⟩
    simpa only [show decide (elected t) = decide (ln t = k.leader t.1 (wp t) full % 32) by
      simp only [elected, eq_comm (a := ln t)]] using p
  record := by
    obtain ⟨L⟩ := Halt.ledger h kept.root
    intro t i y op _ hy mark
    obtain ⟨x, -, hx, tick⟩ := L.tagged hy mark
    exact hx.record tick

namespace Ledger
variable (L : Ledger h bs) {t u : Thread k} {i : Nat} {x : Tree.Item} {op : MbOp} {c : Fin k.nctas}

variable {L} in
/-- An execution with a marked event has the whole of its record. -/
theorem At.here (hx : L.At t i x) (tick : x.act.tick = some op) {e : H.E} (hn : Protocol.name H e = Protocol.position t i op) : H.Here t i := by
  obtain ⟨b, p, y, hb, -, -⟩ := Protocol.position_issuer hn
  intro j hj q r z hz
  rcases Nat.lt_or_eq_of_le hj with lt | rfl
  · exact H.earlier hb (.inl lt) hz
  have D := hx.does
  have K := hx.keeps
  rw [ownAt, hx.runs, Option.bind_some] at hz
  generalize x.act = a at D K tick
  generalize L.due t j = s, L.due t (j+1) = s' at K
  cases K with
  | quiet q => rw [q.1] at tick; cases tick
  | meet g => rw [g.tick] at tick; cases tick
  | fence | init | start | handle => cases tick
  | wait =>
    cases tick
    obtain ⟨y', hy⟩ := Protocol.named_own hn
    obtain ⟨_, e1, -⟩ := D
    rw [show x.recd = _ from e1] at hz
    rcases q with _ | _ | q <;> rcases r with _ | r <;> simp at hz <;> subst hz
    · exact H.earlier hy (.inr ⟨rfl, Nat.zero_lt_one⟩) (n := 0) (j := 0) (by rw [ownAt, hx.runs, show x.recd = _ from e1]; rfl)
    · obtain ⟨_, j', e2, e3⟩ := H.own hy
      obtain rfl := (Prod.mk.inj e2).2
      rw [ownAt, hx.runs, show x.recd = _ from e1] at e3
      cases j' <;> simp at e3
      exact ⟨e, e3 ▸ hy⟩
  | arrive g _ _ _ => 
    have G := g.2.2 D
    have few : x.recd.own.flatten.length ≤ 1 := by
      split at G
      · obtain ⟨_, e⟩ := G; rw [e]; simp
      · obtain ⟨_, _, e, -⟩ := G; rw [e]; simp
    obtain ⟨_, _, e2, e3⟩ := H.own hb
    obtain rfl := (Prod.mk.inj e2).2
    rw [ownAt, hx.runs, Option.bind_some] at e3
    obtain ⟨rfl, rfl⟩ := alone few hz e3
    exact ⟨b, hb⟩

/-- The initialization of a word is one event. -/
theorem seeded {c : Nat} {w : MbWord} {v : MbCount} {e : H.E} {n p : Nat} {q : Thread k × Nat} (he : H.X.ev e = .own t q p (.acc ⟨mb c w.off, .fresh v⟩)) (hx : L.At u n x) (deed : L.Deed u n x e) :
    u = t ∧ q = (t, n) ∧ (wp t = 0 ∧ elected t) ∧ ∃ w' ws, (L.due t n).seeds = some (w' :: ws) ∧ (L.due t (n+1)).seeds = some ws ∧ w'.off = w.off := by
  cases deed with
  | @init w' ws lead now next ev =>
    have hh := he.symm.trans ev
    simp only [Event.own.injEq, Ev.acc.injEq, Access.mk.injEq] at hh
    obtain ⟨rfl, rfl, rfl, fp, -⟩ := hh
    refine ⟨rfl, rfl, lead, w', ws, now, next, ?_⟩
    have : sm c w.off ∈ mb t.1 w'.off := by rw [← fp]; exact mb_mem.2 ⟨0, by decide, rfl⟩
    exact (off_eq this (mb_mem.2 ⟨0, by decide, rfl⟩)).2
  | start _ _ _ ev => rcases ev with ⟨_, ev⟩ | ⟨_, _, ev⟩ <;> · rw [he] at ev; simp at ev
  | test tick hn => obtain ⟨_, ev⟩ := (hx.record tick).test hn; rw [he] at ev; simp at ev
  | @mark op tick hn =>
    cases op with
    | wait => obtain ⟨_, ev⟩ := (hx.record tick).wait hn; rw [he] at ev; simp at ev
    | arrive w' m p' =>
      cases hs : Protocol.signal (wp u) w' p' with
      | none => obtain ⟨_, ev⟩ := (hx.record tick).direct hs hn; rw [he] at ev; simp at ev
      | some => obtain ⟨_, _, ev, _⟩ := (hx.record tick).unit hs hn; rw [he] at ev; simp at ev

/-- Two initializations of a word are one. -/
theorem seed_once {c c' : Nat} {w : MbWord} {e e' : H.E} {t t' : Thread k} {n n' p p' : Nat} {v v' : MbCount} {q q' : Thread k × Nat} {x x' : Tree.Item} (hc : t.1 = t'.1)
    (he : H.X.ev e = .own t q p (.acc ⟨mb c w.off, .fresh v⟩)) (hx : L.At u n x) (deed : L.Deed u n x e)
    (he' : H.X.ev e' = .own t' q' p' (.acc ⟨mb c' w.off, .fresh v'⟩)) (hx' : L.At u' n' x') (deed' : L.Deed u' n' x' e') : e = e' := by
  obtain ⟨rfl, rfl, ⟨a1, a2⟩, w1, ws1, s1, n1, o1⟩ := L.seeded he hx deed
  obtain ⟨rfl, rfl, ⟨b1, b2⟩, w2, ws2, s2, n2, o2⟩ := L.seeded he' hx' deed'
  obtain rfl : u = u' := by
    refine Prod.ext hc (Fin.ext ?_)
    unfold elected at a2 b2
    rw [a1, hc] at a2; rw [b1] at b2
    have := a2.symm.trans b2
    unfold wp at a1 b1; unfold ln at this
    omega
  obtain rfl := L.init_once he he' s1 n1 s2 n2 (o1.trans o2.symm)
  have at_ {e : H.E} {p : Nat} {y : Ev Loc} (he : H.X.ev e = .own u (u, n) p y) : Protocol.name H e = .own u n 0 0 := by
    obtain ⟨i, j, z, e0, hz, hj, hn⟩ := L.own he
    obtain rfl := (Prod.mk.inj e0).2
    rcases hz.turn with e | ⟨_, _, _, _, e⟩ | ⟨e, -⟩
    · rw [s1, n1] at e; exact absurd (congrArg List.length (Option.some.inj e)) (by simp)
    · rw [e] at hj
      rcases p with _ | p <;> rcases j with _ | j <;> simp at hj
      exact hn
    · rw [s1] at e; cases e
  exact Protocol.name_inj H ((at_ he).trans (at_ he').symm)

variable {L} in
/-- A `tcgen05` unit that signals starts behind a fence. -/
theorem At.fenced (hx : L.At t i x) {w : MbWord} {m p j : Nat} (tick : x.act.tick = some (.arrive w m p)) (hs : Protocol.signal (wp t) w p = some j)
    {b : H.E} {y : Ev Loc} (hb : H.X.ev b = .own t (t, i) 0 y) (tc : H.X.tcgen05 b = true) : (L.due t i).fenced = true := by
  have D := hx.does
  have K := hx.keeps
  obtain ⟨_, j', e2, e3⟩ := H.own hb
  obtain rfl := (Prod.mk.inj e2).2
  rw [ownAt, hx.runs, Option.bind_some] at e3
  generalize x.act = a at D K tick
  generalize L.due t i = s, L.due t (i+1) = s' at K
  cases K with
  | quiet q => rw [q.1] at tick; cases tick
  | meet g => rw [g.tick] at tick; cases tick
  | fence | init | start | wait | handle => cases tick
  | arrive g _ _ _ =>
    cases g.1.symm.trans tick
    have G := g.2.2 D
    simp only [hs] at G
    obtain ⟨op, _, e, tc', -⟩ := G
    rw [e] at e3
    cases j' <;> simp at e3
    subst e3
    exact tc' (by rw [← tc]; exact (Exec.tcgen05_of_asyncOp (by simp [Exec.asyncOp, hb])).symm)

theorem seed {bt : Nat → Nat → List Beat} (kept : P.Kept bt) {w : MbWord} (hw : w ∈ seeds) {e : H.E} {t : Thread k} {p : Nat} {y : Ev Loc} (hc : t.1 = c) (he : H.X.ev e = .own t (t, i) p y)
    (hs : (L.due t i).seeds = none) : ∃ z, Seed (Halt.journal h kept c) w z := by
  subst hc
  obtain ⟨_, _, _, _, _, hcta, _⟩ := id H.graph
  have cta (t : Thread k) : H.X.cta t = (t.1 : Nat) := by rw [hcta]; rfl
  obtain ⟨u, n, x, z, _, _, _, _, hu, hx, deed, hz, -⟩ := L.ready he hs hw
  refine ⟨z, ⟨u, _, by rw [← hu]; exact hz⟩, fun {e l} hl near hi => ?_⟩
  have gz : H.X.proxy z = .generic := proxy_own hz
  have low := (seeds_exact.2.2 w hw).1
  obtain ⟨t', i', x', hx', deed'⟩ := L.low hl (by obtain ⟨_, _, rfl⟩ := mb_mem.1 near; exact fun c => absurd (c rfl) (by have := (seeds_exact.2.2 w hw).2; omega)) hi
  -- the word that the event is at
  have first {b : H.E} {p : Nat} {y : Ev Loc} (hb : H.X.ev b = .own t' (t', i') p y) (none : (L.due t' i').seeds = none) (hc : t'.1 = t.1) :
      ∃ b' j j' z', H.X.ev b' = .own t' (t', j) j' z' ∧ j < i' ∧ H.X.tcgen05 b' = false ∧ H.X.allocator b' = false ∧
      (L.due t' (j+1)).seeds = .none ∧ (L.due t' (j+1)).fenced = false ∧ H.X.BasePath z b' := by
    obtain ⟨u2, n2, x2, z2, b', j, j', z', hu2, hx2, deed2, hz2, hb', r1, r2, r3, r4, r5, r6⟩ := L.ready hb none hw
    obtain rfl := L.seed_once (hu2.trans (hc.trans hu.symm)) hz2 hx2 deed2 hz hx deed
    exact ⟨b', j, j', z', hb', r1, r2, r3, r4, r5, r6⟩
  have direct {y : Ev Loc} {p : Nat} (hb : H.X.ev e = .own t' (t', i') p y) (none : (L.due t' i').seeds = none) (hc : t'.1 = t.1) (g : H.X.proxy e = .generic)
      (plain : H.X.tcgen05 e = false) : H.X.Cause z e := by
    obtain ⟨b', j, _, _, hb', lt, h1, h2, -, -, path⟩ := first hb none hc
    exact H.ok.base_cause (path.trans (CausalPo.ordinary (H.po hb' hb (.inl lt)) h1 plain).base) gz g
  cases deed' with
  | @init w' ws lead now next ev =>
    have hl' : l ∈ mb t'.1 w'.off := by rwa [Exec.In, Exec.fp, ev] at hl
    obtain ⟨e1, e2⟩ := off_eq hl' near
    left
    rw [e2] at ev
    exact L.seed_once (Fin.ext (e1.trans (congrArg Fin.val hu.symm))) ev hx' (.init lead now next (by rw [e2]; exact ev)) hz hx deed
  | start _ _ _ ev =>
    obtain ⟨_, _, rfl⟩ := mb_mem.1 near
    rcases ev with ⟨_, ev⟩ | ⟨_, _, ev⟩ <;> · rw [Exec.In, Exec.fp, ev] at hl; cases List.mem_singleton.1 hl
  | @test w' m tick hn =>
    obtain ⟨_, ev⟩ := (hx'.record tick).test hn
    have fp : H.X.fp e = mb t'.1 w'.off := by rw [Exec.fp, ev]; rfl
    rw [Exec.In, fp] at hl
    obtain ⟨e1, e2⟩ := off_eq hl near
    have e1 := Fin.ext e1
    have g := proxy_own (G := H.X) ev
    refine .inr ⟨direct ev (hx'.ahead tick) e1 g (by simp [Exec.tcgen05, ev]), by rw [fp, e2, e1], ⟨?_, .inl ?_, g⟩, fun wr => ?_⟩
    · simp only [Exec.ctaOf, Exec.thOf, ev, cta]; exact congrArg Fin.val e1
    · simp only [Exec.scope?, Exec.acc?, ev]; rfl
    · simp [Exec.Writes, Exec.acc?, ev, Op.writes] at wr
  | @mark op tick hn =>
    have fp := fp_mark (hx'.record tick) hn
    rw [Exec.In, fp] at hl
    obtain ⟨e1, e2⟩ := off_eq hl near
    have e1 := Fin.ext e1
    have none := hx'.ahead tick
    have hap : (Halt.journal h kept t.1).happened op e :=
      ⟨t', i', ⟨e1, _, (hx'.mark (hx'.here tick hn)).2.1, tick⟩, hn⟩
    right
    cases op with
    | wait w' m =>
      obtain ⟨_, ev⟩ := (hx'.record tick).wait hn
      obtain ⟨h1, h2, h3⟩ := hap.waitScope
      refine ⟨direct ev none e1 h3 (by simp [Exec.tcgen05, ev]), by rw [fp, e1]; exact congrArg _ e2, ⟨h1, .inl h2, h3⟩, fun wr => ?_⟩
      simp [Exec.Writes, Exec.acc?, ev, Op.writes] at wr
    | arrive w' m p' =>
      have live : w'.live := by
        obtain ⟨s, _, op⟩ := hap.locate
        exact s.live op (.inr rfl)
      obtain rfl := seed_eq (mem_seeds w' live.1) hw e2
      refine ⟨?_, by rw [fp, e1], hap.arrScope, fun _ => ⟨m, p', hap⟩⟩
      cases hsg : Protocol.signal (wp t') w' p' with
      | none =>
        obtain ⟨_, ev⟩ := (hx'.record tick).direct hsg hn
        exact direct ev none e1 hap.arrScope.2.2 hap.plain
      | some =>
        obtain ⟨b, _, ev, hb⟩ := (hx'.record tick).unit hsg hn
        obtain ⟨y, hb⟩ := Protocol.named_own hb
        classical
        refine Copy.init_signal hz ev (Exec.Ring.Mode.upd_obj ..) ?_
        obtain ⟨b', j, _, _, hb', lt, h1, h2, h3, h4, path⟩ := first hb none e1
        refine path.trans ?_
        have po := H.po hb' hb (.inl lt)
        cases tc : H.X.tcgen05 b with
        | false => exact (CausalPo.ordinary po h1 tc).base
        | true =>
          obtain ⟨j', x2, le, lt', hx2, e2⟩ := L.fence hb h3 h4 (n := i') (by omega) le_rfl (hx'.fenced tick hsg hb tc)
          obtain ⟨f, hf⟩ := H.earlier hb (.inl lt') (n := 0) (j := 0) (z := _) (by rw [ownAt, hx2.runs, e2]; rfl)
          exact (CausalPo.base ⟨H.po hb' hf (.inl (by omega)), h2, by simp [Exec.tcAfterFence, hf]⟩).trans
            (CausalPo.base (.of (H.po hf hb (.inl lt')) (.inl (by rw [tc]; simp [Exec.tcgen05, hf]))))

end Ledger

theorem Halt.sound (h : ∀ t, P.Halt H t) (kept : P.Kept bs) (c : Fin k.nctas) : (journal h kept c).Sound := by
  classical
  obtain ⟨L⟩ := Halt.ledger h kept.root
  have seed {w w' : MbWord} (hw : (journal h kept c).present w) (hw' : w' ∈ seeds) : ∃ z, Seed (journal h kept c) w' z := by
    have go {t : Thread k} {i : Nat} {op : MbOp} (mark : (journal h kept c).markAt t i op) {e : H.E} {p : Nat} {y : Ev Loc} (he : H.X.ev e = .own t (t, i) p y) :
        ∃ z, Seed (journal h kept c) w' z := by
      obtain ⟨hc, _, hy, tick⟩ := mark
      obtain ⟨x, -, hx, tick⟩ := L.tagged hy tick
      exact L.seed kept hw' hc he (hx.ahead tick)
    rcases hw with ⟨_, _, _, _, _, mark, hn⟩ | ⟨_, _, _, _, mark, hn⟩ | ⟨_, _, _, _, mark, hn⟩
    · obtain ⟨_, _, _, he, -⟩ := Protocol.position_issuer hn; exact go mark he
    · obtain ⟨_, _, _, he, -⟩ := Protocol.position_issuer hn; exact go mark he
    · obtain ⟨_, he⟩ := Protocol.named_own hn; exact go mark he
  have bytes {w : MbWord} {z : H.E} (S : Seed (journal h kept c) w z) (l : Loc) : H.X.In z l ↔ l ∈ mb c w.off := by
    obtain ⟨_, _, ev⟩ := S.ev; rw [Exec.In, Exec.fp, ev]; rfl
  have near (w : MbWord) : sm c w.off ∈ mb c w.off := mb_mem.2 ⟨0, by decide, rfl⟩
  refine ⟨H.graph.finite_noninitial, fun w hw ord => ?_, fun hw => ?_⟩
  · have live := hw.live
    obtain ⟨z, S⟩ := seed hw (mem_seeds w live.1)
    obtain ⟨_, _, ev⟩ := id S.ev
    refine ⟨z, ?_, bytes S⟩
    exact {
      byte := ⟨_, (bytes S _).2 (near w)⟩
      writes := by simp [Exec.Writes, Exec.acc?, ev, Op.writes]
      fresh := by simp [Exec.Reads, Exec.acc?, ev, Op.reads]
      value := by
        have : H.X.wv z = .mbar (MbState.fresh w.initial.1) := by simp [Exec.wv, ev, Exec.acc?]
        rw [this]
        simp only [Protocol.Journal.plan, MbWord.mode, MbWord.initial]
        obtain ⟨x, b, j⟩ := w
        cases b
        · simp [Exec.Ring.Mode.state, MbState.fresh, Exec.Ring.Mode.came, Exec.Ring.Mode.debt, Exec.Ring.Mode.brought]
        · have := live.2 rfl
          simp only at this
          simp [this, Exec.Ring.Mode.state, MbState.fresh, Exec.Ring.Mode.came, Exec.Ring.Mode.debt, Exec.Ring.Mode.brought]
      cover := fun a _ wr ⟨l, h1, h2⟩ => by
        by_cases hi : H.X.IsInit a
        · exact .inl ⟨hi, Exec.not_init_own ev⟩
        rcases S.use h1 ((bytes S l).1 h2) hi with e | ⟨-, -, -, e⟩
        · exact .inr (.inl e)
        · obtain ⟨m, p, e⟩ := e wr
          exact .inr (.inr ⟨m, p, ord, e⟩)
      first := fun b _ r _ fp hi => .inr (S.reads r fp hi).1
      arr := fun a ⟨_, _, ha⟩ l => by rw [bytes S, Exec.In, ha.2.arrBytes]
      wait := fun a ⟨_, ha⟩ l => by rw [bytes S, Exec.In, ha.2.waitBytes]
      atomic := fun a ⟨_, _, ha⟩ b _ r _ fp hi => by
        obtain ⟨-, h2, h3⟩ := S.reads r fp hi
        exact .inl (Near.strong ha.2.arrScope h3 (ha.2.arrBytes.trans h2.symm)) }
  · obtain ⟨z, S⟩ := seed hw (mem_seeds Protocol.returned (by decide))
    obtain ⟨z', S'⟩ := seed hw (mem_seeds Protocol.delivered (by decide))
    obtain ⟨_, _, ev⟩ := id S.ev
    have fin : {a | ∃ m p, (journal h kept c).happened (.arrive Protocol.returned m p) a}.Finite :=
      H.graph.finite_noninitial.subset fun a ⟨_, _, ha⟩ => (ha.update.modifies (Exec.Ring.Mode.upd_obj ..)).ni
    exact ⟨{
      arrivals := fin.toFinset
      init := z
      fullInit := z'
      members := fun a => by simp
      bytes := bytes S
      full := bytes S'
      obj := {
        writes := fun a wr ⟨l, h1, h2⟩ => by
          by_cases hi : H.X.IsInit a
          · exact .inl hi
          rcases S.use h1 ((bytes S l).1 h2) hi with e | ⟨-, -, -, e⟩
          · exact .inr (.inl e)
          · exact .inr (.inr (by simpa using e wr))
        init := ⟨_, _, _, _, ev⟩
        byte := ⟨_, (bytes S _).2 (near _)⟩
        first := fun b r fp hi => (S.reads r fp hi).1
        strong := fun a ha b r fp hi => by
          obtain ⟨_, _, ha⟩ : ∃ m p, (journal h kept c).happened (.arrive Protocol.returned m p) a := by simpa using ha
          obtain ⟨-, h2, h3⟩ := S.reads r fp hi
          exact Near.strong ha.arrScope h3 (ha.arrBytes.trans h2.symm) } }⟩

end Paths
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Paths.Halt.sound
