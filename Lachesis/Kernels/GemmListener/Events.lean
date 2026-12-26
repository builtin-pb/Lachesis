import Kernels.GemmListener.World
import Proofs.Kit.Matrix.Handoff
import Proofs.Kit.Allocator.History
import Proofs.Kit.Shape

/-! # The events of a world: their records, their order, what a unit is -/

namespace Lachesis.GemmListener
open Front Exec

variable {k : KLaunch} {d : KDecoded} {E : Type} {W : World k d E} {t u : Thread k} {i i' j j' n p : Nat} {x x' : Entry} {y y' : Ev Loc} {e e' a b i0 i1 : E} {r r' : Rec} {l : Loc}

section
variable {runs : Thread k → List Rec} {H : Exec (ids (Thread k) Nat Nat Loc) E} {q : Thread k × Nat}

/-- Whether an event is one of Tensor Memory's instructions, which causality does not order with others. -/
def tcEv : Ev Loc → Bool
  | .issue c => c.tcgen05
  | .asyncWait (.tc _) | .fence .tcBefore | .fence .tcAfter => true
  | .acc ⟨_, .rmw _ u _ _⟩ => (u matches .alloc .. | .dealloc .. | .relinquish _)
  | _ => false
theorem tc_own (h : H.ev e = .own t q j y) : H.tcgen05 e = tcEv y := by
  unfold tcgen05; rw [h]
  cases y with
  | acc a => obtain ⟨fp, op⟩ := a; cases op <;> first | rfl | (rename_i u _ _; cases u <;> rfl)
  | asyncWait w => cases w <;> rfl
  | fence f => cases f <;> rfl
  | _ => rfl

/-! ## Of any execution of the kernel -/

variable (he : (k.prog d).ExecutesUpTo runs H)
include he

theorem run_clu (S : Setup k d) (h : H.ev e = .own t q j y) : H.cluOf e = World.clu t := by
  obtain ⟨_, _, _, _, _, _, hc, -⟩ := id he
  rw [cluOf, he.own_cta h, hc]; exact S.clu_eq _
theorem run_place (l : Loc) : H.space l = d.V.spaceOf l ∧ H.home l = l.home := by
  obtain ⟨_, _, _, _, _, _, _, hs, hh, -⟩ := id he
  rw [hs, hh]; exact ⟨rfl, rfl⟩
theorem run_init (hi : H.IsInit e) (hl : H.In e l) : H.wv e = k.init d l := by
  obtain ⟨z, v, hz⟩ := hi
  obtain rfl : l = z := by simpa [Exec.In, Exec.fp, hz] using hl
  rw [Exec.wv, hz, he.initial_value hz]; rfl
theorem run_po (h : H.ev e = .own t (t, i) j y) (h' : H.ev e' = .own t (t, i') j' y') (hl : i < i' ∨ i = i' ∧ j < j') : H.po e e' := by
  obtain ⟨_, _, _, _, hro, -⟩ := id he
  exact Prog.po_own hro h h' hl
/-- What an ordinary event does before another of its thread. -/
theorem run_path (h : H.ev e = .own t (t, i) j y) (h' : H.ev e' = .own t (t, i') j' y') (hl : i < i' ∨ i = i' ∧ j < j') (p : tcEv y = false) (p' : tcEv y' = false) : H.BasePath e e' :=
  (CausalPo.ordinary (run_po he h h' hl) ((tc_own h).trans p) ((tc_own h').trans p')).base
end

namespace World

theorem Do.tc (D : W.Do t i x j y e) : W.H.tcgen05 e = tcEv y := tc_own D.ev

/-- How a record is made, whatever the thread was told. -/
theorem Rcd.said (h : W.Rcd t i x r) : ∃ m q q', q.ptr = 0 ∧ Did k d t.1 (wp t) (ln t) x.i x.m x.act q r m q' := by
  obtain ⟨m, hd⟩ := h.did; exact ⟨m, _, _, h.ptr, hd⟩

section
variable (W)
theorem cta_own {q : Thread k × Nat} (h : W.H.ev e = .own t q j y) : W.H.ctaOf e = t.1.val := W.he.own_cta h
theorem clu_own {q : Thread k × Nat} (h : W.H.ev e = .own t q j y) : W.H.cluOf e = clu t := run_clu W.he W.set h
theorem place_space (l : Loc) : W.H.space l = d.V.spaceOf l ∧ W.H.home l = l.home := run_place W.he l
theorem sp_sm (c o : Nat) : W.H.space (sm c o) = .shared ∧ W.H.home (sm c o) = c := by rw [(W.place_space _).1, (W.place_space _).2, sm_eq]; exact ⟨rfl, rfl⟩
theorem init_val (hi : W.H.IsInit e) (hl : W.H.In e l) : W.H.wv e = k.init d l := run_init W.he hi hl
theorem init_sm {c o : Nat} (hi : W.H.IsInit e) (hl : W.H.In e (sm c o)) : W.H.wv e = .leftover := by rw [W.init_val hi hl, sm_eq]; rfl
theorem po (h : W.H.ev e = .own t (t, i) j y) (h' : W.H.ev e' = .own t (t, i') j' y') (hl : i < i' ∨ i = i' ∧ j < j') : W.H.po e e' := run_po W.he h h' hl
theorem path (h : W.H.ev e = .own t (t, i) j y) (h' : W.H.ev e' = .own t (t, i') j' y') (hl : i < i' ∨ i = i' ∧ j < j') (p : tcEv y = false := by rfl) (p' : tcEv y' = false := by rfl) : W.H.BasePath e e' := run_path W.he h h' hl p p'

/-- Two events in one stage of a record are told apart by their numbers there. -/
theorem number (hr : (W.runs t)[i]? = some r) (h1 : W.H.ev e = .own t (t, i) j y) (h2 : W.H.ev e' = .own t (t, i) j y') : ∃ n n' : Nat, (r.own[j]?).bind (·[n]?) = some y ∧ (r.own[j]?).bind (·[n']?) = some y' ∧ (n = n' → e = e') := by
  obtain ⟨name, inj, -, hn, -⟩ := id W.he
  obtain ⟨n, m, a, b, c⟩ := Prog.own_name hn h1
  obtain ⟨n', m', a', b', c'⟩ := Prog.own_name hn h2
  cases a; cases a'
  simp only [ownAt, hr, Option.bind_some] at c c'
  exact ⟨m, m', c, c', fun h => inj (b.trans (h ▸ b'.symm))⟩
end

/-- A place on the list has one entry, and an entry one record. -/
theorem Right.once (R : W.Right) (D : W.Do t i x j y e) (D' : W.Do t i' x' j' y' e') (h : x.v = x'.v ∧ x.j = x'.j ∧ x.i = x'.i) : i = i' ∧ x = x' := by
  have h1 := R.order D D'; have h2 := R.order D' D
  unfold Entry.lt at h1 h2
  obtain rfl : i = i' := by omega
  exact ⟨rfl, Option.some.inj (D.tag.symm.trans D'.tag)⟩
theorem Right.same (R : W.Right) (D : W.Do t i x j y e) (D' : W.Do t i' x j' y' e') : i = i' := (R.once D D' ⟨rfl, rfl, rfl⟩).1

theorem do_po (R : W.Right) (D : W.Do t i x j y e) (D' : W.Do t i' x' j' y' e') (h : x.lt x' ∨ i = i' ∧ j < j') : W.H.po e e' := W.po D.ev D'.ev (h.imp_left (R.order D D').2)
theorem do_path (R : W.Right) (D : W.Do t i x j y e) (D' : W.Do t i' x' j' y' e') (h : x.lt x' ∨ i = i' ∧ j < j') (a : tcEv y = false := by rfl) (b : tcEv y' = false := by rfl) : W.H.BasePath e e' :=
  W.path D.ev D'.ev (h.imp_left (R.order D D').2) a b

/-- The record of an event, but for an arrival at a meeting. -/
theorem Do.rcd (R : W.Right) (D : W.Do t i x j y e) (h : x.act.isMeet = true → y.fp ≠ [.meet t.1 (wp t) full x.m]) : ∃ (r : Rec) (n : Nat), W.Rcd t i x r ∧ (r.own[j]?).bind (·[n]?) = some y := by
  obtain ⟨i', r, n, h1, -, hn, h2 | ⟨x', h2⟩ | ⟨x', h2, hm, -, h3⟩⟩ := R.own D.ev <;> cases h1
  · cases h2.1.symm.trans D.tag
  · cases h2.tag.symm.trans D.tag; exact ⟨r, n, h2, hn⟩
  · cases h2.symm.trans D.tag; rcases h3 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact (h hm rfl).elim

/-- What a record of an entry holds, by what the entry does. -/
def Holds (t : Thread k) (x : Entry) (S : Rec → Prop) : Prop := ∀ {r m q q'}, q.ptr = 0 → r.fails = false → Did k d t.1 (wp t) (ln t) x.i x.m x.act q r m q' → S r

theorem Over.holds {S : Rec → Prop} (h : W.Over t i x r) (hS : Holds (k := k) (d := d) t x S) : S r := by
  obtain ⟨_, hd⟩ := h.did
  exact hS h.ptr h.fine hd

/-- The events by their places in the records. -/
noncomputable def name (W : World k d E) : E → Name (Thread k) Loc := W.he.choose
theorem name_inj : Function.Injective W.name := W.he.choose_spec.1
theorem name_ev (W : World k d E) : ∀ e, (k.prog d).evAt W.runs (W.name e) = some ((W.H.ev e).mapE W.name) := W.he.choose_spec.2.2.1

/-- What a unit's event is: an access of the `u`-th unit of its issuer's record. -/
structure Unit (W : World k d E) (t : Thread k) (i : Nat) (x : Entry) (r : Rec) (u : Nat) (c : AsyncOp) (b0 : Access Loc Nat .unit) (i0 e : E) (b : Access Loc E .unit) : Prop where
  rcd : W.Rcd t i x r
  issue : W.H.ev i0 = .own t (t, i) 0 (.issue c)
  name : W.name i0 = .own t i 0 u
  own : (r.own[0]?).bind (·[u]?) = some (.issue c)
  unit : ∃ n : Nat, (r.unit[u]?).bind (·[n]?) = some b0
  ev : W.H.ev e = .unit i0 b
  fp : b.fp = b0.fp
  op : b.op.mapR W.name = b0.op.mapR (.unit t i u)

variable {c c' : AsyncOp} {b0 b0' : Access Loc Nat .unit} {b1 b1' : Access Loc E .unit}

theorem Unit.doo (h : W.Unit t i x r n c b0 i0 e b1) : W.Do t i x 0 (.issue c) i0 := ⟨h.rcd.tag, h.issue⟩
theorem Unit.read {s : Strength Rd} {o : Use .unit} {v : Val} (h : W.Unit t i x r n c b0 i0 e b1) (h0 : b0.op = .read s o v) : b1.op = .read s o v := by
  have hf := h.op
  rw [h0] at hf
  generalize b1.op = o' at hf ⊢
  cases o' <;> simp [Op.mapR] at hf ⊢; exact hf
theorem Unit.write {m : Nat} {s : Strength Wr} (h : W.Unit t i x r n c b0 i0 e b1) (h0 : b0.op = .write s m) : b1.op = .write s m := by
  have hf := h.op
  rw [h0] at hf
  generalize b1.op = o' at hf ⊢
  cases o' <;> simp [Op.mapR] at hf ⊢; exact hf
/-- Accesses of one unit are of one issue. -/
theorem Unit.same (h : W.Unit t i x r n c b0 i0 e b1) (h' : W.Unit t i x' r' n c' b0' i1 e' b1') : W.H.SameUnit e e' := by
  have : i0 = i1 := name_inj (h.name.trans h'.name.symm)
  subst this
  exact ⟨i0, by simp [issueOf, h.ev], by simp [issueOf, h'.ev]⟩

/-- An event of a record before one that has its event has its own. -/
theorem Do.there (D : W.Do t i x j y e) (hr : W.Rcd t i x r) (h : (r.own[j']?).bind (·[p]?) = some y') (hj : j' < j) : ∃ e', W.Do t i x j' y' e' :=
  (W.back D.ev (.inr ⟨rfl, hj⟩) (by simp only [ownAt, hr.rec_, Option.bind_some]; exact h)).imp fun _ h => ⟨D.tag, h⟩

/-- The events of a record that is over, for the actions of one or two stages. -/
theorem Over.wait {t : Thread k} {i o : Nat} {x : Entry} {r : Rec} {b : Bool} {rd : Rd} {s : Scope} (O : W.Over t i x r) (hx : x.act = .wait o b rd s) :
    ∃ v e, W.Do t i x 1 (.acc ⟨mb t.1 o, .read (.strong rd s) (.wait (.parity b)) v⟩) e := by
  obtain ⟨m, h⟩ := O.did
  rw [hx] at h
  generalize W.told t i = q at h; generalize W.told t (i + 1) = q' at h
  cases h with
  | wait => obtain ⟨e, he⟩ := O.all (j := 1) (n := 0) rfl; exact ⟨_, e, O.tag, he⟩
  | bad h => cases h
  | loose _ h => rcases h with h | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
theorem Over.fence {t : Thread k} {i : Nat} {x : Entry} {r : Rec} {f : Fence} (O : W.Over t i x r) (hx : x.act = .fence f) : ∃ e, W.Do t i x 0 (.fence f) e := by
  obtain ⟨m, h⟩ := O.did
  rw [hx] at h
  generalize W.told t i = q at h; generalize W.told t (i + 1) = q' at h
  cases h with
  | fence => obtain ⟨e, he⟩ := O.all (j := 0) (n := 0) rfl; exact ⟨e, O.tag, he⟩
  | bad h => cases h
  | loose _ h => rcases h with h | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h

/-- What a thread did in an entry of its list before one that it has come to. -/
theorem Do.earlier (R : W.Right) (D : W.Do t i x j y e) (hx : x' ∈ W.prog t) (hd : Does t x') (hlt : x'.lt x) {S : Ev Loc → Prop} (h : Holds (k := k) (d := d) t x' fun r => ∃ (p : Nat) (y' : Ev Loc), (r.own[j']?).bind (·[p]?) = some y' ∧ S y') : ∃ i' e' y', S y' ∧ W.Do t i' x' j' y' e' := by
  obtain ⟨i', r, -, ho⟩ := R.past D hx hd hlt
  obtain ⟨p, y', h1, h2⟩ := ho.holds h
  obtain ⟨e', he⟩ := ho.all h1
  exact ⟨i', e', y', h2, ho.tag, he⟩

theorem Do.fence (R : W.Right) (D : W.Do t i x j y e) {f : Fence} (hx : x' ∈ W.prog t) (hd : x'.lead = false) (ha : x'.act = .fence f) (hlt : x'.lt x) : ∃ i' e', W.Do t i' x' 0 (.fence f) e' := by
  obtain ⟨i', _, -, O⟩ := R.past D hx (fun h => by rw [hd] at h; cases h) hlt
  exact ⟨i', O.fence ha⟩

/-- **What a unit's event is.** -/
theorem unit_ (R : W.Right) (he : W.H.ev e = .unit i0 b1) : ∃ t i x r n c b0, W.Unit t i x r n c b0 i0 e b1 := by
  obtain ⟨t, i, n, m, r, b0, -, hr, hu, h0, hb⟩ := Prog.unit_name W.name_ev he
  obtain ⟨t', q, j', c, hc⟩ := R.issued he
  obtain ⟨i', m', rfl, h1, h2⟩ := Prog.own_name W.name_ev hc
  rw [h0] at h1; cases h1
  simp only [ownAt, hr, Option.bind_some] at h2
  obtain ⟨i2, r2, n2, hi, hr2, -, h3⟩ := R.own hc
  obtain ⟨-, rfl⟩ := Prod.mk.inj hi
  rw [hr] at hr2; cases hr2
  rcases h3 with ⟨-, h3, -⟩ | ⟨x, h3⟩ | ⟨x, -, -, -, h3⟩
  · simp [h3] at hu
  · exact ⟨t, i, x, r, n, c, b0, h3, hc, h0, h2, ⟨m, hu⟩, he, congrArg Access.fp hb, by
      obtain ⟨fp, op⟩ := b1; obtain ⟨fp0, op0⟩ := b0
      simp only [Access.mk.injEq] at hb; exact hb.2⟩
  · rcases h3 with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;> cases h3

theorem edge (he : W.H.ev e = .unit i0 b1) (ho : b1.op.obj = false) : W.H.BasePath i0 e := IssueEdge.base ⟨by simp [Exec.obj, acc?, he, ho], by simp [issueOf, he]⟩
end World
end Lachesis.GemmListener
