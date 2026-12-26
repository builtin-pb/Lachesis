import Proofs.Kit.StepFacts
import Proofs.Kit.Path
import Tools.ExtendRel
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Facts over the model, the thread step and a program's executions

Facts over the one event type. The first
section's introduction and elimination lemmas over `Exec` are stated on `Model.lean`'s relations: a read returns each
byte from one write (`rf w l r`), and its value is its source's where it reads every byte of its footprint from one
write of the same footprint (`Admitted.rv_eq`; an object's state from any such write, `Admitted.rv_obj`). A CTA
barrier's word stays in its first phase while its arrivals fall short of the count (`bar_phase`: an arrival holds the
weights of the arrivals coherence-before it, read off the word as a counted footprint, `CountedFp.count`). The second section reads a
thread's run one instruction at a time (over `Step.lean`'s `Valid`). The third reads an
execution of runs (`Prog.Executes`) off its names: an event named by a position of the runs is the event the runs have
there, an event named by a location its initial value (`Prog.name_cases`), and two of a thread's events are in program
order by their records and stages (`Prog.po_own`). -/

namespace Lachesis


set_option linter.unusedSectionVars false

namespace Exec

variable {I : Ids} {E : Type} {G : Exec I E} {a b w r : E}

/-- A thread's access is an allocator's step exactly when it is a `tcgen05` event (`Exec.tcgen05`). -/
theorem allocator_acc {e : E} {t r k x} (he : G.ev e = .own t r k (.acc x)) : G.allocator e = G.tcgen05 e := by
  simp [Exec.allocator, Exec.acc?, he]

/-- An access is a `tcgen05` event only as an allocator step (`Exec.tcgen05`): one with another update is ordinary. -/
theorem tcgen05_upd {e : E} {u : Upd} (hk : (u matches .alloc .. | .dealloc .. | .relinquish _) = false)
    (hu : G.upd? e = some u) : G.tcgen05 e = false := by
  cases he : G.ev e with
  | own t r k x =>
    cases x with
    | acc x =>
      obtain ⟨_, op⟩ := x
      cases op <;> simp_all [Exec.tcgen05, Exec.upd?, Exec.acc?, Op.mapR]
      cases u <;> simp_all
    | _ => simp [Exec.upd?, Exec.acc?, he] at hu
  | _ => simp [Exec.tcgen05, he]

/-- An access that only reads is ordinary. -/
theorem tcgen05_read {e : E} (hr : G.Reads e) (hw : ¬G.Writes e) : G.tcgen05 e = false := by
  cases he : G.ev e with
  | own t r k x =>
    cases x with
    | acc x =>
      obtain ⟨_, op⟩ := x
      cases op <;> simp_all [Exec.tcgen05, Exec.Writes, Exec.acc?, Op.mapR, Op.writes]
    | _ => simp [Exec.Reads, Exec.acc?, he] at hr
  | _ => simp [Exec.tcgen05, he]

/-- Two of a thread's accesses in program order, an allocator's step at either end. -/
theorem BaseCause.of_po_acc (h : G.po a b) {t r k x t' r' k' y} (ha : G.ev a = .own t r k (.acc x))
    (hb : G.ev b = .own t' r' k' (.acc y)) : G.BaseCause a b := by
  cases hta : G.allocator a with
  | true => exact .of_allocator h hta
  | false =>
    refine (CausalPo.base ⟨h, hta, ?_⟩).reach
    rw [allocator_acc hb, (allocator_acc ha).symm.trans hta]
    cases G.tcgen05 b <;> simp

/-- From a thread's access through a later ordinary event. -/
theorem BasePath.po_acc {c : E} (h : G.BasePath b c) (hp : G.po a b) {t r k x} (ha : G.ev a = .own t r k (.acc x))
    (hb : G.tcgen05 b = false) : G.BaseCause a c := by
  cases hta : G.allocator a with
  | true => exact (BaseCause.of_allocator hp hta).path h
  | false => exact BasePath.reach ((CausalPo.ordinary hp ((allocator_acc ha).symm.trans hta) hb).base.trans h)

/-- Within one proxy, generic or in one CTA, and at one address, base causality is proxy-preserved. -/
theorem BaseCause.one_proxy (hb : G.BaseCause a b) (hne : a ≠ b) (hp : G.proxy a = G.proxy b)
    (hc : G.proxy a = .generic ∨ G.ctaOf a = G.ctaOf b) (ad : G.address a = G.address b := by simp) : G.ProxyPreserved a b :=
  ⟨hne, hc.symm.imp (⟨hb, hp, ·, ad⟩) fun ha =>
    ⟨b, hb, .inl ha, .inl ⟨hp.symm.trans ha, .inl ⟨ad, .refl⟩⟩⟩⟩

/-- Base causality between distinct generic events is causality. -/
theorem BaseCause.cause (hb : G.BaseCause a b) (hne : a ≠ b) (pa : G.proxy a = .generic)
    (pb : G.proxy b = .generic) (ad : G.address a = G.address b := by simp) : G.Cause a b :=
  .inl (hb.one_proxy hne (pa.trans pb.symm) (.inl pa) ad)

/-- Base causality in an admitted execution relates distinct events (`BaseAcyclic`). -/
theorem Admitted.base_ne (h : G.Admitted) (hb : G.BasePath a b) : a ≠ b := by
  rintro rfl
  exact h.baseAcyclic a hb

/-- Base causality between generic events of an admitted execution is causality. -/
theorem Admitted.base_cause (h : G.Admitted) (hb : G.BasePath a b) (pa : G.proxy a = .generic)
    (pb : G.proxy b = .generic) (ad : G.address a = G.address b := by simp) : G.Cause a b :=
  hb.reach.cause (h.base_ne hb) pa pb ad

/-- An allocator's step is a thread's update of the allocator. -/
theorem allocator_ev (h : G.allocator a) : ∃ t r k fp st u b v, G.ev a = .own t r k (.acc ⟨fp, .rmw st u b v⟩) ∧ u.obj := by
  simp only [allocator, Bool.and_eq_true] at h
  obtain ⟨ht, ha⟩ := h
  cases he : G.ev a with
  | own t r k e =>
    cases e with
    | acc e =>
      obtain ⟨fp, op⟩ := e
      cases op with
      | rmw st u b v => cases u <;> simp_all [tcgen05, Upd.obj]
      | _ => simp [tcgen05, he] at ht
    | _ => simp [acc?, he] at ha
  | _ => simp [tcgen05, he] at ht

/-- Program order relates distinct events in an admitted execution (`BaseAcyclic`; an allocator's step, `ScPerLoc`). -/
theorem Admitted.po_ne (h : G.Admitted) (hp : G.po a b) : a ≠ b := by
  rintro rfl
  cases ha : G.allocator a with
  | false => exact h.base_ne (CausalPo.base ⟨hp, ha, .inl rfl⟩) rfl
  | true =>
    obtain ⟨_, _, _, _, _, _, _, _, he, hu⟩ := allocator_ev ha
    have ho : G.obj a := by simp [obj, acc?, he, Op.mapR, Op.obj, hu]
    refine h.scPerLoc {a} ?_ ⟨a, rfl⟩ (.single (.inl hp))
    rintro ⟨_, rfl⟩ ⟨_, rfl⟩
    exact .inr ⟨ho, ho, fun _ => .rfl⟩

/-- Program order between generic events, as causality counts it, is causality. -/
theorem Admitted.causalPo_cause (h : G.Admitted) (hp : G.CausalPo a b) (pa : G.proxy a = .generic)
    (pb : G.proxy b = .generic) (ad : G.address a = G.address b := by simp) : G.Cause a b := h.base_cause hp.base pa pb ad

/-- Two of a thread's generic accesses in program order are in causality order (`BaseCause.of_po_acc`). -/
theorem Admitted.po_acc_cause (h : G.Admitted) (hp : G.po a b) {t r k x t' r' k' y}
    (ha : G.ev a = .own t r k (.acc x)) (hb : G.ev b = .own t' r' k' (.acc y)) (pa : G.proxy a = .generic)
    (pb : G.proxy b = .generic) (ad : G.address a = G.address b := by simp) : G.Cause a b :=
  (BaseCause.of_po_acc hp ha hb).cause (h.po_ne hp) pa pb ad

/-! ### Two cuts, each its definition's earlier form (must-fix 1, its) -/

/-- An event of a unit is that unit's event. -/
theorem unitOf_some {i : E} (h : G.issueOf a = some i) :
    ∃ b, G.ev a = .unit i b := by
  unfold issueOf at h
  split at h
  next i' b hb => exact ⟨b, by rw [hb, Option.some.inj h]⟩
  next => cases h

/-- The operation of a unit tells whether its event is a signal. -/
theorem obj_unit {i : E} {b : Access I.Loc E .unit} (he : G.ev a = .unit i b) :
    G.obj a = b.op.obj := by simp [obj, acc?, he]

/-- A completion reports work performed by a unit. -/
theorem CompletedBy.edge {x s : E} (h : G.CompletedBy x s) : ∃ i, G.IssueEdge i x := by
  rcases h.2 with ⟨⟨i, hi, -⟩, -⟩ | ⟨i, _, ⟨hi, -⟩, -⟩ <;> exact ⟨i, h.1, hi⟩

/-- **One crossing on the path** orders `x` before `y` across proxies: `x` reaches `f` and surfaces there (`Surfaces`),
`y` is generic or `f` is its proxy fence, and a path every operation takes goes on from `f` to `y`. -/
theorem ProxyPreserved.cross {x f y : E} (hne : x ≠ y) (hf : G.BaseCause x f) (hx : G.Surfaces x f)
    (hy : G.proxy y = .generic ∨ G.ProxyFence f f y) (path : G.BasePath f y)
    (ad : G.address x = G.address y := by simp) : G.ProxyPreserved x y :=
  ⟨hne, .inr ⟨f, hf, hx, hy.imp (⟨·, .inl ⟨ad, path.along x⟩⟩) fun hy =>
    ⟨f, f, hy, .inl ⟨ad, .refl⟩, .refl, path.along x⟩⟩⟩

/-- An asynchronous access of one CTA's shared memory is performed in that CTA (`ctaOf`). -/
theorem ctaOf_shared {a : E} {c : I.Cta} (ha : G.proxy a = .async)
    (h : ∀ l, G.In a l → G.space l = .shared ∧ G.home l = c) (hne : G.fp a ≠ [])
    (hl : ∀ l, G.In a l → I.Lone l := by intros; infer_instance) : G.ctaOf a = c := by
  obtain ⟨i, b, he, hi⟩ : ∃ i b, G.ev a = .unit i b ∧ (G.asyncOp i).any AsyncOp.asyncProxy := by
    cases he : G.ev a with
    | unit i b => exact ⟨i, b, rfl, by simp only [Exec.proxy, he] at ha; split_ifs at ha with h h <;> simp_all⟩
    | own => simp only [Exec.proxy, he] at ha; split at ha <;> simp_all
    | init => simp [Exec.proxy, he] at ha
  obtain ⟨t, r, k, x, hi⟩ : ∃ t r k x, G.ev i = .own t r k x := by
    cases hv : G.ev i <;> simp_all [Exec.asyncOp]
  simp only [Exec.ctaOf, Exec.thOf, he, hi]
  have hfp : G.fp a = b.fp := (fp_unit he).trans (Ids.Lone.map fun l h' => hl l (show l ∈ G.fp a by rwa [fp_unit he]))
  obtain ⟨l, L, hl⟩ := List.exists_cons_of_ne_nil (hfp ▸ hne)
  have := h l (by simp [Exec.In, hfp, hl])
  simp [hl, this.1, this.2]

/-- `fence.proxy.async.shared::cta` is a proxy fence of every asynchronous access of its own CTA's shared memory. -/
theorem ProxyFence.shared {f a : E} {t r k} (hf : G.ev f = .own t r k (.fence (.proxy (.sp .shared))))
    (ha : G.proxy a = .async) (hc : G.ctaOf a = G.ctaOf f)
    (h : ∀ l, G.In a l → G.space l = .shared ∧ G.home l = G.ctaOf f) : G.ProxyFence f f a := by
  refine ⟨by simp [hc], ?_⟩
  rw [hf]
  exact ⟨rfl, ha, fun l hl => ⟨(h l hl).1, fun _ => (h l hl).2⟩⟩

/-- Only a map read is in the tensormap proxy. -/
theorem proxy_ne_tensormap {x : E} (h : ∀ a, G.operand? x ≠ some (.map a)) : G.proxy x ≠ .tensormap := by
  cases he : G.ev x with
  | unit i a =>
    cases ho : a.op.operand? with
    | none => simp only [Exec.proxy, he, ho]; split_ifs <;> simp_all
    | some o =>
      cases o with
      | map b => exact absurd (by simp [Exec.operand?, Exec.acc?, he, ho]) (h b)
      | _ => simp only [Exec.proxy, he, ho]; split_ifs <;> simp_all
  | own => simp only [Exec.proxy, he]; split <;> simp_all
  | init => simp [Exec.proxy, he]

/-- A write is in no tensormap proxy: it reads no map. -/
theorem Writes.proxy_ne {x : E} (h : G.Writes x) : G.proxy x ≠ .tensormap := by
  refine proxy_ne_tensormap fun b ho => ?_
  obtain ⟨⟨p, op⟩, hacc, ho⟩ := Option.bind_eq_some_iff.mp ho
  have hw : op.writes := by
    unfold Exec.Writes at h
    split at h
    · simp_all [Exec.acc?]
    · simpa [hacc] using h
  cases op <;> simp_all [Op.operand?, Op.writes]

theorem Writes.proxy_ne_texture {x : E} (h : G.Writes x) : G.proxy x ≠ .texture := fun ht => by
  unfold Exec.proxy at ht
  split at ht
  · next he => simp [Exec.Writes, Exec.acc?, he, Op.mapR, Op.writes] at h
  · split_ifs at ht
  · cases ht

/-- Every object step reads. -/
theorem obj_reads {b : E} (h : G.obj b) : G.Reads b := by
  unfold Exec.obj at h
  unfold Exec.Reads
  cases hx : G.acc? b with
  | none => simp [hx] at h
  | some a =>
    obtain ⟨p, a⟩ := a
    simp only [Option.any_some] at h ⊢
    cases a <;> simp_all [Op.obj, Op.reads]

/-- A releasing write observed by an acquiring read that heads a pattern synchronizes with it. -/
theorem Sync.of_obs (hobs : G.Obs w r) (hrel : G.rel w = true)
    (hhead : G.HeadsAcquire r) (hacq : G.acq r = true) (hs : G.MorallyStrong w r) (hne : w ≠ r) : G.Sync w r :=
  ⟨.inr ⟨w, r, ⟨hrel, .inl rfl⟩, hobs, ⟨hhead, hacq, .inl rfl⟩⟩, hs, hne⟩

/-! ### A thread's events -/

theorem not_init_own {t r k x} (h : G.ev a = .own t r k x) : ¬G.IsInit a := by
  rintro ⟨l, v, h'⟩; rw [h] at h'; cases h'

theorem Reads.not_init (h : G.Reads a) : ¬G.IsInit a := by
  rintro ⟨_, _, he⟩
  simp [Reads, acc?, he] at h

theorem Remote.not_init {l : I.Loc} (h : G.Remote a l) : ¬G.IsInit a := by
  rintro ⟨l', v, he⟩
  obtain rfl : l = l' := by simpa [In, fp, he] using h.2.1
  exact h.2.2.2 (by simp [originCta, ctaOf, thOf, he])

theorem writes_of_owed (h : (G.wv w).owed) : G.Writes w := by
  unfold Writes
  unfold wv at h
  cases he : G.ev w <;> rw [he] at h
  · exact trivial
  all_goals
    cases hx : G.acc? w with
    | none => simp [hx, Val.owed] at h
    | some x =>
      obtain ⟨p, op⟩ := x
      cases op <;> simp [hx, Op.writes, Val.owed] at h ⊢

/-- Program order relates a thread's events, none an initial value. -/
theorem po_not_init (h : G.po a b) : ¬G.IsInit a := by
  obtain ⟨t, r, r', k, k', x, y, ha, -⟩ := h
  exact not_init_own ha

/-- A thread's event other than an `ld.global.nc` read is in the generic proxy: only a unit's body access is
asynchronous (S:7056–7066). -/
theorem proxy_own {t r k x} (h : G.ev a = .own t r k x) (hx : ∀ fp v, x ≠ .acc ⟨fp, .nc v⟩ := by simp) :
    G.proxy a = .generic := by
  unfold Exec.proxy
  rw [h]
  split <;> simp_all

/-- A thread's event is in the generic proxy where it is an object's step, strong or a write, as no `ld.global.nc` read
is. -/
theorem proxy_thread {t r k x} (h : G.ev a = .own t r k x) (hx : G.obj a ∨ G.strong a ∨ G.Writes a) : G.proxy a = .generic := by
  refine proxy_own h ?_
  rintro fp v rfl
  simp [Exec.obj, Exec.strong, Exec.scope?, Exec.Writes, Exec.acc?, h, Op.mapR, Op.obj, Op.scope?, Op.writes] at hx

/-- A unit's access is not in the texture proxy. -/
theorem unit_ne_texture {i : E} (h : G.issueOf a = some i) : G.proxy a ≠ .texture := fun ht => by
  unfold Exec.proxy at ht
  split at ht
  · next he => simp [Exec.issueOf, he] at h
  · split_ifs at ht
  · cases ht

/-- Only an `ld.global.nc` read is in the texture proxy. -/
theorem texture (h : G.proxy a = .texture) : ∃ t r k fp v, G.ev a = .own t r k (.acc ⟨fp, .nc v⟩) := by
  unfold Exec.proxy at h
  split at h
  · exact ⟨_, _, _, _, _, by assumption⟩
  · split_ifs at h
  · cases h

/-- Two thread accesses of one footprint, each an object step, are atomic with
each other (`Exec.AtomicWith`'s object clause), whatever their strength. -/
theorem AtomicWith.of_obj {t t' : I.Th} {r r' : I.Rec} {k k' : Nat} {fp : List I.Loc} {x y : Op Empty .thread}
    (ha : G.ev a = .own t r k (.acc ⟨fp, x⟩)) (hb : G.ev b = .own t' r' k' (.acc ⟨fp, y⟩)) (hx : x.obj = true)
    (hy : y.obj = true) : G.AtomicWith a b :=
  .inr ⟨by simp [Exec.obj, Exec.acc?, ha, hx], by simp [Exec.obj, Exec.acc?, hb, hy],
    fun l => by simp [Exec.In, Exec.fp, Ev.fp, ha, hb]⟩

theorem not_restrictedFence_acc {t r k fp x} (h : G.ev a = .own t r k (.acc ⟨fp, x⟩)) : ¬G.IsRestrictedFence a := by
  rintro ⟨t', r', k', c, h'⟩; rw [h] at h'; cases h'

theorem ScopeIncludes.strong (h : G.ScopeIncludes a b) : G.strong a := by
  unfold ScopeIncludes at h
  split at h <;> simp_all [Exec.strong]

/-- Every strong operation's scope includes its own CTA (S:7101–7103). -/
theorem ScopeIncludes.of_cta (h : G.ctaOf a = G.ctaOf b) (hs : G.strong a) : G.ScopeIncludes a b := by
  unfold ScopeIncludes
  split <;> simp_all [Exec.strong, cluOf, deviceOf, launchAt]

/-- Two accesses of one footprint, neither an `ld.global.nc`, of one thread or both strong at scopes including each other, are morally strong
(S:7099–7108). -/
theorem MorallyStrong.of_acc {t t' : I.Th} {r r' : I.Rec} {k k' : Nat} {fp : List I.Loc} {x y : Op Empty .thread}
    (ha : G.ev a = .own t r k (.acc ⟨fp, x⟩)) (hb : G.ev b = .own t' r' k' (.acc ⟨fp, y⟩))
    (hs : t = t' ∨ G.ScopeIncludes a b ∧ G.ScopeIncludes b a)
    (hx : ∀ v, x ≠ .nc v := by simp) (hy : ∀ v, y ≠ .nc v := by simp) : G.MorallyStrong a b := by
  refine ⟨?_, by rw [proxy_own ha (by simpa using hx), proxy_own hb (by simpa using hy)], fun _ _ =>
    ⟨fun l => by simp [Exec.In, Exec.fp, Ev.fp, ha, hb], .inl (by simp [Exec.address, Ev.fp, ha, hb])⟩⟩
  rcases hs with rfl | h
  · exact .inl ⟨t, r, k, _, r', k', _, ha, hb⟩
  · exact .inr h

theorem MorallyStrong.of_cta {t t' : I.Th} {r r' : I.Rec} {k k' : Nat} {fp : List I.Loc} {x y : Op Empty .thread}
    (ha : G.ev a = .own t r k (.acc ⟨fp, x⟩)) (hb : G.ev b = .own t' r' k' (.acc ⟨fp, y⟩))
    (hc : G.ctaOf a = G.ctaOf b) (hx : x.scope?.isSome) (hy : y.scope?.isSome) : G.MorallyStrong a b :=
  of_acc ha hb (.inr ⟨.of_cta hc (by simp [Exec.strong, Exec.scope?, Exec.acc?, ha, hx]),
    .of_cta hc.symm (by simp [Exec.strong, Exec.scope?, Exec.acc?, hb, hy])⟩)
    (by rintro v rfl; cases hx) (by rintro v rfl; cases hy)

/-- Morally strong events are atomic with each other. -/
theorem MorallyStrong.atomic (h : G.MorallyStrong a b) : G.AtomicWith a b := .inl h

/-- Moral strength is symmetric (S:7099–7108 states it of a pair). -/
theorem MorallyStrong.symm (h : G.MorallyStrong a b) : G.MorallyStrong b a := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, h2.symm, fun hb ha => ⟨fun l => ((h3 ha hb).1 l).symm,
    (h3 ha hb).2.imp .symm fun ⟨n, sa, sb⟩ => ⟨n.symm, sb, sa⟩⟩⟩
  rcases h1 with ⟨t, r, k, x, r', k', y, ea, eb⟩ | ⟨ca, cb⟩
  · exact .inl ⟨t, r', k', y, r, k, x, eb, ea⟩
  · exact .inr ⟨cb, ca⟩

theorem AtomicWith.symm (h : G.AtomicWith a b) : G.AtomicWith b a :=
  h.elim (fun m => .inl m.symm) fun ⟨oa, ob, s⟩ => .inr ⟨ob, oa, fun l => (s l).symm⟩

/-- An event atomic with another is atomic with itself. -/
theorem AtomicWith.self (h : G.AtomicWith a b) : G.AtomicWith a a := by
  rcases h with ⟨hs, -, -⟩ | ⟨oa, -, -⟩
  · refine .inl ⟨?_, rfl, fun _ _ => ⟨fun _ => Iff.rfl, .inl rfl⟩⟩
    rcases hs with ⟨t, r, k, x, -, -, -, ea, -⟩ | ⟨ca, -⟩
    · exact .inl ⟨t, r, k, x, r, k, x, ea, ea⟩
    · exact .inr ⟨.of_cta rfl ca.strong, .of_cta rfl ca.strong⟩
  · exact .inr ⟨oa, oa, fun _ => Iff.rfl⟩

theorem ne_of_conflict (hw : G.Writes a) (hi : ¬G.IsInit a) (hu : G.SameUnit a b → (G.operand? b).any (· != .acc))
    (hat : ¬G.AtomicWith a b) : a ≠ b := by
  rintro rfl
  cases he : G.ev a with
  | init => exact hi ⟨_, _, he⟩
  | own => exact hat (.inl ⟨.inl ⟨_, _, _, _, _, _, _, he, he⟩, rfl, fun _ _ => ⟨fun _ => Iff.rfl, .inl rfl⟩⟩)
  | unit i x =>
    have := hu ⟨i, by rw [issueOf, he], by rw [issueOf, he]⟩
    obtain ⟨_, o⟩ := x
    cases o <;> simp [operand?, acc?, he, Op.operand?, Writes, IsInit, Op.writes] at this hw

theorem SameWrite.symm (h : G.SameWrite a b) : G.SameWrite b a := by
  obtain ⟨ha, hb, hfp, hv, hn⟩ := h
  exact ⟨hb, ha, hfp.symm, hv.symm, hv ▸ hn⟩

/-- A pair one of which reads writes no number together (`SameWrite`). -/
theorem not_sameWrite_of_reads (h : G.Reads a ∨ G.Reads b) : ¬G.SameWrite a b :=
  fun ⟨ha, hb, _⟩ => h.elim ha.2 hb.2

theorem race_of {l : I.Loc} (ma : G.IsMemOp a) (mb : G.IsMemOp b) (ia : ¬G.IsInit a) (ib : ¬G.IsInit b)
    (la : G.In a l) (lb : G.In b l) (hw : G.Writes a ∨ G.Writes b) (hu : ¬G.SameUnit a b)
    (hat : ¬G.AtomicWith a b) (hab : ¬G.Cause a b) (hba : ¬G.Cause b a) (hs : ¬G.SameWrite a b) : G.Race := by
  rcases hw with hw | hw
  · exact ⟨l, a, b, hw, mb, ia, ib, la, lb, fun h => (hu h).elim, hat, hab, hba, hs⟩
  · exact ⟨l, b, a, hw, ma, ib, ia, lb, la, fun ⟨i, hb, ha⟩ => (hu ⟨i, ha, hb⟩).elim, fun h => hat h.symm, hba, hab,
      fun h => hs h.symm⟩

/-! ### Admitted executions -/

theorem Admitted.co_cycle (h : G.Admitted) (h₁ : G.co a b) (h₂ : G.co b a) : False := by
  obtain ⟨-, -, l, ha, -⟩ := h.wf.co_wf a b h₁
  exact h.wf.co_irrefl a (h.wf.co_trans a b a h₁ h₂ ⟨l, ha, ha⟩)

/-- PTX's atomicity (S:7419–7436), from sequential consistency per location (`ScPerLoc`): a read `r` that reads a byte
from a write `u` atomic with it (single-copy) or follows `u` in coherence (a read-modify-write) reads no byte from a
write before `u` in coherence, which would close a cycle of communication between the two. -/
theorem Admitted.atomic (h : G.Admitted) {l : I.Loc} (hr : G.rf w l r) {u : E} (hu : G.AtomicWith r u)
    (he : G.co u r ∨ ∃ k, G.rf u k r) : ¬G.co w u := by
  intro hc
  have hS : ∀ a b : ({r, u} : Set E), G.AtomicWith a b := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [hu.self, hu, hu.symm, hu.symm.self]
  have hur : G.Com u r := he.elim (fun q => .inr (.inl q)) fun ⟨k, q⟩ => .inl ⟨k, q⟩
  by_cases hne : r = u
  · subst hne
    exact h.scPerLoc _ hS ⟨r, .inl rfl⟩ (.single (.inr hur))
  have hin : G.In u l := by
    have hrl := (h.wf.rf_wf w l r hr).2.2.2
    rcases hu with ⟨-, -, hf⟩ | ⟨-, -, hf⟩
    · exact ((hf (.inl (h.wf.rf_wf w l r hr).2.1) (.inr (h.wf.co_wf w u hc).2.1)).1 l).1 hrl
    · exact (hf l).1 hrl
  exact h.scPerLoc _ hS ⟨r, .inl rfl⟩
    (.tail (b := ⟨u, .inr rfl⟩) (.single (.inr (.inr (.inr ⟨w, l, hr, hin, hne, hc⟩)))) (.inr hur))

/-- A read of one location reads from its source. -/
theorem ReadsFrom.of_lone {l : I.Loc} (hrf : G.rf w l r) (hl : ∀ l', G.In r l' → l' = l) : G.ReadsFrom w r :=
  ⟨⟨l, hrf⟩, fun l' hl' => (hl l' hl').symm ▸ hrf⟩

/-- **A read that takes a byte from a write atomic with it reads from that write**, where each other source is atomic with it
too, an initial value or earlier in coherence (`Admitted.atomic`): so a word that only strong, equally wide accesses or an
object's steps write is never read in a mixture. -/
theorem Admitted.readsFrom (h : G.Admitted) {l : I.Loc} (hrf : G.rf w l r)
    (hw : G.AtomicWith w r) (hat : ∀ v l, G.rf v l r → G.IsInit v ∨ G.AtomicWith v r ∨ G.co v w) : G.ReadsFrom w r := by
  have hwf := h.wf.rf_wf w l r hrf
  have hfp : G.SameFp w r := hw.elim (fun hs => (hs.2.2 (.inr hwf.1) (.inl hwf.2.1)).1) (·.2.2)
  refine ⟨⟨l, hrf⟩, fun l' hl' => ?_⟩
  obtain ⟨v, hv⟩ := h.wf.rf_total r l' hwf.2.1 hl'
  by_cases hne : v = w
  · exact hne ▸ hv
  have hvf := h.wf.rf_wf v l' r hv
  have hov : G.Overlap v w := ⟨l', hvf.2.2.1, (hfp l').2 hl'⟩
  have hno := h.atomic hv hw.symm (.inr ⟨l, hrf⟩)
  rcases hat v l' hv with hvi | hva | hc
  · exact (hno (h.wf.co_init v w hvi hwf.1 hov hne)).elim
  · exact ((h.wf.co_total v w hvf.1 hwf.1 hov hne).elim hno (h.atomic hrf hva.symm (.inr ⟨l', hv⟩))).elim
  · exact (hno hc).elim

/-- A read-modify-write follows its source with no intervening write atomic with it (S:7431–7436). -/
theorem Admitted.rmw_source (h : G.Admitted) {l : I.Loc} (hr : G.rf w l r) (hw : G.Writes r) :
    G.co w r ∧ ∀ u, G.AtomicWith u r → ¬(G.co w u ∧ G.co u r) :=
  ⟨h.rmwAfterSource w l r hr hw, fun _ hu ⟨p,q⟩ => h.atomic hr hu.symm (.inl q) p⟩

/-- No write reads itself (No Thin Air). -/
theorem Admitted.rf_self (h : G.Admitted) {l : I.Loc} (hrf : G.rf a l a) (_ : ¬G.IsInit a) : False :=
  h.noThinAir a (.single (.inr (.inr ⟨l, hrf⟩)))

/-- Time (D-TIME, at `Before`): nothing precedes itself, and no read returns a write it precedes (`NoThinAir`). -/
theorem Admitted.time (h : G.Admitted) : (∀ x, ¬G.Before x x) ∧ ∀ w l r, G.rf w l r → ¬G.Before r w :=
  ⟨h.noThinAir, fun w l _ hrf hb => h.noThinAir w (.head (.inr (.inr ⟨l, hrf⟩)) hb)⟩

/-- Coherence (S:7406–7407): a write causally before an overlapping write precedes it in coherence (`CohCause`'s
coherence arm, with `co_total`). -/
theorem Admitted.co_of_cause (h : G.Admitted) (ha : G.Writes a) (hb : G.Writes b) (hov : G.Overlap a b) (hne : a ≠ b)
    (hc : G.Cause a b) : G.co a b :=
  (h.wf.co_total a b ha hb hov hne).resolve_right fun hba =>
    h.cohCause b a (.inr (.inl hba)) hc

/-- A read returns no write causally after it (S:7574; `CohCause`'s reads-from arm). -/
theorem Admitted.not_cause_rf (h : G.Admitted) {l : I.Loc} (hrf : G.rf w l r) : ¬G.Cause r w :=
  h.cohCause w r (.inl ⟨l, hrf⟩)

/-- A read reads a byte from no write coherence-before a write of the byte causally before
the read (S:7576–7577; `CohCause`'s from-read arm, with `co_total`). -/
theorem Admitted.co_of_cause_rf (h : G.Admitted) {l : I.Loc} (hrf : G.rf w l r) {x : E}
    (hx : G.Writes x) (hxl : G.In x l) (hxw : x ≠ w) (hxr : x ≠ r) (hc : G.Cause x r) : G.co x w := by
  have hwf := h.wf.rf_wf w l r hrf
  refine (h.wf.co_total x w hx hwf.1 ⟨l, hxl, hwf.2.2.1⟩ hxw).resolve_right fun hwx => ?_
  exact h.cohCause r x (.inr (.inr ⟨w, l, hrf, hxl, Ne.symm hxr, hwx⟩)) hc

/-- A read never reads a byte's initial value when a write of the byte is causally before it. -/
theorem Admitted.no_read_init (h : G.Admitted) {l : I.Loc} (hrf : G.rf w l r)
    (hw : G.IsInit w) {x : E} (hx : G.Writes x) (hxl : G.In x l) (hxi : ¬G.IsInit x) (hxr : x ≠ r) (hc : G.Cause x r) :
    False := by
  have hwf := h.wf.rf_wf w l r hrf
  have hne : x ≠ w := fun e => hxi (e ▸ hw)
  exact h.co_cycle (h.co_of_cause_rf hrf hx hxl hne hxr hc) (h.wf.co_init w x hw hx ⟨l, hwf.2.2.1, hxl⟩ hne.symm)

/-- A read never reads a byte from a write that coherence puts before a write of the byte
causally before the read. -/
theorem Admitted.no_read_overwritten (h : G.Admitted) {l : I.Loc} (hrf : G.rf w l r) {x : E}
    (hx : G.Writes x) (hxl : G.In x l) (hxw : x ≠ w) (hxr : x ≠ r) (hc : G.Cause x r) (hco : G.co w x) : False :=
  h.co_cycle hco (h.co_of_cause_rf hrf hx hxl hxw hxr hc)

/-- An object update never evaluates to a number (`Upd.eval`): it yields an object's state, none, or leftover. -/
theorem obj_eval_ne_num {u : Upd} (hu : u.obj = true) (v : Val) (m : Nat) : u.eval v ≠ some (.num m) := by
  intro he
  cases u <;> simp only [Upd.obj] at hu <;>
    cases v <;> simp [Upd.eval, Upd.mbStep, BarState.arrive] at he <;>
    (try split_ifs at he) <;> simp_all

/-- A returned object comes from one of the sources. -/
theorem Returns.object_source {src : E → I.Loc → Prop} {fp : List I.Loc} {v : Val}
    (h : G.Returns src fp v) (ho : v.obj) : ∃ w l, src w l ∧ G.wv w = v := by
  rcases h with ⟨-,w,l,hw,he⟩ | ⟨⟨_,rfl,-⟩,-⟩
  · exact ⟨w,l,hw,he.symm⟩
  cases ho

/-- An object source forces an object result. -/
theorem Returns.obj_of {src : E → I.Loc → Prop} {fp : List I.Loc} {v : Val} {l : I.Loc}
    (h : G.Returns src fp v) (hs : src w l) (ho : (G.wv w).obj) : v.obj := by
  rcases h with ⟨h,-⟩ | ⟨-,parts⟩
  · exact h
  rw [(parts w l hs).1] at ho
  cases ho

/-- A read without any object source returns a number. -/
theorem Returns.number {src : E → I.Loc → Prop} {fp : List I.Loc} {v : Val} (h : G.Returns src fp v)
    (hs : ∀ w l, src w l → (G.wv w).obj = false) : ∃ n, v = .num n := by
  rcases h with ⟨ho,w,l,hw,rfl⟩ | ⟨⟨n,hv,-⟩,-⟩
  · rw [hs w l hw] at ho
    cases ho
  exact ⟨n,hv⟩

/-- A read whose value is a number has that number below its footprint's total width (`Exec.Returns`'s number bound). -/
theorem Admitted.rv_num_lt (h : G.Admitted) (hr : G.Reads r) {m : Nat}
    (hm : G.rv r = .num m) : m < 2 ^ ((G.fp r).map fun l => (G.space l).bits).sum := by
  rcases h.wf.rv_wf r hr with ⟨ho,-⟩ | ⟨⟨n, hn, hb⟩,-⟩
  · rw [hm] at ho; cases ho
  rw [hm, Val.num.injEq] at hn
  exact hn.symm ▸ hb

/-- A read returning an object's state with every byte from one write returns that write's value (`Returns`). -/
theorem Admitted.rv_obj (h : G.Admitted) (hr : G.Reads r) (hall : ∀ l, G.In r l → G.rf w l r)
    (ho : (G.rv r).obj = true) : G.rv r = G.wv w := by
  obtain ⟨w', l, hw', hv⟩ := (h.wf.rv_wf r hr).object_source ho
  rw [← hv, h.wf.rf_unique w' w l r hw' (hall l (h.wf.rf_wf w' l r hw').2.2.2)]

/-- **A one-location word.** Where every event touching `l` touches only `l`, a read of `l` returns its source's value,
where that is an object's state (`Returns`). -/
theorem Admitted.rv_one (h : G.Admitted) {l : I.Loc} (hone : ∀ e l', G.In e l → G.In e l' → l' = l)
    (hrf : G.rf w l r) (ho : (G.wv w).obj = true) : G.rv r = G.wv w := by
  obtain ⟨-, hr, -, hrl⟩ := h.wf.rf_wf w l r hrf
  have ret := h.wf.rv_wf r hr
  obtain ⟨w', l', hw', hv⟩ := ret.object_source (ret.obj_of hrf ho)
  obtain rfl : l' = l := hone r l' hrl (h.wf.rf_wf w' l' r hw').2.2.2
  rw [← hv, h.wf.rf_unique w' w l' r hw' hrf]

/-- A read that returns every byte of its footprint from one write of the same footprint returns its value
(`Returns`: from an object's state, that state; else that write's value, which fits its bytes). `hfits` gives the
write's value as an object's state (and the footprint nonempty, witnessing a source for that state) or as a number
below its footprint's width at a uniform byte width `k` (`Exec.Returns`'s number bound). -/
theorem Admitted.rv_eq (h : G.Admitted) (hr : G.Reads r) (hall : ∀ l, G.In r l → G.rf w l r)
    (hfp : G.fp w = G.fp r)
    (hfits : ((G.wv w).obj = true ∧ G.fp r ≠ []) ∨
      ∃ m k, G.wv w = .num m ∧ (∀ l ∈ G.fp r, (G.space l).bits = k) ∧ m < 2 ^ (k * (G.fp r).length)) :
    G.rv r = G.wv w := by
  rcases h.wf.rv_wf r hr with ⟨-,w',l,hw',hv⟩ | ⟨⟨n, hrv, hrvb⟩, parts⟩
  · rw [hv, h.wf.rf_unique w' w l r hw' (hall l (h.wf.rf_wf w' l r hw').2.2.2)]
  rcases hfits with ⟨hwobj, hne⟩ | ⟨m, k, hwm, hk, hwb⟩
  · obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ hne
    rw [(parts w l (hall l hl)).1] at hwobj
    cases hwobj
  · rw [hrv, hwm]; congr 1
    rw [width_sum hk] at hrvb
    refine num_eq_of_parts (k := k) hrvb hwb fun i hi => ?_
    have hl : (G.fp r)[i]? = some (G.fp r)[i] := List.getElem?_eq_getElem hi
    have hkl : (G.space (G.fp r)[i]).bits = k := hk _ (List.getElem_mem hi)
    have := (parts w (G.fp r)[i] (hall _ (List.getElem_mem hi))).2 i i (bits m (k * i) k)
      hl (by rw [hfp]; exact hl)
      (by rw [hwm, hkl, Val.part])
    rw [hrv, hkl, Val.part, Option.some.injEq] at this
    exact this

/-- A read never returns leftover contents (`Returns`: an object's state, else a number). -/
theorem Admitted.rv_ne_leftover (h : G.Admitted) (hr : G.Reads r) : G.rv r ≠ .leftover := by
  intro he
  rcases h.wf.rv_wf r hr with ⟨ho,-⟩ | ⟨⟨_, hn, -⟩,-⟩
  · rw [he] at ho; cases ho
  cases he.symm.trans hn

/-- A thread's read-modify-write whose update writes no leftover contents writes none: it writes its update of what it
read, or what it read, which is none (`rv_ne_leftover`). -/
theorem Admitted.wv_rmw (h : G.Admitted) {t : I.Th} {q : I.Rec} {k : Nat} {fp : List I.Loc} {s : Strength (Rd × Wr)}
    {u : Upd} {bk : Option (Use .thread)} {v : Val} (he : G.ev a = .own t q k (.acc ⟨fp, .rmw s u bk v⟩))
    (hu : ∀ v', u.eval v' ≠ some .leftover) : G.wv a ≠ .leftover := by
  have hv : v ≠ .leftover := by
    simpa [Exec.rv, he, Op.rv?, Exec.acc?] using
      h.rv_ne_leftover (r := a) (by simp [Exec.Reads, Exec.acc?, he, Op.reads])
  simp only [Exec.wv, he, Exec.acc?, Op.rmw_mapR]
  cases hev : u.eval v with
  | none => simpa using hv
  | some x =>
    rintro (rfl : x = .leftover)
    exact hu v hev

/-- What the lookup returns of a thread's access. -/
theorem acc_own {e : E} {t : I.Th} {r : I.Rec} {k : Nat} {fp : List I.Loc} {x : Op Empty .thread}
    (he : G.ev e = .own t r k (.acc ⟨fp, x⟩)) : ⟨.thread, x.mapR Empty.elim⟩ ∈ G.acc? e := by
  simp [Exec.acc?, he]

/-- **An event's access** is a thread's access or a unit's (`Exec.acc?`). -/
theorem acc_cases {e : E} {a : Σ p, Op E p} (h : a ∈ G.acc? e) :
    (∃ t r k fp x, G.ev e = .own t r k (.acc ⟨fp, x⟩) ∧ a = ⟨.thread, x.mapR Empty.elim⟩) ∨
      ∃ i b, G.ev e = .unit i b ∧ a = ⟨.unit, b.op⟩ := by
  cases hev : G.ev e with
  | own t r k x =>
    cases x with
    | acc b =>
      rw [Option.mem_def, Exec.acc?, hev] at h
      exact .inl ⟨t, r, k, b.fp, b.op, rfl, (Option.some.inj h).symm⟩
    | _ => simp [Exec.acc?, hev] at h
  | unit i b =>
    rw [Option.mem_def, Exec.acc?, hev] at h
    exact .inr ⟨i, b, rfl, (Option.some.inj h).symm⟩
  | _ => simp [Exec.acc?, hev] at h

/-- A thread's read operation heads an acquire pattern if it blocks whenever it is a query. -/
theorem heads_own {e : E} {t : I.Th} {r : I.Rec} {k : Nat} {fp : List I.Loc} {x : Op Empty .thread}
    (he : G.ev e = .own t r k (.acc ⟨fp, x⟩)) (h1 : x.readOp = true)
    (h2 : x.query = true → x.blocks = true) : G.HeadsAcquire e :=
  ⟨⟨.thread, x.mapR Empty.elim⟩, by simp [Exec.acc?, he], by simpa using h1,
    fun hq => by simpa using h2 (by simpa using hq)⟩

/-- A thread's blocking access answers true on what it read (`WaitsSatisfied`). -/
theorem Admitted.blocks_answers (h : G.Admitted) {e : E} {t : I.Th} {r : I.Rec} {k : Nat} {fp : List I.Loc}
    {x : Op Empty .thread} (he : G.ev e = .own t r k (.acc ⟨fp, x⟩)) (hb : x.blocks = true) : x.answers = true := by
  simpa using h.waitsSatisfied e ⟨.thread, x.mapR Empty.elim⟩ (by simp [Exec.acc?, he]) (by simpa using hb)

/-- **No state is forged for an object access** (S:28747–28750; Q16): an access that is defined on no
number and reads no byte of an object's state (bytes no `mbarrier.init` wrote: leftover contents, S:4177–4179) returns
a number (`Returns`), so the execution is `Invalid`. -/
theorem Admitted.invalid_of_num (h : G.Admitted) {e : E} {t : I.Th} {r : I.Rec} {k : Nat} {fp : List I.Loc} {a : Op Empty .thread}
    (he : G.ev e = .own t r k (.acc ⟨fp, a⟩)) (ha : a.reads = true) (hnum : ∀ n, (a.withVal (.num n)).defined = false)
    (hno : ∀ w l, G.rf w l e → (G.wv w).obj = false) : G.Invalid := by
  have hr : G.Reads e := by simp [Reads, acc?, he, ha]
  obtain ⟨n, hn⟩ := (h.wf.rv_wf e hr).number hno
  refine Or.inl ⟨e, ⟨.thread, a.mapR Empty.elim⟩, by simp [acc?, he], ?_⟩
  simp only [Op.defined_mapR]
  cases a with
  | read s l v => simp [rv, acc?, he, Op.mapR, Op.rv?] at hn; subst hn; simpa [Op.withVal] using hnum n
  | nc v => simp [Op.withVal, Op.defined, Val.obj] at hnum
  | rmw s u b v => simp [rv, acc?, he, Op.mapR, Op.rv?] at hn; subst hn; simpa [Op.withVal] using hnum n
  | write => simp [Op.reads] at ha
  | fresh => simp [Op.reads] at ha

/-- An mbarrier update (`arrive`, `expect_tx`, an arrive-on) is defined on no number. -/
theorem mb_num {s : Strength (Rd × Wr)} {arr : Nat} {tx : Int} {b : Option (Use .thread)} (n : Nat) :
    (Op.rmw (R := Empty) s (.mb arr tx) b (.num n)).defined = false := rfl

/-- A parity query or wait (`test_wait`, `try_wait`) is defined on no number. -/
theorem parity_num {s : Strength Rd} {odd : Bool} (n : Nat) :
    (Op.read (R := Empty) s (.test (.parity odd)) (.num n)).defined = false ∧
      (Op.read (R := Empty) s (.wait (.parity odd)) (.num n)).defined = false := by
  simp [Op.defined, Cond.eval]

/-! ### A counted footprint

Read-modify-writes `A` of one footprint, atomic with each other and its only writes but its initial values and writes
after all of them (`CountedFp`): each reads every byte from its immediate coherence predecessor in `A`, or from the
initial values where none precedes it (`src`, `pred`, by Atomicity), so each reads the value for the set of those
coherence-before it, for any fold `P` the initial read starts and each write steps (`count`, by induction on that set).
A word of object updates is one (`of_word`): a barrier's word (`bar_state`, `bar_count`) and a counter
(`Proofs/Kit/Counter.lean`) are read through it. -/

section Counted

open Classical

/-- **A counted footprint**: the bytes `fp`, written only by their initial values, by the read-modify-writes `A`, each
of footprint `fp`, writing no leftover contents, atomic with each other, and by writes coherence-after all of `A`. -/
structure CountedFp (G : Exec I E) (fp : List I.Loc) (A : Finset E) : Prop where
  ne : fp ≠ []
  writes : ∀ w l, G.Writes w → l ∈ fp → G.In w l → G.IsInit w ∨ w ∈ A ∨ ∀ a ∈ A, G.co a w
  rmw : ∀ a ∈ A, G.Reads a ∧ G.Writes a ∧ G.fp a = fp ∧ ¬G.IsInit a ∧ G.wv a ≠ .leftover
  atomic : ∀ a ∈ A, ∀ b ∈ A, G.AtomicWith a b
  uniform : ∃ k, ∀ l ∈ fp, (G.space l).bits = k
  fit : ∀ a ∈ A, ∀ m, G.wv a = .num m → m < 2 ^ (fp.map fun l => (G.space l).bits).sum

namespace CountedFp

variable {fp : List I.Loc} {A : Finset E}

theorem mem_fp (hc : G.CountedFp fp A) {a : E} (ha : a ∈ A) {l : I.Loc} : G.In a l ↔ l ∈ fp := by
  show l ∈ G.fp a ↔ _
  rw [(hc.rmw a ha).2.2.1]

/-- **What one reads, byte by byte**: a byte it reads comes from a read-modify-write coherence-before it with none
between (Atomicity), or from an initial value, when none precedes it. -/
theorem src (h : G.Admitted) (hc : G.CountedFp fp A) {a w : E} {l : I.Loc} (ha : a ∈ A) (hrf : G.rf w l a) :
    (w ∈ A ∧ G.co w a ∧ ∀ b ∈ A, G.co b a → b = w ∨ G.co b w) ∨ (G.IsInit w ∧ ∀ b ∈ A, ¬G.co b a) := by
  obtain ⟨-, hwa, -, -, -⟩ := hc.rmw a ha
  obtain ⟨hww, -, hlw, hla⟩ := h.wf.rf_wf w l a hrf
  have hl : l ∈ fp := (hc.mem_fp ha).1 hla
  obtain ⟨hco, hat⟩ := h.rmw_source hrf hwa
  have hinA : ∀ b ∈ A, G.In b l := fun b hb => (hc.mem_fp hb).2 hl
  rcases hc.writes w l hww hl hlw with hwi | hwA | hlate
  · refine .inr ⟨hwi, fun b hb hba => ?_⟩
    have hbw : b ≠ w := fun e => (hc.rmw b hb).2.2.2.1 (e ▸ hwi)
    exact hat b (hc.atomic b hb a ha)
      ⟨h.wf.co_init w b hwi (hc.rmw b hb).2.1 ⟨l, hlw, hinA b hb⟩ hbw.symm, hba⟩
  · refine .inl ⟨hwA, hco, fun b hb hba => ?_⟩
    by_cases hbw : b = w
    · exact .inl hbw
    · rcases h.wf.co_total b w (hc.rmw b hb).2.1 hww ⟨l, hinA b hb, hlw⟩ hbw with h1 | h1
      · exact .inr h1
      · exact absurd ⟨h1, hba⟩ (hat b (hc.atomic b hb a ha))
  · exact (h.co_cycle (hlate a ha) hco).elim

/-- **One source for the whole footprint**: each reads every byte from its immediate coherence predecessor `p` in `A`
(those before it being `p` and those before `p`), or every byte from the initial values, none in `A` before it. -/
theorem pred (h : G.Admitted) (hc : G.CountedFp fp A) {a : E} (ha : a ∈ A) :
    (∃ p ∈ A, G.co p a ∧ (∀ l, G.In a l → G.rf p l a) ∧
      A.filter (G.co · a) = insert p (A.filter (G.co · p)) ∧ p ∉ A.filter (G.co · p)) ∨
    ((∀ l w, G.rf w l a → G.IsInit w) ∧ A.filter (G.co · a) = ∅) := by
  obtain ⟨hrd, hwa, -, hai, -⟩ := hc.rmw a ha
  obtain ⟨l0, hl0⟩ := List.exists_mem_of_ne_nil fp hc.ne
  have hla0 : G.In a l0 := (hc.mem_fp ha).2 hl0
  obtain ⟨p, hrf0⟩ := h.wf.rf_total a l0 hrd hla0
  rcases src h hc ha hrf0 with ⟨hpA, hpa, hpim⟩ | ⟨hpi, hnone⟩
  · refine .inl ⟨p, hpA, hpa, fun l hl => ?_, ?_, fun hm => h.wf.co_irrefl p (Finset.mem_filter.1 hm).2⟩
    · obtain ⟨w, hrf⟩ := h.wf.rf_total a l hrd hl
      rcases src h hc ha hrf with ⟨hwA, hwa', hwim⟩ | ⟨-, hnone⟩
      · rcases hwim p hpA hpa with rfl | h1
        · exact hrf
        · rcases hpim w hwA hwa' with rfl | h2
          · exact hrf
          · exact (h.co_cycle h1 h2).elim
      · exact (hnone p hpA hpa).elim
    · ext b
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hb, hba⟩
        rcases hpim b hb hba with rfl | h1
        · exact .inl rfl
        · exact .inr ⟨hb, h1⟩
      · rintro (rfl | ⟨hb, hbp⟩)
        · exact ⟨hpA, hpa⟩
        · exact ⟨hb, h.wf.co_trans _ _ _ hbp hpa ⟨l0, (hc.mem_fp hb).2 hl0, hla0⟩⟩
  · refine .inr ⟨fun l w hrf => ?_, Finset.filter_eq_empty_iff.2 fun b hb hba => hnone b hb hba⟩
    rcases src h hc ha hrf with ⟨hwA, hwa', -⟩ | ⟨hwi, -⟩
    · exact (hnone w hwA hwa').elim
    · exact hwi

/-- **Each reads the value for the set before it**: where a read of the initial values is the value for none (`P ∅`)
and the write of one reading the value for the set before it is the value for that set and itself, each reads the
value for the set of those coherence-before it. -/
theorem count (h : G.Admitted) (hc : G.CountedFp fp A) {P : Finset E → Val → Prop}
    (h0 : ∀ a ∈ A, (∀ l w, G.rf w l a → G.IsInit w) → P ∅ (G.rv a))
    (hstep : ∀ a ∈ A, P (A.filter (G.co · a)) (G.rv a) → P (insert a (A.filter (G.co · a))) (G.wv a)) :
    ∀ a ∈ A, P (A.filter (G.co · a)) (G.rv a) := by
  suffices H : ∀ m, ∀ a ∈ A, (A.filter (G.co · a)).card = m → P (A.filter (G.co · a)) (G.rv a) from
    fun a ha => H _ a ha rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a ha hm
  rcases pred h hc ha with ⟨p, hpA, -, hall, hins, hpn⟩ | ⟨hinit, h0'⟩
  · have hcard : (A.filter (G.co · a)).card = (A.filter (G.co · p)).card + 1 := by
      rw [hins, Finset.card_insert_of_notMem hpn]
    have hrv : G.rv a = G.wv p := h.rv_eq (hc.rmw a ha).1 hall
      (by rw [(hc.rmw p hpA).2.2.1, (hc.rmw a ha).2.2.1])
      (by
        by_cases ho : (G.wv p).obj = true
        · exact Or.inl ⟨ho, by rw [(hc.rmw a ha).2.2.1]; exact hc.ne⟩
        · obtain ⟨m, hm⟩ : ∃ m, G.wv p = .num m := by
            cases hwv : G.wv p with
            | num m => exact ⟨m, rfl⟩
            | leftover => exact absurd hwv (hc.rmw p hpA).2.2.2.2
            | _ => simp [hwv, Val.obj] at ho
          obtain ⟨k, hk⟩ := hc.uniform
          refine Or.inr ⟨m, k, hm, by rw [(hc.rmw a ha).2.2.1]; exact hk, ?_⟩
          rw [(hc.rmw a ha).2.2.1, ← width_sum hk]
          exact hc.fit p hpA m hm)
    rw [hins, hrv]
    exact hstep p hpA (ih _ (by omega) p hpA rfl)
  · rw [h0']
    exact h0 a ha hinit

/-- **A word of object updates is a counted footprint**: the one location `l`, whose writes are its initial value and
the arrivals `A`, each a thread's read-modify-write of `l` by an object's update that writes no leftover contents. -/
theorem of_word (h : G.Admitted) {l : I.Loc} [hl : I.Lone l] (hw : ∀ w, G.Writes w → G.In w l → G.IsInit w ∨ w ∈ A)
    (harr : ∀ a ∈ A, ∃ t q k s u v, G.ev a = .own t q k (.acc ⟨[l], .rmw s u none v⟩) ∧ u.obj = true ∧
      ∀ v', u.eval v' ≠ some .leftover) : G.CountedFp [l] A where
  ne := by simp
  writes w l' hw' hl' hwl := by
    rw [List.mem_singleton] at hl'
    subst hl'
    exact (hw w hw' hwl).imp_right .inl
  rmw a ha := by
    obtain ⟨t, q, k, s, u, v, he, -, hu⟩ := harr a ha
    exact ⟨by simp [Exec.Reads, Exec.acc?, he, Op.reads], by simp [Exec.Writes, Exec.acc?, he, Op.writes],
      by simp [fp_own he, Ev.fp, hl.byte], not_init_own he, h.wv_rmw he hu⟩
  atomic a ha b hb := by
    obtain ⟨t, q, k, s, u, v, he, ho, -⟩ := harr a ha
    obtain ⟨t', q', k', s', u', v', he', ho', -⟩ := harr b hb
    exact AtomicWith.of_obj he he' (by simp [Op.obj, ho]) (by simp [Op.obj, ho'])
  uniform := ⟨(G.space l).bits, fun l' hl' => by rw [List.mem_singleton.1 hl']⟩
  fit a ha m hm := by
    obtain ⟨t, q, k, s, u, v, he, hobj, hu⟩ := harr a ha
    have hwv : G.wv a = (u.eval v).getD v := by simp [Exec.wv, he, Exec.acc?]
    rw [hwv] at hm
    have hvm : v = .num m := by
      cases hev : u.eval v with
      | none => rw [hev] at hm; simpa using hm
      | some v' => rw [hev] at hm; simp only [Option.getD_some] at hm
                   exact absurd (hm ▸ hev) (obj_eval_ne_num hobj v m)
    have hrd : G.Reads a := by simp [Exec.Reads, Exec.acc?, he, Op.reads]
    have hrva : G.rv a = .num m := by simp [Exec.rv, he, Exec.acc?, Op.rv?, hvm]
    have hlt := h.rv_num_lt hrd hrva
    rwa [show G.fp a = [l] by simp [fp_own he, Ev.fp, hl.byte]] at hlt

/-- **An earlier one reaches a later one through the reads-from between them**, each step atomic (the chain of
`Obs`'s second arm). -/
theorem chain (h : G.Admitted) (hc : G.CountedFp fp A) :
    ∀ a ∈ A, ∀ b ∈ A, G.co a b → Relation.TransGen (fun a b => G.ReadsFrom a b ∧ G.AtomicWith a b) a b := by
  suffices H : ∀ m, ∀ b ∈ A, (A.filter (G.co · b)).card = m → ∀ a ∈ A, G.co a b →
      Relation.TransGen (fun a b => G.ReadsFrom a b ∧ G.AtomicWith a b) a b from
    fun a ha b hb => H _ b hb rfl a ha
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro b hb hm a ha hab
  obtain ⟨l0, hl0⟩ := List.exists_mem_of_ne_nil fp hc.ne
  rcases pred h hc hb with ⟨p, hpA, -, hall, hins, hpn⟩ | ⟨-, h0⟩
  · have hhop : G.ReadsFrom p b ∧ G.AtomicWith p b := ⟨⟨⟨l0, hall l0 ((hc.mem_fp hb).2 hl0)⟩, hall⟩, hc.atomic p hpA b hb⟩
    have hmem : a ∈ insert p (A.filter (G.co · p)) := hins ▸ Finset.mem_filter.2 ⟨ha, hab⟩
    rcases Finset.mem_insert.1 hmem with rfl | hap
    · exact .single hhop
    · have hcard : (A.filter (G.co · b)).card = (A.filter (G.co · p)).card + 1 := by
        rw [hins, Finset.card_insert_of_notMem hpn]
      exact .tail (ih _ (by omega) p hpA rfl a ha (Finset.mem_filter.1 hap).2) hhop
  · exact absurd (Finset.mem_filter.2 ⟨ha, hab⟩) (h0 ▸ Finset.notMem_empty a)

end CountedFp

end Counted

/-! ### A CTA barrier's word -/

section Phase

variable {l : I.Loc} {A : Finset E}

open Classical in
/-- **A barrier's word, arrival by arrival, while its arrivals fall short of the count.** On a one-location word whose
initial value is the first phase with no arrivals and whose non-initial writes are the arrivals `A` (each an object step
adding its weight `wt a`, more than none, naming count `q` at `n` threads, `Upd.bar`), all weighing `n` at most, every arrival reads the
first phase holding the weights of the arrivals coherence-before it, at the count named `q` once one has arrived
(`CountedFp.count`). -/
theorem bar_state [hl : I.Lone l] (h : G.Admitted) (hone : ∀ e l', G.In e l → G.In e l' → l' = l)
    (hw : ∀ w, G.Writes w → G.In w l → G.IsInit w ∨ w ∈ A) {q n : Nat} {wt : E → Nat}
    (harr : ∀ a ∈ A, ∃ t r k s u, G.ev a = .own t r k (.acc ⟨[l], .rmw s (.bar (q, none) 0 n (wt a)) none u⟩))
    (hinit : ∀ w, G.IsInit w → G.In w l → G.wv w = .bar ⟨[], 0, (0, none), 0⟩)
    (hsum : ∑ b ∈ A, wt b ≤ n) (hpos : ∀ a ∈ A, 0 < wt a) : ∀ a ∈ A,
      ∃ c, G.rv a = .bar ⟨[], ∑ b ∈ A.filter (G.co · a), wt b, c, 0⟩ ∧ (c = (q, none) ∨ ∑ b ∈ A.filter (G.co · a), wt b = 0) := by
  classical
  have hc := CountedFp.of_word h hw fun a ha => let ⟨t, r, k, s, u, he⟩ := harr a ha
    ⟨t, r, k, s, _, u, he, rfl, fun v => by cases v <;> simp [Upd.eval]⟩
  have hev : ∀ a ∈ A, G.wv a = ((Upd.bar (q, none) 0 n (wt a)).eval (G.rv a)).getD (G.rv a) := fun a ha => by
    obtain ⟨t, r, k, s, u, he⟩ := harr a ha
    simp [Exec.wv, Exec.rv, he, Op.rv?, Exec.acc?]
  -- an arrival writes the first phase while the arrivals up to it weigh less than the count
  have H := hc.count h (P := fun S v => ∑ b ∈ S, wt b < n →
      ∃ c, v = .bar ⟨[], ∑ b ∈ S, wt b, c, 0⟩ ∧ (c = (q, none) ∨ ∑ b ∈ S, wt b = 0))
    (fun a ha hinit' _ => by
      obtain ⟨hrd, -, -, hai, -⟩ := hc.rmw a ha
      obtain ⟨w, hrf⟩ := h.wf.rf_total a l hrd ((hc.mem_fp ha).2 (List.mem_singleton_self l))
      have hwl : G.In w l := (h.wf.rf_wf w l a hrf).2.2.1
      have hwi := hinit' l w hrf
      refine ⟨(0, none), ?_, .inr (by simp)⟩
      rw [h.rv_one hone hrf (by simp [hinit w hwi hwl, Val.obj]), hinit w hwi hwl]
      simp)
    (fun a ha hP hlt => by
      have hn : a ∉ A.filter (G.co · a) := fun hm => h.wf.co_irrefl a (Finset.mem_filter.1 hm).2
      rw [Finset.sum_insert hn] at hlt ⊢
      obtain ⟨c, hcv, hc'⟩ := hP (by omega)
      refine ⟨(q, none), ?_, .inl rfl⟩
      rw [hev a ha, hcv]
      rcases hc' with rfl | hc0
      · simp [Upd.eval, BarState.arrive, Nat.add_comm] <;> omega
      · rw [hc0] at hlt ⊢; simp [Upd.eval, BarState.arrive] <;> omega)
  -- the arrivals before `a` are others than `a`, so they weigh less than the count
  intro a ha
  have hn : a ∉ A.filter (G.co · a) := fun hm => h.wf.co_irrefl a (Finset.mem_filter.1 hm).2
  have hle := Finset.sum_le_sum_of_subset (f := wt) (Finset.insert_subset ha (Finset.filter_subset (G.co · a) A))
  rw [Finset.sum_insert hn] at hle
  have := hpos a ha
  exact H a ha (by omega)

/-- **A barrier's word stays in its first phase while its arrivals fall short of the count**: on `bar_state`'s word,
every arrival reads the first phase. -/
theorem bar_phase [hl : I.Lone l] (h : G.Admitted) (hone : ∀ e l', G.In e l → G.In e l' → l' = l)
    (hw : ∀ w, G.Writes w → G.In w l → G.IsInit w ∨ w ∈ A) {q n : Nat} {wt : E → Nat}
    (harr : ∀ a ∈ A, ∃ t r k s u, G.ev a = .own t r k (.acc ⟨[l], .rmw s (.bar (q, none) 0 n (wt a)) none u⟩))
    (hinit : ∀ w, G.IsInit w → G.In w l → G.wv w = .bar ⟨[], 0, (0, none), 0⟩)
    (hsum : ∑ b ∈ A, wt b ≤ n) (hpos : ∀ a ∈ A, 0 < wt a) : ∀ a ∈ A, (G.rv a).phase = 0 := fun a ha => by
  obtain ⟨c, hc, -⟩ := bar_state h hone hw harr hinit hsum hpos a ha
  rw [hc]; rfl

open Classical in
/-- **A wait for the first phase has every arrival in its history.** On `bar_state`'s word, a wait for the first phase's
completion (`Cond.past 0`) that answers reads the arrival completing the phase, which holds the count, so every other
arrival is coherence-before it (`bar_state`) and in its history (`CountedFp.chain`). -/
theorem bar_obs [hl : I.Lone l] (h : G.Admitted) (hone : ∀ e l', G.In e l → G.In e l' → l' = l)
    (hw : ∀ w, G.Writes w → G.In w l → G.IsInit w ∨ w ∈ A) {q n : Nat} {wt : E → Nat}
    (harr : ∀ a ∈ A, ∃ t r k s u, G.ev a = .own t r k (.acc ⟨[l], .rmw s (.bar (q, none) 0 n (wt a)) none u⟩))
    (hinit : ∀ w, G.IsInit w → G.In w l → G.wv w = .bar ⟨[], 0, (0, none), 0⟩)
    (hsum : ∑ b ∈ A, wt b ≤ n) (hpos : ∀ a ∈ A, 0 < wt a) {t : I.Th} {r : I.Rec} {k : Nat} {sb : Strength Rd}
    {v : Val} (hb : G.ev b = .own t r k (.acc ⟨[l], .read sb (.wait (.past 0)) v⟩)) :
    ∀ a ∈ A, Relation.TransGen (fun a b => G.ReadsFrom a b ∧ G.AtomicWith a b) a b := by
  classical
  intro a ha
  have hev : ∀ a ∈ A, G.wv a = ((Upd.bar (q, none) 0 n (wt a)).eval (G.rv a)).getD (G.rv a) := fun a ha => by
    obtain ⟨t, r, k, s, u, he⟩ := harr a ha
    simp [Exec.wv, Exec.rv, he, Op.rv?, Exec.acc?]
  have hrd : G.Reads b := by simp [Exec.Reads, Exec.acc?, hb, Op.reads]
  have hbi := not_init_own hb
  have hbl : G.In b l := by simp [Exec.In, fp_own hb, Ev.fp, hl.byte]
  have hans := h.blocks_answers hb (by simp [Op.blocks])
  have hrv0 : G.rv b = v := by simp [Exec.rv, hb, Op.rv?, Exec.acc?]
  simp only [Exec.acc?, hb, Option.map_some, Option.getD_some, Op.answers, beq_iff_eq, Op.mapR] at hans
  obtain ⟨w, hrf⟩ := h.wf.rf_total b l hrd hbl
  obtain ⟨hww, -, hlw, -⟩ := h.wf.rf_wf w l b hrf
  rcases hw w hww hlw with hwi | hwA
  · have hrv : G.rv b = G.wv w := h.rv_one hone hrf (by simp [hinit w hwi hlw, Val.obj])
    rw [hrv0, hinit w hwi hlw] at hrv
    rw [hrv] at hans
    simp [Cond.eval, BarState.phase] at hans
  · obtain ⟨c, hcw, hc⟩ := bar_state h hone hw harr hinit hsum hpos w hwA
    have hwn : w ∉ A.filter (G.co · w) := fun hm' => h.wf.co_irrefl w (Finset.mem_filter.1 hm').2
    have hsub : insert w (A.filter (G.co · w)) ⊆ A := Finset.insert_subset hwA (Finset.filter_subset _ _)
    have hle : wt w + ∑ x ∈ A.filter (G.co · w), wt x ≤ n :=
      by rw [← Finset.sum_insert hwn]; exact le_trans (Finset.sum_le_sum_of_subset hsub) hsum
    -- the wait answers, so `w` completed the phase: its weight with those before it reach the count
    have hfull : n ≤ ∑ x ∈ A.filter (G.co · w), wt x + wt w := by
      by_contra hlt
      have hwv : G.wv w = .bar ⟨[], ∑ x ∈ A.filter (G.co · w), wt x + wt w, (q, none), 0⟩ := by
        rw [hev w hwA, hcw]
        rcases hc with rfl | hc0
        · simp [Upd.eval, BarState.arrive]; omega
        · rw [hc0] at hlt ⊢; simp [Upd.eval, BarState.arrive]; omega
      have hrv : G.rv b = G.wv w := h.rv_one hone hrf (by simp [hwv, Val.obj])
      rw [hrv0, hwv] at hrv
      rw [hrv] at hans
      simp [Cond.eval, BarState.phase] at hans
    -- so every arrival is `w` or coherence-before it: the rest would weigh more than none
    have hA : insert w (A.filter (G.co · w)) = A := by
      by_contra hne
      obtain ⟨x, hxA, hx⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
      have := Finset.sum_le_sum_of_subset (f := wt) (Finset.insert_subset hxA hsub)
      rw [Finset.sum_insert hx, Finset.sum_insert hwn] at this
      have := hpos x hxA
      omega
    have hhop : G.ReadsFrom w b ∧ G.AtomicWith w b := ⟨.of_lone hrf fun l' hl' => hone b l' hbl hl', by
      obtain ⟨t', r', k', s', u', he⟩ := harr w hwA
      exact AtomicWith.of_obj he hb (by simp [Op.obj, Upd.obj]) (by simp [Op.obj, Cond.obj])⟩
    rw [← hA] at ha
    rcases Finset.mem_insert.1 ha with rfl | haS
    · exact .single hhop
    · have hc := CountedFp.of_word h hw fun a ha => let ⟨t, r, k, s, u, he⟩ := harr a ha
        ⟨t, r, k, s, _, u, he, rfl, fun v => by cases v <;> simp [Upd.eval]⟩
      exact .tail (hc.chain h a (Finset.mem_filter.1 haS).1 w hwA (Finset.mem_filter.1 haS).2) hhop

end Phase

/-! ### A rendezvous word (a warp instance's, a cluster barrier round's) -/

section Round

variable {l : I.Loc} {A : Finset E}

open Classical in
/-- **A rendezvous word counts its arrivals.** On a one-location word whose initial value counts no arrival and whose
non-initial writes are the arrivals `A` (each a thread's read-modify-write adding one to the count it reads,
`Upd.rendezvousArrive`, of any strength: a warp instance's are weak), an arrival holds one more than the arrivals
coherence-before it (`CountedFp.count`). -/
theorem bar_count [hl : I.Lone l] (h : G.Admitted) (hone : ∀ e l', G.In e l → G.In e l' → l' = l)
    (hw : ∀ w, G.Writes w → G.In w l → G.IsInit w ∨ w ∈ A)
    (harr : ∀ a ∈ A, ∃ t r k s u, G.ev a = .own t r k (.acc ⟨[l], .rmw s .rendezvousArrive none u⟩))
    (hinit : ∀ w, G.IsInit w → G.In w l → G.wv w = .arrived 0) :
    ∀ a ∈ A, G.wv a = .arrived ((A.filter (G.co · a)).card + 1) := by
  classical
  have hc := CountedFp.of_word h hw fun a ha => let ⟨t, r, k, s, u, he⟩ := harr a ha
    ⟨t, r, k, s, _, u, he, rfl, fun v => by cases v <;> simp [Upd.eval]⟩
  have hev : ∀ a ∈ A, G.wv a = (Upd.rendezvousArrive.eval (G.rv a)).getD (G.rv a) := fun a ha => by
    obtain ⟨t, r, k, s, u, he⟩ := harr a ha
    simp [Exec.wv, Exec.rv, he, Op.rv?, Exec.acc?]
  have H := hc.count h (P := fun S v => v = .arrived S.card)
    (fun a ha hinit' => by
      obtain ⟨hrd, -, -, hai, -⟩ := hc.rmw a ha
      obtain ⟨w, hrf⟩ := h.wf.rf_total a l hrd ((hc.mem_fp ha).2 (List.mem_singleton_self l))
      have hwl : G.In w l := (h.wf.rf_wf w l a hrf).2.2.1
      have hwi := hinit' l w hrf
      rw [h.rv_one hone hrf (by simp [hinit w hwi hwl, Val.obj]), hinit w hwi hwl]
      simp)
    (fun a ha hP => by
      have hn : a ∉ A.filter (G.co · a) := fun hm => h.wf.co_irrefl a (Finset.mem_filter.1 hm).2
      simp only [hev a ha, hP, Finset.card_insert_of_notMem hn, Upd.eval, Option.getD_some])
  intro a ha
  rw [hev a ha, H a ha]
  simp [Upd.eval]

end Round

/-- **No fault, arm by arm** (`Faulty`): no race, no read of leftover contents, no update outside its phase window,
nothing outside its definition, no `try_cancel` after an observed failure in its CTA,
no access outside its CTA's lifetime, no Tensor Memory held, no line that failed. -/
theorem not_faulty (hr : ¬G.Race) (hl : ∀ i, ¬G.ReadsLeftover i) (hw : ¬G.UnwaitedPhase) (hv : ¬G.Invalid)
    (hc : ¬G.RetryCancel) (hlt : ¬G.OutsideLifetime) (hlk : ¬G.Leak) (hf : ¬G.Failed) : ¬G.Faulty := by
  rintro ((h | ⟨i, h⟩ | h | h | h | h) | h | h)
  exacts [hr h, hl i h, hw h, hv h, hc h, hf h, hlt h, hlk h]

/-- **At a hang, what precedes a done event of its thread is done**, where program order is transitive. -/
theorem HangAt.before {D : E → Prop} {R : I.Clu → Prop} (hh : G.HangAt D R) (tr : ∀ a b e, G.po a b → G.po b e → G.po a e) (a e : E)
    (hd : D e) (hp : G.po a e) : D a := by
  by_contra hn
  obtain ⟨t, r, r', k, k', x, y, ha, he, -⟩ := id hp
  have hte : G.IsThread e := ⟨t, r', k', y, he⟩
  have on {b} (h : b = a ∨ G.po b a) : b = e ∨ G.po b e := .inr (h.elim (· ▸ hp) (tr _ _ _ · hp))
  rcases hh.held_or a ⟨t, r, k, x, ha⟩ hn with ⟨b, hb, hba⟩ | ⟨u, hu, h⟩
  · exact (hh.2.1.2 e hte).2 (.inl ⟨hh.2.1.1.1 e hte hd, b, hb, on hba⟩) hd
  · obtain rfl : t = u := by simpa [Exec.thOf, ha] using hu
    exact (hh.2.1.2 e hte).2 (.inr ⟨t, by simp [Exec.thOf, he],
      h.imp_left fun ⟨hr, w, v, hw, hv, hwa⟩ => ⟨hr, w, v, hw, hv, on hwa⟩⟩) hd

/-- **At a hang, a thread none of whose events blocks has done them all, or another launch keeps it back** (`HangAt`):
an event not done lies at or after one its thread waits at, which blocks. -/
theorem HangAt.done_or {D : E → Prop} {R : I.Clu → Prop} (hh : G.HangAt D R) {e : E} (he : G.IsThread e)
    (hb : ∀ b, G.thOf b = G.thOf e → G.blocks b = false) : D e ∨ G.KeptBack D R e := by
  by_contra! hd
  obtain ⟨b, ⟨-, hbl, -⟩, hbe⟩ := (hh.held_or e he hd.1).resolve_right hd.2
  have hth : G.thOf b = G.thOf e := by
    rcases hbe with rfl | ⟨t, r, r', k, k', x, y, hb', he', -⟩
    · rfl
    · simp [Exec.thOf, hb', he']
  simp [hb b hth] at hbl

/-- **At a hang of one launch, a thread none of whose events blocks has done them all.** -/
theorem HangAt.done [I.One] {D : E → Prop} (hh : G.HangAt D) {e : E} (he : G.IsThread e)
    (hb : ∀ b, G.thOf b = G.thOf e → G.blocks b = false) : D e := (hh.done_or he hb).resolve_right (KeptBack.none e)

/-- **At a hang, a done unit's issue is done**: the execution of the events done names it. -/
theorem HangAt.issuer {D : E → Prop} {R : I.Clu → Prop} (hh : G.HangAt D R) {u i : E} (hu : G.issueOf u = some i) (hd : D u) : D i := by
  obtain ⟨-, -, -, -, H, hp, -⟩ := hh
  have h := hp.1 ⟨u, hd⟩
  cases hv : H.ev ⟨u, hd⟩ <;> simp [issueOf, ← h, hv, Event.mapE] at hu
  exact hu ▸ Subtype.property _

#print axioms ProxyPreserved.cross
#print axioms AtomicWith.of_obj
#print axioms CountedFp.src
#print axioms CountedFp.pred
#print axioms CountedFp.count
#print axioms CountedFp.chain
#print axioms bar_state
#print axioms bar_phase
#print axioms bar_obs
#print axioms not_faulty
#print axioms HangAt.before
#print axioms HangAt.done
#print axioms HangAt.issuer

end Exec

namespace Decided

variable {I : Ids} {E : Type} {G : Exec I E}

/-- In an execution without unit events, no event has an issuer. -/
theorem unitOf_none (hu : ∀ e i b, G.ev e ≠ .unit i b) (e : E) : G.issueOf e = none := by
  rcases he : G.ev e with ⟨l, v⟩ | ⟨t, r, k, x⟩ | ⟨i, b⟩
  · simp [Exec.issueOf, he]
  · simp [Exec.issueOf, he]
  · exact (hu e i b he).elim

theorem not_access (hu : ∀ e i b, G.ev e ≠ .unit i b) (e : E) : ¬∃ i, G.IssueEdge i e := by
  simp [Exec.IssueEdge, unitOf_none hu]

/-- Events with different labels are distinct. -/
theorem ne_of_ev {a b : E} {x y : Event I E} (ha : G.ev a = x) (hb : G.ev b = y) (h : x ≠ y) : a ≠ b := by
  rintro rfl; exact h (ha.symm.trans hb)

end Decided

namespace Racer

open Decided

variable {I : Ids} [I.One] {E : Type} {G : Exec I E}

/-- Without units and after-fences, a step of base causality is program order or synchronization. -/
theorem carries_cases (hu : ∀ e i b, G.ev e ≠ .unit i b) (ha : ∀ e, G.tcAfterFence e = false) {x u v : E} (h : G.Carries x u v) : G.po u v ∨ G.Sync u v := by
  rcases h with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨_, _, _, _, ⟨h, -⟩, -⟩ | ⟨h, -⟩ | h
  · exact .inl h.1
  · exact .inr h
  · exact absurd h.2.1 (by simp [ha])
  · simp [unitOf_none hu] at h
  · simp [unitOf_none hu] at h
  · exact (Exec.no_start _ _ h).elim

/-- Without units and grants (`Joins`), what an event alone precedes follows it in program order. -/
theorem aloneBefore_po (hu : ∀ e i b, G.ev e ≠ .unit i b) (hj : ∀ e s, ¬G.Joins e s) {x s : E} (h : G.AloneBefore x s) :
    G.po x s := by
  rcases h with h | h | ⟨-, h⟩ | h
  exacts [(not_access hu _ h.edge).elim, (hj _ _ h).elim, h, (Exec.no_grid _ _ h).elim]

/-- Suppose each synchronization and each program-order pair into a set starts in that set and the
execution has no unit events, barrier initializations, after-fences or grants (`Joins`). A causal
path into the set starts there or observes a write from outside. -/
theorem cause_into (T : E → Prop) (hback : ∀ u v, G.Sync u v → T v → T u) (hpo : ∀ u v, G.po u v → T v → T u)
    (hu : ∀ e i b, G.ev e ≠ .unit i b)
    (hf : ∀ e, ¬G.IsMbarInit e) (ha : ∀ e, G.tcAfterFence e = false) (hj : ∀ e s, ¬G.Joins e s) {x y : E} (hy : T y)
    (h : G.Cause x y) :
    T x ∨ ∃ z, G.Obs x z ∧ T z := by
  have reach : ∀ {x y}, G.BaseCause x y → T y → T x := fun {x y} h hy => by
    obtain ⟨s, hs, h⟩ := h
    have : T s := by
      induction h with
      | refl => exact hy
      | tail _ e ih => exact ih ((carries_cases hu ha e).elim (hpo _ _ · hy) (hback _ _ · hy))
    rcases hs with _ | hs
    exacts [this, hpo _ _ (aloneBefore_po hu hj hs) this]
  simp only [Exec.Cause, Exec.not_visible, false_or] at h
  rcases h with h | ⟨z, ho, h⟩ | ⟨hfr, -⟩
  · exact .inl (reach h.reach hy)
  · exact .inr ⟨z, ho, reach h.reach hy⟩
  · exact (hf _ hfr).elim

/-- An acquiring access is strong. -/
theorem acq_scope {a : Op Empty .thread} (h : a.acq = true) : a.scope?.isSome = true := by
  unfold Op.acq at h; split at h <;> simp_all [Op.scope?]

end Racer

/-! ## Reading a run, one instruction at a time (over `Step.lean`'s `Valid`) -/

section Steps


variable {R L : Type} [DecidableEq R] {env : Env R L} {s s' s'' : TState R} {r : StepOut L} {rs : List (StepOut L)}

/-- A run that ends exited, from a state with an instruction, begins with a step. -/
theorem run_cons {i : Guard R × Instr R} (h : Run env s rs s'') (hx : Exited env s'')
    (hc : env.code[s.pc]? = some i) : ∃ r rs', rs = r :: rs' ∧ ∃ s', Valid env s r s' ∧ Run env s' rs' s'' := by
  cases rs with
  | nil => simp only [Run] at h; subst h; rw [hx] at hc; cases hc
  | cons r rs' => exact ⟨r, rs', rfl, h⟩

/-- A run from an exited state is empty. -/
theorem run_exited (h : Run env s rs s'') (hx : Exited env s) : rs = [] ∧ s'' = s := by
  cases rs with
  | nil => exact ⟨rfl, h⟩
  | cons r rs' =>
    obtain ⟨s', hv, -⟩ := h
    unfold Valid at hv; rw [hx] at hv; exact hv.elim

/-- A thread that has exited has no step. -/
theorem Exited.no_valid (h : Exited env s) (r : StepOut L) (s' : TState R) : ¬Valid env s r s' := by
  simp only [Valid, show env.code[s.pc]? = none from h, not_false_eq_true]

/-- An unguarded line's step is its instruction's. -/
theorem valid_line {i : Instr R} (hc : env.code[s.pc]? = some (none, i)) (h : Valid env s r s') :
    ∃ told pick, Instr.step env s told pick i = some (r, s') := by
  unfold Valid at h; rw [hc] at h
  simpa only [step_unguarded] using h

theorem valid_ld {sem : Strength Rd} {sp : Win} {k : Nat} {d : R} {a : Src R}
    (hc : env.code[s.pc]? = some (none, .ld sem sp k [d] a)) (h : Valid env s r s') :
    ∃ l v n, r = ⟨[[.acc ⟨l, .read sem .ret v⟩]], []⟩ ∧ env.bytes sp k k (s.num env a) = some l ∧
      Loaded k v n ∧ s' = (s.set d n).adv := by
  obtain ⟨told, pick, h⟩ := valid_line hc h
  simp only [Instr.step, loadStep, List.length_singleton, Env.elems_one, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, _, ⟨l, hl, rfl⟩, h⟩ := h
  rw [TState.num_of_val hx]
  cases h
  exact ⟨l, _, _, rfl, hl, Val.loads .., rfl⟩

theorem valid_st {sem : Strength Wr} {sp : Win} {k : Nat} {a x : Src R}
    (hc : env.code[s.pc]? = some (none, .st sem sp k a [x])) (h : Valid env s r s') :
    ∃ l, r = ⟨[[.acc ⟨l, .write sem (s.num env x % 2 ^ (8 * k))⟩]], []⟩ ∧
      env.bytes sp k k (s.num env a) = some l ∧ s' = s.adv := by
  obtain ⟨told, pick, h⟩ := valid_line hc h
  simp only [Instr.step, List.length_singleton, Env.elems_one, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨y, hy, _, ⟨l, hl, rfl⟩, w, hw, h⟩ := h
  rw [TState.num_of_val hy]
  have hw := TState.map_num_of_mapM hw
  simp only [List.map_cons, List.map_nil] at hw
  subst hw
  simp at h
  exact ⟨l, h.1.symm, hl, h.2.symm⟩

theorem valid_alu {o : AluOp} {d : R} {srcs : List (Src R)}
    (hc : env.code[s.pc]? = some (none, .alu o d srcs)) (h : Valid env s r s')
    (hd : o.unspec (srcs.map (s.num env)) = none := by rfl) :
    r = ⟨[], []⟩ ∧ srcs.length = o.arity ∧ s' = (s.set d (o.apply (srcs.map (s.num env)))).adv := by
  obtain ⟨told, pick, h⟩ := valid_line hc h
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨w, hw, h⟩ := h
  rw [← TState.map_num_of_mapM hw] at h
  simp [Option.bind_eq_some_iff, AluOp.gives, hd] at h; aesop

theorem valid_mbInit {a n : Src R} (hc : env.code[s.pc]? = some (none, .mbInit a n))
    (h : Valid env s r s') : ∃ l c, r = ⟨[[.acc ⟨l, .fresh c⟩]], []⟩ ∧
      env.bytes (.sp .shared) 8 8 (s.num env a) = some l ∧ mbCount (s.num env n % 2 ^ 32) = some c ∧ s' = s.adv := by
  obtain ⟨told, pick, h⟩ := valid_line hc h
  simp [Instr.step, Option.bind_eq_some_iff] at h; simp only [TState.num]; aesop

theorem valid_arrive {sem : Strength (Rd × Wr)} {sp : Win} {d : R} {a k tx : Src R}
    (hc : env.code[s.pc]? = some (none, .arrive sem sp d a k tx)) (h : Valid env s r s') :
    ∃ l c v n, r = ⟨[[.acc ⟨l, .rmw sem (.mb c.1 ((s.num env tx % 2 ^ 32 : Nat) : Int)) (some .ret) v⟩]], []⟩ ∧
      env.bytes sp 8 8 (s.num env a) = some l ∧ mbCount (s.num env k % 2 ^ 32) = some c ∧
      s' = (s.set d (Phase.state v n)).adv := by
  obtain ⟨told, pick, h⟩ := valid_line hc h
  simp [Instr.step, Option.bind_eq_some_iff, Option.unattach_eq_some_iff] at h; simp only [TState.num]; aesop

/-- A recognized retry loop with no body, `@!d bra` back: its first attempt, a relaxed test, then its wait. -/
theorem valid_waitLoop {o : Rd} {sc : Scope} {d : R} {a q : Src R}
    (hc : env.code[s.pc]? = some (none, .waitLoop o sc d a .parity q [] d false)) (h : Valid env s r s') : ∃ l v w,
      r = ⟨[[.acc ⟨l, .read (.strong .relaxed sc) (.test (.parity (s.num env q % 2 == 1))) v⟩],
            [.acc ⟨l, .read (.strong o sc) (.wait (.parity (s.num env q % 2 == 1))) w⟩]], []⟩ ∧
      env.bytes (.sp .shared) 8 8 (s.num env a) = some l ∧ s' = (s.set d 1).adv := by
  obtain ⟨told, pick, h⟩ := valid_line hc h
  simp [Instr.step, Option.bind_eq_some_iff, iter, runBody, Phase.odd] at h; simp only [TState.num]; aesop

/-- A rendezvous that does not fail: its checks hold, and its record is the rendezvous at its warp's next instance
(`Env.meet`) under its membermask (`Instr.maskAt`), then the instruction's stages. -/
theorem meetStep_ok {i : Instr R} {x : Nat} {ord ok : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev L))} {t : Option (TState R)}
    (h : meetStep env s i x ord told pick rest t ok = some (r, s')) (pass : r.fails = false) :
    (MeetOk s told.ins && ok) = true ∧ r = ⟨syncEvs env s (i.maskAt env s) x ord told ++ rest, []⟩ ∧
      ∃ u, t = some u ∧ s' = { u with meets := s.meets + 1 }.adv := by
  obtain ⟨-, rfl, rfl⟩ := meetStep_read h
  cases hk : MeetOk s told.ins && ok <;> cases t <;> simp [hk, TState.adv] at pass ⊢

/-- A `bar.sync b` with the count omitted in a run that ends exited: its warp's rendezvous, then its arrival at the
barrier's word counting the CTA's threads (`Env.barCount`), and its wait for the phase it joined. -/
theorem valid_barSync {n : Nat}
    (hc : env.code[s.pc]? = some (none, .bar (.imm n) (.imm 0) .sync)) (h : Valid env s r s')
    (pass : r.fails = false) (hn : n < 16 := by decide) :
    ∃ told u w, r = ⟨syncEvs env s full n false told ++
        barEvs (env.bar ⟨n, hn⟩) (0, none) 0 env.ctaSize (weight env) true u w, []⟩ ∧
      s' = { s with meets := s.meets + 1 }.adv := by
  obtain ⟨told, pick, h⟩ := valid_line hc h
  have hb : s.barId env (.imm n) = some ⟨n, hn⟩ := by
    have hm : n % 4294967296 = n := Nat.mod_eq_of_lt (by omega)
    simp [TState.barId, TState.val, hm, hn]
  have hc0 : env.barCount 0 true = some env.ctaSize := by
    simp [Env.barCount]
  simp only [Instr.step, hb, TState.val, Nat.zero_mod, show ((BarForm.sync : BarForm R) != .arrive) = true from rfl, hc0,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
  obtain ⟨-, rfl, _, hu, rfl⟩ := meetStep_ok h pass
  cases hu
  exact ⟨told, _, _, rfl, rfl⟩

/-- An exit's record is its exit alone, at stage 0 (it performs no access, S:26586–26588). -/
theorem valid_exit (hc : env.code[s.pc]? = some (none, .exit)) (h : Valid env s r s') :
    r = ⟨[[.exit]], []⟩ ∧ s' = { s with pc := env.code.length } := by
  obtain ⟨told, pick, h⟩ := valid_line hc h
  simp [Instr.step] at h; aesop

end Steps

/-! ## An execution of runs, read off its names -/

namespace Prog


variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L] [Inhabited Cta]
  [Inhabited Clu] [Inhabited L] {host : HostProgram Clu L} {P : Prog Th Cta Clu L R host} {runs : Th → List (StepOut L)} {E : Type}
  {G : Exec (ids Th Cta Clu L host) E} {name : E → Name Th L}

/-- **What an event is, by its name.** In an execution of runs whose records start no unit, an event named by a
location is its initial value, and an event named by a position of the runs is the event the runs have there. -/
theorem name_cases (hn : ∀ e, P.evAt runs (name e) = some ((G.ev e).mapE name))
    (hu : ∀ (t : Th) (i : Nat) (r : StepOut L), (runs t)[i]? = some r → r.unit = []) (e : E) :
    (∃ l, name e = .init l ∧ G.ev e = .init l (P.init l)) ∨
      ∃ t i k j x, name e = .own t i k j ∧ ownAt runs t i k j = some x ∧ G.ev e = .own t (t, i) k x := by
  have he := hn e
  cases hne : name e with
  | init l =>
    rw [hne] at he
    refine .inl ⟨l, rfl, ?_⟩
    simp only [evAt, Option.some.injEq] at he
    cases hg : G.ev e <;> rw [hg] at he <;> simp [Event.mapE] at he
    obtain ⟨rfl, rfl⟩ := he; rfl
  | own t i k j =>
    rw [hne] at he
    simp only [evAt] at he
    cases hx : ownAt runs t i k j with
    | none => rw [hx] at he; cases he
    | some x =>
      refine .inr ⟨t, i, k, j, x, rfl, hx, ?_⟩
      rw [hx] at he
      simp only [Option.map_some, Option.some.injEq] at he
      cases hg : G.ev e <;> rw [hg] at he <;> simp [Event.mapE] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he; rfl
  | unit t i j =>
    rw [hne] at he
    simp only [evAt] at he
    cases hr : (runs t)[i]? with
    | none => rw [hr] at he; cases he
    | some r => rw [hr] at he; simp [hu t i r hr] at he

/-- The event at a position of the runs. -/
theorem ev_own (hn : ∀ e, P.evAt runs (name e) = some ((G.ev e).mapE name)) {e : E} {t : Th} {i k j : Nat} {x : Ev L}
    (he : name e = .own t i k j) (hx : ownAt runs t i k j = some x) : G.ev e = .own t (t, i) k x := by
  have h := hn e
  rw [he] at h
  simp only [evAt, hx, Option.map_some, Option.some.injEq] at h
  cases hg : G.ev e <;> rw [hg] at h <;> simp [Event.mapE] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl

/-- Two of a thread's events are in program order by their records, and within one record by their stages. -/
theorem po_own (hro : G.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2) {a b : E} {t : Th} {i i' k k' : Nat} {x y : Ev L}
    (ha : G.ev a = .own t (t, i) k x) (hb : G.ev b = .own t (t, i') k' y) (h : i < i' ∨ (i = i' ∧ k < k')) :
    G.po a b := by
  refine ⟨t, (t, i), (t, i'), k, k', x, y, ha, hb, ?_⟩
  rcases h with h | ⟨rfl, h⟩
  · exact .inl (by rw [hro]; exact ⟨rfl, h⟩)
  · exact .inr ⟨rfl, h⟩

/-- Forget the condition on the final states of the threads. -/
theorem Runs.of_post [DecidableEq R] {Q : Th → TState R → Prop} (h : P.Met runs ∧ P.Scheduled runs)
    (hr : ∀ t, ∃ s, Run (P.env t) (P.env t).start (runs t) s ∧ Q t s) : P.Runs runs :=
  ⟨fun t => let ⟨s, hs, _⟩ := hr t; ⟨s, hs⟩, h⟩

/-- **A stall of complete scheduled runs cancelling nothing is the program's hang** (`Prog.Hangs`): each thread of
such a run has exited. -/
theorem Complete.hangs [DecidableEq R] (hc : P.Complete runs) (hm : P.Met runs) (hs : P.Scheduled runs)
    (hn : ∀ t i c, ¬P.Cancels runs t i c) (hx : P.Executes runs G) {D : E → Prop} {R' : Clu → Prop} (hh : G.HangAt D R')
    (ok : ∀ e t r k, D e → G.ev e ≠ .own t r k .fail) : P.Hangs :=
  ⟨runs, ⟨hm, hs⟩, E, G, D, _, hx, hh, ok, fun t => (hc.run hn t).imp fun _ h => ⟨h.1, fun _ => .inl h.2.no_valid⟩⟩

/-- **Each cluster is cancelled at most once** (S:30342–30344, `Scheduled`): records cancelling a cluster, of any
threads, are no more than the clusters a response can name (`S`; a launch's, its CTAs, `Front.clcAnswer`). So in
scheduled runs a thread that requests until a request fails makes at most `S.card + 1` requests, whatever the order in
which successes take the clusters not started. -/
theorem Scheduled.cancels_card (hs : P.Scheduled runs) {S : Finset Clu}
    (hS : ∀ r c, P.answer r = some (some c) → c ∈ S) {I : Finset (Th × Nat)}
    (hI : ∀ p ∈ I, ∃ c, P.Cancels runs p.1 p.2 c) : I.card ≤ S.card := by
  classical
  let f : Th × Nat → Clu := fun p => if h : ∃ c, P.Cancels runs p.1 p.2 c then h.choose else default
  have hf : ∀ p ∈ I, P.Cancels runs p.1 p.2 (f p) := fun p hp => by
    simp only [f, dif_pos (hI p hp)]; exact (hI p hp).choose_spec
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro p hp
    obtain ⟨r, j, -, ha⟩ := hf p hp
    exact hS r _ ha
  · intro p hp q hq hpq
    have hq' : P.Cancels runs q.1 q.2 (f p) := by rw [hpq]; exact hf q hq
    obtain ⟨h1, h2⟩ := (hs.2.2 p.1 p.2 (f p) (hf p hp)).1 q.1 q.2 hq'
    exact Prod.ext h1.symm h2.symm

end Prog

end Lachesis
