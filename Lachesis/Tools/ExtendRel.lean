import Tools.Search

/-!
# Extending an execution to every location: events and relations

`Prog.Executes` asks for an event holding each location's initial value (`Prog.evAt`). A kernel launch has unboundedly
many locations (`Front.Loc`), so its executions have unboundedly many events, while the audit decides executions over
finite types only. This module bridges the two. Take an execution `G` over some locations, with its locations sent
one-to-one into a larger type (`f`) and its events into a larger type (`g`). Adding the initial value of every location
it lacks gives an execution `G'` (`Ext`): each added event is written once, read by nobody, ordered with nothing and
overlaps nothing. Each fact of one event and each relation of the model on `G'` is then `G`'s, carried by `g` and `f`:
the lemmas `*_g`, and `*_iff` where the relation holds only between `G`'s events. `Tools/Extend.lean` carries the
judgments.
-/

namespace Lachesis

set_option linter.unusedSectionVars false

variable {Th Cta Clu A B : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq A]
  [DecidableEq B] [Inhabited Cta] [Inhabited Clu] [Inhabited A] [Inhabited B] {hA : HostProgram Clu A} {hB : HostProgram Clu B}

/-- An event over locations `A` as one over `B`: its references to events sent by `g`, its locations by `f`. -/
def Event.mapL {E E' : Type} (g : E → E') (f : A → B) : Event (ids Th Cta Clu A hA) E → Event (ids Th Cta Clu B hB) E'
  | .init l v => .init (f l) v
  | .own t r k x => .own t r k (x.mapL f)
  | .unit i a => .unit (g i) ⟨a.fp.map f, a.op.mapR g⟩

theorem Op.mapR_mapR {R R' R'' : Type} {p : Perf} (a : Op R p) (f : R → R') (f' : R' → R'') :
    (a.mapR f).mapR f' = a.mapR (f' ∘ f) := by
  cases a <;> rfl

theorem Event.mapE_mapL {E E' E'' : Type} (g : E → E') (f : A → B) (g' : E' → E'')
    (x : Event (ids Th Cta Clu A hA) E) : (x.mapL (hB := hB) g f).mapE g' = x.mapL (g' ∘ g) f := by
  cases x <;> simp [Event.mapL, Event.mapE, Op.mapR_mapR]

theorem Event.mapL_mapE {E E' E'' : Type} (g : E → E') (f : A → B) (g' : E' → E'')
    (x : Event (ids Th Cta Clu A hA) E) : (x.mapE g).mapL (hB := hB) g' f = x.mapL (g' ∘ g) f := by
  cases x <;> simp [Event.mapL, Event.mapE, Op.mapR_mapR]

/-! ### An access's facts do not read the event a copy reads (`Op.mapR`, how `Exec.acc?` reads a thread's access) -/

namespace Op

variable {R R' : Type} {p : Perf} (a : Op R p) (f : R → R')

@[simp] theorem read_mapR {s : Strength Rd} {u : Use p} {v : Val} : (read s u v : Op R p).mapR f = .read s u v := rfl
@[simp] theorem nc_mapR {v : Val} : (nc v : Op R .thread).mapR f = .nc v := rfl
@[simp] theorem write_mapR {s : Strength Wr} {n : Nat} : (write s n : Op R p).mapR f = .write s n := rfl
@[simp] theorem fresh_mapR {c : MbCount} : (fresh c : Op R .thread).mapR f = .fresh c := rfl
@[simp] theorem copy_mapR {x : R} : (copy x : Op R .unit).mapR f = .copy (f x) := rfl
@[simp] theorem rmw_mapR {s : Strength (Rd × Wr)} {u : Upd} {b : Option (Use p)} {v : Val} :
    (rmw s u b v : Op R p).mapR f = .rmw s u b v := rfl
@[simp] theorem reads_mapR : (a.mapR f).reads = a.reads := by
  cases a <;> simp only [mapR] <;> (try cases_type* Strength Prod Rd Wr Use Cond Option Perf) <;> rfl
@[simp] theorem writes_mapR : (a.mapR f).writes = a.writes := by
  cases a <;> simp only [mapR] <;> (try cases_type* Strength Prod Rd Wr Use Cond Option Perf) <;> rfl
@[simp] theorem rv?_mapR : (a.mapR f).rv? = a.rv? := by
  cases a <;> simp only [mapR] <;> (try cases_type* Strength Prod Rd Wr Use Cond Option Perf) <;> rfl
@[simp] theorem scope?_mapR : (a.mapR f).scope? = a.scope? := by
  cases a <;> simp only [mapR] <;> (try cases_type* Strength Prod Rd Wr Use Cond Option Perf) <;> rfl
@[simp] theorem acq_mapR : (a.mapR f).acq = a.acq := by
  cases a <;> simp only [mapR] <;> (try cases_type* Strength Prod Rd Wr Use Cond Option Perf) <;> rfl
@[simp] theorem rel_mapR : (a.mapR f).rel = a.rel := by
  cases a <;> simp only [mapR] <;> (try cases_type* Strength Prod Rd Wr Use Cond Option Perf) <;> rfl
@[simp] theorem obj_mapR : (a.mapR f).obj = a.obj := by
  cases a <;> simp only [mapR] <;> (try cases_type* Strength Prod Rd Wr Use Cond Option Perf) <;> rfl
@[simp] theorem blocks_mapR : (a.mapR f).blocks = a.blocks := by
  cases a <;> simp only [mapR] <;> (try cases_type* Strength Prod Rd Wr Use Cond Option Perf) <;> rfl
@[simp] theorem query_mapR : (a.mapR f).query = a.query := by
  cases a <;> simp only [mapR] <;> (try cases_type* Strength Prod Rd Wr Use Cond Option Perf) <;> rfl
@[simp] theorem readOp_mapR : (a.mapR f).readOp = a.readOp := by
  cases a <;> simp only [mapR] <;> (try cases_type* Strength Prod Rd Wr Use Cond Option Perf) <;> rfl
@[simp] theorem answers_mapR : (a.mapR f).answers = a.answers := by
  cases a <;> simp only [mapR] <;> (try cases_type* Strength Prod Rd Wr Use Cond Option Perf) <;> rfl
@[simp] theorem defined_mapR : (a.mapR f).defined = a.defined := by
  cases a <;> simp only [mapR] <;> (try cases_type* Strength Prod Rd Wr Use Cond Option Perf AsyncOperand) <;> rfl
@[simp] theorem operand?_mapR : (a.mapR f).operand? = a.operand? := by
  cases a <;> simp only [mapR] <;> (try cases_type* Strength Prod Rd Wr Use Cond Option Perf) <;> rfl
@[simp] theorem withVal_mapR (v : Val) : (a.mapR f).withVal v = (a.withVal v).mapR f := by
  cases a <;> simp only [mapR] <;> (try cases_type* Strength Prod Rd Wr Use Cond Option Perf) <;> rfl

/-- A unit's access never blocks: it has no condition (`Use`). -/
@[simp] theorem blocks_unit (o : Op R .unit) : o.blocks = false := by
  cases o with
  | read s u v => cases u; rfl
  | rmw s u b v => rcases b with _ | b; · rfl
                   cases b; rfl
  | _ => rfl

end Op

namespace Exec

theorem WaitsAt.thread {I : Ids} {E : Type} {G : Exec I E} {D : E → Prop} {b : E}
    (h : G.WaitsAt D b) : G.IsThread b := by
  have hb := h.2.1
  cases he : G.ev b with
  | own => exact ⟨_, _, _, _, he⟩
  | _ => simp [blocks, acc?, he] at hb

/-- `hB` fixes of the locations `f` sends `hA`'s to what `hA` fixes of them, and the same launches. -/
structure _root_.Lachesis.HostProgram.Ext (hA : HostProgram Clu A) (hB : HostProgram Clu B) (f : A → B) : Prop where
  launch : hB.launch = hA.launch
  device : hB.device = hA.device
  prereqs : hB.prereqs = hA.prereqs
  inFlight : hB.inFlight = hA.inFlight
  mapped : Option.Rel (fun u v => ∀ l, v (f l) = (f (u l).1, (u l).2)) hA.mapped hB.mapped

/-- A footprint's address goes over with the locations. -/
theorem _root_.Lachesis.HostProgram.Ext.address {hA : HostProgram Clu A} {hB : HostProgram Clu B} {f : A → B}
    (h : HostProgram.Ext hA hB f) (fp : List A) : hB.address (fp.map f) = hA.address fp := by
  have h := h.mapped
  unfold HostProgram.address
  revert h
  cases hA.mapped <;> cases hB.mapped <;> rintro ⟨⟩
  · rfl
  · rename_i r; cases fp <;> simp [r]

/-! ### The steps that carry every operation (`BaseAcyclic`) -/

section Every
variable {I : Ids} {E : Type} {G : Exec I E}

/-- A restricted fence is no operation of its own class: it accesses nothing and is no `mbarrier.init`. -/
private theorem restricts_self {f : E} (h : G.Restricts f f) :
    ¬∃ t r k c, G.ev f = .own t r k (.fence (.restricted c)) := by
  rintro ⟨t, r, k, c, he⟩
  cases c <;> simp [Restricts, IsMbarInit, IsMemOp, Reads, Writes, acc?, he] at h

private theorem restricts_all {f : E} (h : ¬∃ t r k c, G.ev f = .own t r k (.fence (.restricted c))) (x : E) :
    G.Restricts f x := by
  unfold Restricts
  split
  iterate 3 (rename_i he; exact absurd ⟨_, _, _, _, he⟩ h)
  trivial

/-- A step that carries its own two ends is of a kind that asks nothing of the operation. -/
private theorem every_ends {u v : E} (h : ∀ z, z = u ∨ z = v → G.Carries z u v) :
    G.CausalPo u v ∨ G.Sync u v ∧ (¬∃ t r k c, G.ev u = .own t r k (.fence (.restricted c))) ∧
      (¬∃ t r k c, G.ev v = .own t r k (.fence (.restricted c))) ∨ G.Pipe u v ∨ G.issueOf v = some u ∧ G.obj v = false ∨
        G.Starts u v := by
  rcases h v (.inr rfl) with hp | ⟨hs, -, hv⟩ | ⟨⟨-, hv, -⟩, l, hl, -⟩ | hp | hi | hg
  · exact .inl hp
  · rcases h u (.inl rfl) with hp | ⟨-, hu, -⟩ | ⟨⟨hu, -⟩, -⟩ | hp | hi | hg
    · exact .inl hp
    · exact .inr (.inl ⟨hs, restricts_self hu, restricts_self hv⟩)
    · exact .inr (.inl ⟨hs, fun ⟨_, _, _, _, he⟩ => by simp [tcBeforeFence, issueOf, he] at hu, restricts_self hv⟩)
    · exact .inr (.inr (.inl hp))
    · exact .inr (.inr (.inr (.inl hi)))
    · exact .inr (.inr (.inr (.inr hg)))
  · unfold tcAfterFence at hv
    split at hv
    · rename_i he; simp only [In, fp, he, Ev.fp] at hl
      split at hl <;> simp at hl
    · cases hv
  · exact .inr (.inr (.inl hp))
  · exact .inr (.inr (.inr (.inl hi)))
  · exact .inr (.inr (.inr (.inr hg)))

/-- **The steps that carry every operation** (`BaseAcyclic`'s): program order, a synchronization between no restricted
fences, a pipelined pair, an issue before its unit's access, a launch before a wait for its end. -/
theorem every_iff {u v : E} : (∀ z, G.Carries z u v) ↔
    G.CausalPo u v ∨ G.Sync u v ∧ (¬∃ t r k c, G.ev u = .own t r k (.fence (.restricted c))) ∧
      (¬∃ t r k c, G.ev v = .own t r k (.fence (.restricted c))) ∨ G.Pipe u v ∨ G.issueOf v = some u ∧ G.obj v = false ∨
        G.Starts u v := by
  refine ⟨fun h => every_ends fun z _ => h z, ?_⟩
  rintro (h | ⟨h, hu, hv⟩ | h | h | h) z
  exacts [.inl h, .inr (.inl ⟨h, restricts_all hu z, restricts_all hv z⟩), .inr (.inr (.inr (.inl h))),
    .inr (.inr (.inr (.inr (.inl h)))), .inr (.inr (.inr (.inr (.inr h))))]

/-- A step that carries its own two ends carries every operation. -/
theorem every_of_ends {u v : E} (h : ∀ z, z = u ∨ z = v → G.Carries z u v) : ∀ z, G.Carries z u v :=
  every_iff.2 (every_ends h)

end Every

/-- **`G'` extends `G`**: `g` sends `G`'s events one-to-one into `G'`'s, and `f` its locations into `G'`'s. Every other
event of `G'` is the initial value of a location outside `f`'s image, which no other event touches. Reads-from,
coherence and the Fence-SC order are `G`'s, carried by `g` and `f`; so are the runs, the layout and the `try_cancel`
responses. -/
structure Ext {E E' : Type} (G : Exec (ids Th Cta Clu A hA) E) (G' : Exec (ids Th Cta Clu B hB) E') (g : E → E')
    (f : A → B) : Prop where
  g_inj : Function.Injective g
  f_inj : Function.Injective f
  ev : ∀ e, G'.ev (g e) = (G.ev e).mapL g f
  other : ∀ x, (∀ e, g e ≠ x) → ∃ l v, G'.ev x = .init l v ∧ (∀ a, f a ≠ l) ∧ ∀ y, G'.In y l → y = x
  rf : ∀ w' l' r', G'.rf w' l' r' ↔ ∃ w l r, w' = g w ∧ l' = f l ∧ r' = g r ∧ G.rf w l r
  co : ∀ a' b', G'.co a' b' ↔ ∃ a b, a' = g a ∧ b' = g b ∧ G.co a b
  sc : ∀ a' b', G'.sc a' b' ↔ ∃ a b, a' = g a ∧ b' = g b ∧ G.sc a b
  ro : G'.ro = G.ro
  cta : G'.cta = G.cta
  clu : G'.clu = G.clu
  space : ∀ a, G'.space (f a) = G.space a
  home : ∀ a, G'.home (f a) = G.home a
  answer : G'.answer = G.answer
  host : HostProgram.Ext hA hB f

variable {E E' : Type} {G : Exec (ids Th Cta Clu A hA) E} {G' : Exec (ids Th Cta Clu B hB) E'} {g : E → E'} {f : A → B}

/-- A relation on `G'`'s events that holds only between `G`'s, as `R` there. -/
def Img (g : E → E') (R : E → E → Prop) (x y : E') : Prop := ∃ a b, x = g a ∧ y = g b ∧ R a b

theorem transGen_img (hg : Function.Injective g) {R : E → E → Prop} (x y : E') :
    Relation.TransGen (Img g R) x y ↔ Img g (Relation.TransGen R) x y := by
  constructor
  · intro hr
    induction hr with
    | single hr => obtain ⟨a, b, rfl, rfl, hr⟩ := hr; exact ⟨a, b, rfl, rfl, .single hr⟩
    | tail _ hbc ih =>
      obtain ⟨a, b, rfl, rfl, hab⟩ := ih
      obtain ⟨b', c, hb, rfl, hbc⟩ := hbc
      cases hg hb
      exact ⟨a, c, rfl, rfl, hab.tail hbc⟩
  · rintro ⟨a, b, rfl, rfl, hr⟩
    induction hr with
    | single hr => exact .single ⟨_, _, rfl, rfl, hr⟩
    | tail _ hbc ih => exact ih.tail ⟨_, _, rfl, rfl, hbc⟩

theorem reflTransGen_img (hg : Function.Injective g) {R : E → E → Prop} (x y : E') :
    Relation.ReflTransGen (Img g R) x y ↔ x = y ∨ Img g (Relation.ReflTransGen R) x y := by
  rw [Relation.reflTransGen_iff_eq_or_transGen, transGen_img hg]
  constructor
  · rintro (rfl | ⟨a, b, rfl, rfl, hr⟩)
    exacts [.inl rfl, .inr ⟨a, b, rfl, rfl, hr.to_reflTransGen⟩]
  · rintro (rfl | ⟨a, b, rfl, rfl, hr⟩)
    · exact .inl rfl
    · rcases Relation.reflTransGen_iff_eq_or_transGen.1 hr with rfl | hr
      exacts [.inl rfl, .inr ⟨a, b, rfl, rfl, hr⟩]

namespace Ext

variable (h : Ext G G' g f)
include h

/-- Every event of `G'` is `G`'s or an added initial value. -/
theorem cases (x : E') :
    (∃ e, x = g e) ∨ ∃ l v, G'.ev x = .init l v ∧ (∀ a, f a ≠ l) ∧ ∀ y, G'.In y l → y = x := by
  by_cases hx : ∃ e, x = g e
  · exact .inl hx
  · exact .inr (h.other x fun e he => hx ⟨e, he.symm⟩)

/-! ## Facts of one of `G`'s events -/

/-- Close a comparison of a fact of `g e` with `e`'s once `e`'s event is a constructor. -/
local macro "ev_close" : tactic => `(tactic| first | rfl | (simp [Event.mapL, Ev.mapL, Ev.fp]; done))

/-- Compare a fact of `g e`, unfolded, with `e`'s, case by case on `e`'s event (`t`), its thread event and its
access. -/
local macro "ev_cases " t:term : tactic => `(tactic|
  (cases $t:term with
    | init l v => ev_close
    | own t r k x =>
      cases x with
      | acc a => cases a with | mk fp op => first | ev_close | (cases op <;> ev_close)
      | fence fn => first | ev_close | (cases fn <;> (try cases ‹FOrd›) <;> ev_close)
      | asyncWait d => first | ev_close | (cases d <;> ev_close)
      | _ => ev_close
    | unit i a => cases a with | mk fp op => first | ev_close | (cases op <;> ev_close)))

theorem acc_g (e : E) : G'.acc? (g e) = (G.acc? e).map fun a => ⟨a.1, a.2.mapR g⟩ := by
  simp only [Exec.acc?, h.ev]
  cases G.ev e with
  | init => rfl
  | own t r k x =>
    cases x with
    | acc a =>
      simp only [Event.mapL, Ev.mapL, Option.map_some, Op.mapR_mapR]
      congr; funext x; exact x.elim
    | _ => rfl
  | unit => rfl
theorem fp_g (e : E) : G'.fp (g e) = (G.fp e).map f := by
  have hm := h.host.mapped
  have hx (x : Ev A) : (x.mapL f).fp = x.fp.map f := by cases x <;> rfl
  simp only [Exec.fp, h.ev]
  revert hm
  cases hA.mapped <;> cases hB.mapped <;> rintro ⟨⟩ <;> cases G.ev e <;> simp [Event.mapL, *]
theorem address_g (e : E) : G'.address (g e) = G.address e := by
  simp only [Exec.address, h.ev]
  cases G.ev e with
  | init => rfl
  | own t r k x => cases x <;> first | exact h.host.address _ | exact h.host.address [] | exact h.host.address [_]
  | unit => exact h.host.address _
theorem in_g (e : E) (l : A) : G'.In (g e) (f l) ↔ G.In e l := by
  simp [Exec.In, fp_g h, h.f_inj.eq_iff]
theorem in_g_iff (e : E) (l' : B) : G'.In (g e) l' ↔ ∃ l, l' = f l ∧ G.In e l := by
  simp only [Exec.In, fp_g h, List.mem_map]
  exact ⟨fun ⟨l, hl, he⟩ => ⟨l, he.symm, hl⟩, fun ⟨l, he, hl⟩ => ⟨l, hl, he.symm⟩⟩
theorem overlap_g (a b : E) : G'.Overlap (g a) (g b) ↔ G.Overlap a b := by
  constructor
  · rintro ⟨l', ha, hb⟩
    obtain ⟨l, rfl, ha'⟩ := (h.in_g_iff a l').1 ha
    exact ⟨l, ha', (h.in_g b l).1 hb⟩
  · rintro ⟨l, ha, hb⟩
    exact ⟨f l, (h.in_g a l).2 ha, (h.in_g b l).2 hb⟩
theorem sameFp_g (a b : E) : G'.SameFp (g a) (g b) ↔ G.SameFp a b := by
  constructor
  · intro H l; rw [← h.in_g a l, ← h.in_g b l]; exact H _
  · intro H l'; simp only [Exec.SameFp] at H; simp only [h.in_g_iff, H]
theorem reads_g (e : E) : G'.Reads (g e) ↔ G.Reads e := by
  simp only [Exec.Reads, Exec.acc?, h.ev]; ev_cases G.ev e
theorem writes_g (e : E) : G'.Writes (g e) ↔ G.Writes e := by
  simp only [Exec.Writes, Exec.acc?, h.ev]; ev_cases G.ev e
theorem mem_g (e : E) : G'.IsMemOp (g e) ↔ G.IsMemOp e := by
  simp only [Exec.IsMemOp, h.reads_g, h.writes_g]
theorem isInit_g (e : E) : G'.IsInit (g e) ↔ G.IsInit e := by
  simp only [Exec.IsInit, h.ev]; ev_cases G.ev e
theorem isThread_g (e : E) : G'.IsThread (g e) ↔ G.IsThread e := by
  simp only [Exec.IsThread, h.ev]; ev_cases G.ev e
theorem unitOf_g (e : E) : G'.issueOf (g e) = (G.issueOf e).map g := by
  simp only [Exec.issueOf, h.ev]; ev_cases G.ev e
theorem iss_g (e : E) : G'.asyncOp (g e) = G.asyncOp e := by
  simp only [Exec.asyncOp, h.ev]; ev_cases G.ev e
theorem thOf_g (e : E) : G'.thOf (g e) = G.thOf e := by
  simp only [Exec.thOf, h.ev]
  cases G.ev e with
  | init => rfl
  | own => rfl
  | unit i a => simp only [Event.mapL, h.ev]; cases G.ev i <;> rfl
theorem ctaOf_g (e : E) : G'.ctaOf (g e) = G.ctaOf e := by
  simp only [Exec.ctaOf, h.ev, h.thOf_g, h.cta]
  cases G.thOf e <;> cases G.ev e <;>
    simp [Event.mapL, List.find?_map, Function.comp_def, h.space, h.home, Option.map_map]
theorem cluOf_g (e : E) : G'.cluOf (g e) = G.cluOf e := by
  simp only [Exec.cluOf, h.ctaOf_g, h.clu]
theorem launchAt_g (e : E) : G'.launchAt (g e) = G.launchAt e := by simp only [Exec.launchAt, h.cluOf_g, h.host.launch]
theorem origin_g (e : E) : G'.originCta (g e) = G.originCta e := by
  simp only [Exec.originCta, h.ev]
  cases G.ev e <;> simp [Event.mapL, h.ctaOf_g]
theorem rv_g (e : E) : G'.rv (g e) = G.rv e := by
  simp only [Exec.rv, Exec.acc?, h.ev]; ev_cases G.ev e
theorem scope_g (e : E) : G'.scope? (g e) = G.scope? e := by
  simp only [Exec.scope?, Exec.acc?, h.ev]; ev_cases G.ev e
theorem strong_g (e : E) : G'.strong (g e) = G.strong e := by
  simp only [Exec.strong, h.scope_g]
theorem rel_g (e : E) : G'.rel (g e) = G.rel e := by
  simp only [Exec.rel, Exec.acc?, h.ev]; ev_cases G.ev e
theorem acq_g (e : E) : G'.acq (g e) = G.acq e := by
  simp only [Exec.acq, Exec.acc?, h.ev]; ev_cases G.ev e
theorem scFence_g (e : E) : G'.ScFence (g e) ↔ G.ScFence e := by
  simp only [Exec.ScFence, h.ev]; ev_cases G.ev e
theorem obj_g (e : E) : G'.obj (g e) = G.obj e := by
  simp only [Exec.obj, Exec.acc?, h.ev]; ev_cases G.ev e
theorem blocks_g (e : E) : G'.blocks (g e) = G.blocks e := by
  simp only [Exec.blocks, Exec.acc?, h.ev]; ev_cases G.ev e
theorem operand_g (e : E) : G'.operand? (g e) = G.operand? e := by
  simp only [Exec.operand?, Exec.acc?, h.ev]; ev_cases G.ev e
theorem proxy_g (e : E) : G'.proxy (g e) = G.proxy e := by
  simp only [Exec.proxy, h.ev]
  cases G.ev e with
  | own t r k x => cases x with
    | acc a => rcases a with ⟨fp, a⟩; cases a <;> rfl
    | _ => rfl
  | _ => simp [Event.mapL, Op.obj_mapR, h.iss_g, List.all_map, Function.comp_def, h.space]
theorem wv_g (e : E) : G'.wv (g e) = G.wv e := by
  simp only [Exec.wv, Exec.acc?, h.ev]
  cases G.ev e with
  | init => rfl
  | own t r k x => cases x with
    | acc a => cases a with | mk fp op => cases op <;> rfl
    | _ => rfl
  | unit i a => cases a with | mk fp op => cases op <;> first | rfl | exact h.rv_g _
theorem isCommit_g (bulk : Bool) (e : E) : G'.IsCommitGroup bulk (g e) ↔ G.IsCommitGroup bulk e := by
  simp only [Exec.IsCommitGroup, h.ev]; ev_cases G.ev e
theorem isExit_g (e : E) : G'.IsExit (g e) ↔ G.IsExit e := by
  simp only [Exec.IsExit, h.ev]; ev_cases G.ev e
theorem tcgen05_g (e : E) : G'.tcgen05 (g e) = G.tcgen05 e := by
  simp only [Exec.tcgen05, h.ev]; ev_cases G.ev e
theorem beforeFence_g (e : E) : G'.tcBeforeFence (g e) = G.tcBeforeFence e := by
  have hi : (G'.issueOf (g e)).bind G'.asyncOp = (G.issueOf e).bind G.asyncOp := by
    rw [h.unitOf_g]; cases G.issueOf e <;> simp [h.iss_g]
  simp only [Exec.tcBeforeFence, hi, h.ev]
  congr 1
  ev_cases G.ev e
theorem afterFence_g (e : E) : G'.tcAfterFence (g e) = G.tcAfterFence e := by
  simp only [Exec.tcAfterFence, h.ev]; ev_cases G.ev e
theorem isFresh_g (e : E) : G'.IsMbarInit (g e) ↔ G.IsMbarInit e := by
  simp only [Exec.IsMbarInit, h.ev]; ev_cases G.ev e
theorem upd_g (e : E) : G'.upd? (g e) = G.upd? e := by
  simp only [Exec.upd?, Exec.acc?, h.ev]; ev_cases G.ev e
theorem allocator_g (e : E) : G'.allocator (g e) = G.allocator e := by
  simp only [Exec.allocator, h.tcgen05_g, h.acc_g, Option.isSome_map]
theorem mbUpdate_g (e : E) : G'.mbUpdate (g e) ↔ G.mbUpdate e := by
  simp only [Exec.mbUpdate, h.upd_g]
theorem heads_g (e : E) : G'.HeadsAcquire (g e) ↔ G.HeadsAcquire e := by
  simp only [Exec.HeadsAcquire, h.acc_g]
  rcases G.acc? e with _ | ⟨p, op⟩
  · simp
  · simp only [Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left']
    simp
theorem effect_g (e : E) : G'.Effect (g e) ↔ G.Effect e := by
  have hu : (∃ u, G'.issueOf u = some (g e)) ↔ ∃ u, G.issueOf u = some e := by
    constructor
    · rintro ⟨u, hu⟩
      rcases h.cases u with ⟨u, rfl⟩ | ⟨l, v, hu', -⟩
      · rw [h.unitOf_g] at hu
        obtain ⟨i, hi, he⟩ := Option.map_eq_some_iff.1 hu
        exact ⟨u, by rw [hi, h.g_inj he]⟩
      · simp [Exec.issueOf, hu'] at hu
    · rintro ⟨u, hu⟩
      exact ⟨g u, by simp [h.unitOf_g, hu]⟩
  simp only [Exec.Effect, h.writes_g, h.obj_g, h.isExit_g, hu]
theorem plainWrite_g (e : E) : G'.WriteOnly (g e) ↔ G.WriteOnly e := by
  simp only [Exec.WriteOnly, h.writes_g, h.reads_g]
theorem isBulk_g (e : E) : G'.IsBulk (g e) ↔ G.IsBulk e := by
  simp only [Exec.IsBulk, h.unitOf_g]
  constructor
  · rintro ⟨i', hi', hb⟩
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 hi'
    exact ⟨i, hi, by rwa [h.iss_g] at hb⟩
  · rintro ⟨i, hi, hb⟩
    exact ⟨g i, by simp [hi], by rwa [h.iss_g]⟩

/-! ## An added initial value -/

/-- What an added initial value is: no access, unit, thread, value read, strength or ordering role; a write of one
location that no other event touches. -/
theorem other_facts {x : E'} (hx : ∀ e, g e ≠ x) :
    G'.IsInit x ∧ G'.Writes x ∧ ¬G'.Reads x ∧ G'.acc? x = none ∧ G'.issueOf x = none ∧ G'.asyncOp x = none ∧
      G'.thOf x = none ∧ ¬G'.IsThread x ∧ G'.strong x = false ∧ G'.rel x = false ∧ G'.acq x = false ∧
      G'.obj x = false ∧ G'.blocks x = false ∧ (∀ y, G'.Overlap x y → y = x) ∧ ∀ l, G'.In x l → ∀ a, f a ≠ l := by
  obtain ⟨l, v, he, hl, hy⟩ := h.other x hx
  have hin : ∀ l', G'.In x l' ↔ l' = l := by simp [Exec.In, Exec.fp, he]
  refine ⟨⟨l, v, he⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun y ⟨l', h1, h2⟩ => hy y ((hin l').1 h1 ▸ h2),
    fun l' h1 => (hin l').1 h1 ▸ hl⟩ <;>
    simp [Exec.Writes, Exec.Reads, Exec.acc?, Exec.issueOf, Exec.asyncOp, Exec.thOf, Exec.IsThread, Exec.strong, Exec.scope?, Exec.rel,
      Exec.acq, Exec.obj, Exec.blocks, he]

/-! ## Relations: `G`'s, carried by `g` -/

/-- An event of `G'` that is no initial value is `G`'s. -/
theorem g_of {x : E'} (hx : ∀ l v, G'.ev x ≠ .init l v) : ∃ e, x = g e := by
  rcases h.cases x with he | ⟨l, v, he, -⟩
  · exact he
  · exact absurd he (hx l v)

omit h in
private theorem img_ends {R : E → E → Prop} {x y : E'} (hr : Img g R x y) : (∃ a, x = g a) ∧ ∃ b, y = g b := by
  obtain ⟨a, b, rfl, rfl, -⟩ := hr
  exact ⟨⟨a, rfl⟩, b, rfl⟩

omit h in
theorem img_g (hg : Function.Injective g) {R : E → E → Prop} (a b : E) : Img g R (g a) (g b) ↔ R a b := by
  constructor
  · rintro ⟨a', b', ha, hb, hr⟩
    rwa [hg ha, hg hb]
  · exact fun hr => ⟨a, b, rfl, rfl, hr⟩

omit h in
/-- A relation of `G'` between `G`'s events only, and there `R`, is `R`'s image. -/
private theorem eq_img {R' : E' → E' → Prop} {R : E → E → Prop}
    (hx : ∀ x y, R' x y → (∃ a, x = g a) ∧ ∃ b, y = g b) (hg : ∀ a b, R' (g a) (g b) ↔ R a b) : R' = Img g R := by
  funext x y
  apply propext
  constructor
  · intro hr
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := hx x y hr
    exact ⟨a, b, rfl, rfl, (hg a b).1 hr⟩
  · rintro ⟨a, b, rfl, rfl, hr⟩
    exact (hg a b).2 hr

omit h in
private theorem img_union {R S : E → E → Prop} (x y : E') :
    (Img g R x y ∨ Img g S x y) ↔ Img g (fun a b => R a b ∨ S a b) x y := by
  constructor
  · rintro (⟨a, b, ha, hb, hr⟩ | ⟨a, b, ha, hb, hr⟩)
    exacts [⟨a, b, ha, hb, .inl hr⟩, ⟨a, b, ha, hb, .inr hr⟩]
  · rintro ⟨a, b, ha, hb, hr | hr⟩
    exacts [.inl ⟨a, b, ha, hb, hr⟩, .inr ⟨a, b, ha, hb, hr⟩]

omit h in
private theorem ex_img_right (hg : Function.Injective g) {R : E → E → Prop} (a : E) (P : E' → Prop) :
    (∃ w, Img g R (g a) w ∧ P w) ↔ ∃ w, R a w ∧ P (g w) := by
  constructor
  · rintro ⟨_, ⟨a', w, ha, rfl, hr⟩, hp⟩
    exact ⟨w, hg ha ▸ hr, hp⟩
  · rintro ⟨w, hr, hp⟩
    exact ⟨g w, ⟨a, w, rfl, rfl, hr⟩, hp⟩

omit h in
private theorem ex_img_left (hg : Function.Injective g) {R : E → E → Prop} (b : E) (P : E' → Prop) :
    (∃ w, Img g R w (g b) ∧ P w) ↔ ∃ w, R w b ∧ P (g w) := by
  constructor
  · rintro ⟨_, ⟨w, b', rfl, hb, hr⟩, hp⟩
    exact ⟨w, hg hb ▸ hr, hp⟩
  · rintro ⟨w, hr, hp⟩
    exact ⟨g w, ⟨w, b, rfl, rfl, hr⟩, hp⟩

private theorem rf_ends {w r : E'} {l : B} (hr : G'.rf w l r) : (∃ a, w = g a) ∧ ∃ b, r = g b := by
  obtain ⟨w, l, r, rfl, -, rfl, -⟩ := (h.rf _ _ _).1 hr
  exact ⟨⟨w, rfl⟩, r, rfl⟩

theorem rf_g (w r : E) (l : A) : G'.rf (g w) (f l) (g r) ↔ G.rf w l r := by
  rw [h.rf]
  constructor
  · rintro ⟨w', l', r', hw, hl, hr, hrf⟩
    rwa [h.g_inj hw, h.f_inj hl, h.g_inj hr]
  · exact fun hrf => ⟨w, l, r, rfl, rfl, rfl, hrf⟩

private theorem rf_ex (w r : E) : (∃ l, G'.rf (g w) l (g r)) ↔ ∃ l, G.rf w l r := by
  constructor
  · rintro ⟨l', hr⟩
    obtain ⟨w', l, r', hw, rfl, hr', hrf⟩ := (h.rf _ _ _).1 hr
    exact ⟨l, by rwa [h.g_inj hw, h.g_inj hr']⟩
  · rintro ⟨l, hr⟩
    exact ⟨f l, (h.rf_g w r l).2 hr⟩

theorem co_g (a b : E) : G'.co (g a) (g b) ↔ G.co a b := by
  rw [h.co]
  constructor
  · rintro ⟨a', b', ha, hb, hc⟩
    rwa [h.g_inj ha, h.g_inj hb]
  · exact fun hc => ⟨a, b, rfl, rfl, hc⟩
theorem sc_g (a b : E) : G'.sc (g a) (g b) ↔ G.sc a b := by
  rw [h.sc]
  constructor
  · rintro ⟨a', b', ha, hb, hc⟩
    rwa [h.g_inj ha, h.g_inj hb]
  · exact fun hc => ⟨a, b, rfl, rfl, hc⟩
theorem covers_g (a b : E) : G'.ScopeIncludes (g a) (g b) ↔ G.ScopeIncludes a b := by
  unfold Exec.ScopeIncludes
  rw [h.scope_g]
  split <;> simp [h.ctaOf_g, h.cluOf_g, Exec.deviceOf, h.launchAt_g, h.host.device]

private theorem g_of_po {x y : E'} (hp : G'.po x y) : (∃ a, x = g a) ∧ ∃ b, y = g b := by
  obtain ⟨_, _, _, _, _, _, _, hx, hy, -⟩ := hp
  exact ⟨h.g_of fun l v he => by simp [he] at hx, h.g_of fun l v he => by simp [he] at hy⟩

private theorem po_g (a b : E) : G'.po (g a) (g b) ↔ G.po a b := by
  simp only [Exec.po, h.ev, h.ro]
  cases G.ev a <;> cases G.ev b <;> simp [Event.mapL]

theorem commits_g (bulk : Bool) (c b : E) (k : Nat) : G'.CommitsBetween bulk (g c) (g b) k ↔ G.CommitsBetween bulk c b k := by
  induction k generalizing c with
  | zero => simp [Exec.CommitsBetween, h.po_g]
  | succ k ih =>
    simp only [Exec.CommitsBetween]
    constructor
    · rintro ⟨c', h1, h2, h3⟩
      obtain ⟨-, d, rfl⟩ := h.g_of_po h1
      exact ⟨d, (h.po_g ..).1 h1, (h.isCommit_g ..).1 h2, (ih d).1 h3⟩
    · rintro ⟨d, h1, h2, h3⟩
      exact ⟨g d, (h.po_g ..).2 h1, (h.isCommit_g ..).2 h2, (ih d).2 h3⟩
theorem reportArm_g (a j : E) (c : AsyncOp) (b : E) : G'.TrackedByArm (g a) (g j) c (g b) ↔ G.TrackedByArm a j c b := by
  simp only [Exec.TrackedByArm, h.ev]
  cases G.ev b with
  | init => rfl
  | own t r k y => cases y with
    | asyncWait d => cases d <;> simp [Event.mapL, Ev.mapL, h.po_g, h.commits_g, h.operand_g, h.proxy_g]
    | _ => rfl
  | unit i s => simp [Event.mapL, h.po_g, h.iss_g]
private theorem forall_in_g (e : E) (P : B → Prop) :
    (∀ l', G'.In (g e) l' → P l') ↔ ∀ l, G.In e l → P (f l) := by
  simp only [h.in_g_iff]
  exact ⟨fun H l hl => H _ ⟨l, rfl, hl⟩, fun H l' ⟨l, he, hl⟩ => he ▸ H l hl⟩

theorem tmem_g (x : E) : (∃ l, G'.In (g x) l ∧ G'.space l = .tmem) ↔ ∃ l, G.In x l ∧ G.space l = .tmem := by
  simp only [h.in_g_iff]
  exact ⟨fun ⟨_, ⟨l, rfl, hl⟩, hs⟩ => ⟨l, hl, h.space l ▸ hs⟩, fun ⟨l, hl, hs⟩ => ⟨f l, ⟨l, rfl, hl⟩, (h.space l).trans hs⟩⟩
theorem restricts_g (f₀ x : E) : G'.Restricts (g f₀) (g x) ↔ G.Restricts f₀ x := by
  have hm : (G'.IsMbarInit (g x) ∧ G'.po (g x) (g f₀)) ↔ G.IsMbarInit x ∧ G.po x f₀ :=
    and_congr (h.isFresh_g x) (h.po_g x f₀)
  have hs : (G'.IsMemOp (g x) ∧
      ∀ l, G'.In (g x) l → G'.space l = .shared ∧ G'.home l = G'.ctaOf (g f₀)) ↔
      G.IsMemOp x ∧ ∀ l, G.In x l → G.space l = .shared ∧ G.home l = G.ctaOf f₀ :=
    and_congr (h.mem_g x)
      ((h.forall_in_g x _).trans (by simp only [h.space, h.home, h.ctaOf_g]))
  have hc : (G'.IsMemOp (g x) ∧
      ∀ l, G'.In (g x) l → G'.space l = .shared ∧ G'.clu (G'.home l) = G'.cluOf (g f₀)) ↔
      G.IsMemOp x ∧ ∀ l, G.In x l → G.space l = .shared ∧ G.clu (G.home l) = G.cluOf f₀ :=
    and_congr (h.mem_g x)
      ((h.forall_in_g x _).trans (by simp only [h.space, h.home, h.cluOf_g, h.clu]))
  unfold Exec.Restricts
  rw [h.ev]
  cases G.ev f₀ with
  | own t r k e =>
    cases e with
    | fence fn =>
      cases fn with
      | restricted c => cases c <;> first | exact hm | exact hs | exact hc
      | _ => exact Iff.rfl
    | _ => exact Iff.rfl
  | _ => exact Iff.rfl

theorem po_iff : G'.po = Img g G.po := eq_img (fun _ _ => h.g_of_po) h.po_g
theorem sameThread_iff : G'.SameThread = Img g G.SameThread := by
  refine eq_img (fun x y hs => ?_) fun a b => ?_
  · obtain ⟨_, _, _, _, _, _, _, hx, hy⟩ := hs
    exact ⟨h.g_of fun l v he => by simp [he] at hx, h.g_of fun l v he => by simp [he] at hy⟩
  · simp only [Exec.SameThread, h.ev]
    cases G.ev a <;> cases G.ev b <;> simp [Event.mapL]
theorem morallyStrong_iff : G'.MorallyStrong = Img g G.MorallyStrong := by
  refine eq_img (fun x y hm => ?_) fun a b => ?_
  · rcases hm.1 with hs | ⟨hx, hy⟩
    · rw [h.sameThread_iff] at hs
      exact img_ends hs
    · exact ⟨h.g_of fun l v he => by simp [Exec.ScopeIncludes, Exec.scope?, Exec.acc?, he] at hx,
        h.g_of fun l v he => by simp [Exec.ScopeIncludes, Exec.scope?, Exec.acc?, he] at hy⟩
  · simp only [Exec.MorallyStrong, h.sameThread_iff, img_g h.g_inj, h.covers_g, h.proxy_g,
      h.mem_g, h.sameFp_g, h.address_g, h.thOf_g, h.scope_g]
theorem atomicWith_iff : G'.AtomicWith = Img g G.AtomicWith := by
  refine eq_img (fun x y hm => ?_) fun a b => ?_
  · rcases hm with hm | ⟨hx, hy, -⟩
    · rw [h.morallyStrong_iff] at hm
      exact img_ends hm
    · exact ⟨h.g_of fun l v he => by simp [Exec.obj, Exec.acc?, he] at hx,
        h.g_of fun l v he => by simp [Exec.obj, Exec.acc?, he] at hy⟩
  · simp only [Exec.AtomicWith, h.morallyStrong_iff, img_g h.g_inj, h.obj_g, h.sameFp_g]
theorem readsFrom_iff : G'.ReadsFrom = Img g G.ReadsFrom :=
  eq_img (fun _ _ ⟨⟨_, hr⟩, _⟩ => h.rf_ends hr) fun a b => by
    simp only [Exec.ReadsFrom, h.rf_ex, h.in_g_iff, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, h.rf_g]
    exact and_congr_right fun _ => ⟨fun k l hl => (h.rf_g a b l).1 (k _ l rfl hl), fun k _ l e hl => e ▸ (h.rf_g a b l).2 (k l hl)⟩
theorem hop_iff : G'.Hop = Img g G.Hop :=
  eq_img (fun x y ⟨hr, _⟩ => img_ends (h.readsFrom_iff ▸ hr)) fun a b => by
    simp only [Exec.Hop, h.readsFrom_iff, h.morallyStrong_iff, img_g h.g_inj]
theorem obs_iff : G'.Obs = Img g G.Obs := by
  have hr : (fun a b => G'.ReadsFrom a b ∧ G'.AtomicWith a b) =
      Img g (fun a b => G.ReadsFrom a b ∧ G.AtomicWith a b) :=
    eq_img (fun x y ⟨hr, _⟩ => img_ends (h.readsFrom_iff ▸ hr)) fun a b => by
      simp only [h.readsFrom_iff, h.atomicWith_iff, img_g h.g_inj]
  refine eq_img (fun x y ho => ?_) fun a b => ?_
  · rcases ho with ho | ⟨ho, -⟩
    · rw [h.hop_iff, transGen_img h.g_inj] at ho
      exact img_ends ho
    · rw [hr, transGen_img h.g_inj] at ho
      exact img_ends ho
  · simp only [Exec.Obs, h.hop_iff, hr, transGen_img h.g_inj, h.morallyStrong_iff, img_g h.g_inj]

private theorem issued_g (a : E) (j' : E') (c : AsyncOp) : G'.Issued (g a) j' c ↔ ∃ j, j' = g j ∧ G.Issued a j c := by
  simp only [Exec.Issued, h.unitOf_g]
  constructor
  · rintro ⟨hu, hc⟩
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hu
    exact ⟨j, rfl, hj, by rwa [h.iss_g] at hc⟩
  · rintro ⟨j, rfl, hj, hc⟩
    exact ⟨by simp [hj], by rwa [h.iss_g]⟩

theorem sameUnit_g (a b : E) : G'.SameUnit (g a) (g b) ↔ G.SameUnit a b := by
  simp only [Exec.SameUnit, h.unitOf_g]
  constructor
  · rintro ⟨i', ha, hb⟩
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 ha
    obtain ⟨i2, hi2, he⟩ := Option.map_eq_some_iff.1 hb
    exact ⟨i, hi, by rw [hi2, h.g_inj he]⟩
  · rintro ⟨i, ha, hb⟩
    exact ⟨g i, by simp [ha], by simp [hb]⟩

theorem rep_iff : G'.CompletedBy = Img g G.CompletedBy := by
  refine eq_img (fun x y hr => ?_) fun a b => ?_
  · refine ⟨h.g_of fun l v he => ?_, h.g_of fun l v he => ?_⟩
    · rcases hr.2 with ⟨⟨_, hx, -⟩, -⟩ | ⟨_, _, ⟨hx, -⟩, -⟩ <;> simp [Exec.issueOf, he] at hx
    · rcases hr.2 with ⟨_, hy⟩ | ⟨_, _, -, ht⟩
      · simp [Exec.obj, Exec.acc?, he] at hy
      · simp [Exec.TrackedByArm, he] at ht
  · simp only [Exec.CompletedBy, h.obj_g, h.sameUnit_g]
    refine and_congr_right fun _ => or_congr_right ⟨fun ⟨j', c, hi, hr⟩ => ?_, fun ⟨j, c, hi, hr⟩ => ?_⟩
    · obtain ⟨j, rfl, hi'⟩ := (h.issued_g a j' c).1 hi
      exact ⟨j, c, hi', (h.reportArm_g ..).1 hr⟩
    · exact ⟨g j, c, (h.issued_g ..).2 ⟨j, rfl, hi⟩, (h.reportArm_g ..).2 hr⟩
theorem pipe_iff : G'.Pipe = Img g G.Pipe := by
  refine eq_img (fun x y hp => ?_) fun a b => ?_
  · obtain ⟨_, _, _, _, ⟨hx, -⟩, ⟨hy, -⟩, -⟩ := hp
    exact ⟨h.g_of fun l v he => by simp [Exec.issueOf, he] at hx,
      h.g_of fun l v he => by simp [Exec.issueOf, he] at hy⟩
  · simp only [Exec.Pipe, h.operand_g, h.overlap_g]
    refine ⟨fun ⟨i', j', a', b', hi, hj, hp, hpp⟩ => ?_,
      fun ⟨i, j, a', b', hi, hj, hp, hpp⟩ => ?_⟩
    · obtain ⟨i, rfl, hi'⟩ := (h.issued_g ..).1 hi
      obtain ⟨j, rfl, hj'⟩ := (h.issued_g ..).1 hj
      exact ⟨i, j, a', b', hi', hj', (h.po_g ..).1 hp, hpp⟩
    · exact ⟨g i, g j, a', b', (h.issued_g ..).2 ⟨i, rfl, hi⟩, (h.issued_g ..).2 ⟨j, rfl, hj⟩, (h.po_g ..).2 hp, hpp⟩

private theorem unitOf_ex (u : E) (P : E' → Prop) :
    (∃ i, G'.issueOf (g u) = some i ∧ P i) ↔ ∃ i, G.issueOf u = some i ∧ P (g i) := by
  simp only [h.unitOf_g]
  constructor
  · rintro ⟨i', hu, hp⟩
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 hu
    exact ⟨i, hi, hp⟩
  · rintro ⟨i, hi, hp⟩
    exact ⟨g i, by simp [hi], hp⟩

theorem relSide_iff : G'.RelPattern = Img g G.RelPattern := by
  refine eq_img (fun x w hr => ?_) fun a b => ?_
  · obtain ⟨hx, rfl | ⟨hw, -⟩⟩ := hr
    · exact ⟨h.g_of fun l v he => by simp [Exec.rel, Exec.acc?, he] at hx,
        h.g_of fun l v he => by simp [Exec.rel, Exec.acc?, he] at hx⟩
    · exact ⟨h.g_of fun l v he => by simp [Exec.rel, Exec.acc?, he] at hx,
        h.g_of fun l v he => by simp [Exec.strong, Exec.scope?, Exec.acc?, he] at hw⟩
  · simp only [Exec.RelPattern, h.rel_g, h.strong_g, h.po_g, h.writes_g, h.sameFp_g, h.address_g, h.g_inj.eq_iff,
      h.unitOf_ex, h.iss_g]
theorem acqSide_iff : G'.AcqPattern = Img g G.AcqPattern := by
  refine eq_img (fun r y ha => ?_) fun a b => ?_
  · obtain ⟨hr, hy, -⟩ := ha
    exact ⟨h.g_of fun l v he => by simp [Exec.HeadsAcquire, Exec.acc?, he] at hr,
      h.g_of fun l v he => by simp [Exec.acq, Exec.acc?, he] at hy⟩
  · simp only [Exec.AcqPattern, h.heads_g, h.acq_g, h.strong_g, h.po_g, h.reads_g, h.sameFp_g, h.address_g, h.g_inj.eq_iff]
theorem sync_iff : G'.Sync = Img g G.Sync := by
  refine eq_img (fun x y hs => ?_) fun a b => ?_
  · have hm := hs.2.1
    rw [h.morallyStrong_iff] at hm
    exact img_ends hm
  · simp only [Exec.Sync, h.sc_g, h.relSide_iff, h.obs_iff, h.acqSide_iff, h.morallyStrong_iff, img_g h.g_inj,
      h.g_inj.ne_iff]
    refine and_congr_left fun _ => or_congr_right ⟨?_, ?_⟩
    · rintro ⟨_, _, ⟨a', w, ha, rfl, hr⟩, ⟨w', r, hw, rfl, ho⟩, ⟨r', b', hr', hb, hq⟩⟩
      cases h.g_inj ha; cases h.g_inj hw; cases h.g_inj hr'; cases h.g_inj hb
      exact ⟨w, r, hr, ho, hq⟩
    · rintro ⟨w, r, hr, ho, hq⟩
      exact ⟨g w, g r, ⟨a, w, rfl, rfl, hr⟩, ⟨w, r, rfl, rfl, ho⟩, ⟨r, b, rfl, rfl, hq⟩⟩
theorem isStart_g (e : E) : G'.IsStart (g e) ↔ G.IsStart e := by
  simp only [Exec.IsStart, h.ev]; ev_cases G.ev e
theorem launch_g (t : Th) : G'.launchOf t = G.launchOf t := by simp only [Exec.launchOf, h.host.launch, h.clu, h.cta]
theorem prereq_g (t t' : Th) : G'.Prereq t t' ↔ G.Prereq t t' := by
  simp only [Exec.Prereq, h.launch_g, h.host.prereqs]
theorem inFlight_g (t t' : Th) : G'.InFlight t t' ↔ G.InFlight t t' := by
  simp only [Exec.InFlight, h.launch_g, h.host.inFlight]
theorem waitsFor_g (e : E) (t : Th) : G'.WaitsFor (g e) t ↔ G.WaitsFor e t := by
  have hw : (∃ t r k, G'.ev (g e) = .own t r k (.asyncWait .grid)) ↔ ∃ t r k, G.ev e = .own t r k (.asyncWait .grid) := by
    simp only [h.ev]; ev_cases G.ev e
  simp only [Exec.WaitsFor, h.thOf_g, h.isStart_g, h.prereq_g, hw, h.inFlight_g]
theorem waitsFor_end {x : E'} {t : Th} (hx : G'.WaitsFor x t) : ∃ e, x = g e :=
  h.g_of fun l v he => by simp [Exec.WaitsFor, Exec.thOf, he] at hx
theorem afterGrid_iff : G'.AfterGrid = Img g G.AfterGrid :=
  eq_img (fun _ _ ⟨_, hx, hy⟩ => ⟨h.g_of fun l v he => by simp [Exec.thOf, he] at hx, h.waitsFor_end hy⟩)
    fun a b => by simp only [Exec.AfterGrid, h.waitsFor_g, h.thOf_g]
theorem triggers_g (b : Bool) (e : E) : G'.Triggers b (g e) ↔ G.Triggers b e := by
  simp only [Exec.Triggers, h.ev]; ev_cases G.ev e
theorem triggers_end {b : Bool} {x : E'} (hx : G'.Triggers b x) : ∃ e, x = g e :=
  h.g_of fun l v he => by simp [Exec.Triggers, he] at hx
theorem starts_iff : G'.Starts = Img g G.Starts := by
  refine eq_img (fun x y hs => ?_) fun a b => ?_
  · rcases hs with ⟨hg, -⟩ | ⟨-, -, -, ⟨_, _, _, hy⟩, z, _, _, ⟨_, _, _, _, _, _, _, hx, -⟩, -⟩
    · rw [h.afterGrid_iff] at hg; exact img_ends hg
    · exact ⟨h.g_of fun l v he => by simp [he] at hx, h.g_of fun l v he => by simp [he] at hy⟩
  · simp only [Exec.Starts, Exec.LetsStart, h.afterGrid_iff, img_g h.g_inj, h.isStart_g, h.rel_g, h.writes_g, h.covers_g,
      h.thOf_g, h.inFlight_g]
    refine or_congr_right (and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_)
    constructor
    · rintro ⟨z, t, t', hp, hz, r⟩
      obtain ⟨z, rfl⟩ := h.triggers_end hz
      exact ⟨z, t, t', (h.po_g ..).1 hp, (h.triggers_g ..).1 hz, r⟩
    · rintro ⟨z, t, t', hp, hz, r⟩
      exact ⟨g z, t, t', (h.po_g ..).2 hp, (h.triggers_g ..).2 hz, r⟩
theorem ended_g {D : E → Prop} {D' : E' → Prop} (hD : ∀ e, D' (g e) ↔ D e) (t : Th) :
    G'.Ended D' t ↔ G.Ended D t := by
  constructor
  · rintro ⟨e', hd, he⟩
    obtain ⟨e, rfl⟩ : ∃ e, e' = g e := h.g_of fun l v hv => by simp [hv] at he
    refine ⟨e, (hD e).1 hd, ?_⟩
    rw [h.ev, h.answer, h.clu, h.cta] at he
    revert he
    cases G.ev e with
    | own _ _ _ x => cases x <;> simp [Event.mapL, Ev.mapL]
    | _ => simp [Event.mapL]
  · rintro ⟨e, hd, he⟩
    refine ⟨g e, (hD e).2 hd, ?_⟩
    rw [h.ev, h.answer, h.clu, h.cta]
    revert he
    cases G.ev e with
    | own _ _ _ x => cases x <;> simp [Event.mapL, Ev.mapL]
    | _ => simp [Event.mapL]
theorem letsGo_g {D : E → Prop} {D' : E' → Prop} (hD : ∀ e, D' (g e) ↔ D e) (t : Th) :
    G'.LetsGo D' t ↔ G.LetsGo D t := by
  unfold Exec.LetsGo
  rw [h.ended_g hD, h.cta]
  refine or_congr ⟨?_, ?_⟩ (and_congr_right fun _ => ⟨fun k e hd he => ?_, fun k e' hd he => ?_⟩)
  · rintro ⟨e', hd, he, hc⟩
    obtain ⟨e, rfl⟩ := h.triggers_end he
    exact ⟨e, (hD e).1 hd, (h.triggers_g ..).1 he, (h.ctaOf_g e).symm.trans hc⟩
  · rintro ⟨e, hd, he, hc⟩
    exact ⟨g e, (hD e).2 hd, (h.triggers_g ..).2 he, (h.ctaOf_g e).trans hc⟩
  · rw [← h.ctaOf_g e]; exact k _ ((hD e).2 hd) ((h.triggers_g ..).2 he)
  · obtain ⟨e, rfl⟩ := h.triggers_end he
    rw [h.ctaOf_g e]; exact k e ((hD e).1 hd) ((h.triggers_g ..).1 he)
theorem waited_g (e : E) : G'.IsWait (g e) ↔ G.IsWait e := by
  simp only [Exec.IsWait, h.blocks_g, h.rep_iff, h.afterGrid_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, b, _, hb, hr⟩ | ⟨a, b, _, hb, hr⟩⟩
    exacts [⟨a, .inl (h.g_inj hb ▸ hr)⟩, ⟨a, .inr (h.g_inj hb ▸ hr)⟩]
  · exact fun ⟨a, hr⟩ => ⟨g a, hr.imp (⟨a, e, rfl, rfl, ·⟩) (⟨a, e, rfl, rfl, ·⟩)⟩
theorem waitsFor_iff : G'.Enables = Img g G.Enables := by
  refine eq_img (fun x y hw => ?_) fun a b => ?_
  · rcases hw with ⟨-, hp, -⟩ | hu | ⟨hr, -⟩ | ha
    · exact h.g_of_po hp
    · obtain ⟨b, rfl⟩ : ∃ b, y = g b := h.g_of fun l v he => by simp [Exec.issueOf, he] at hu
      rw [h.unitOf_g] at hu
      obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 hu
      exact ⟨⟨a, rfl⟩, b, rfl⟩
    · rw [h.rep_iff] at hr
      exact img_ends hr
    · rw [h.afterGrid_iff] at ha
      exact img_ends ha
  · simp only [Exec.Enables, h.afterGrid_iff, h.waited_g, h.po_g, h.acq_g, h.effect_g, h.reads_g, h.plainWrite_g, h.strong_g,
      h.overlap_g, h.unitOf_g, h.rep_iff, img_g h.g_inj, h.writes_g, Option.map_eq_some_iff, h.g_inj.eq_iff, exists_eq_right]
theorem dep_iff : G'.Dep = Img g G.Dep := by
  refine eq_img (fun x y hd => ?_) fun a b => ?_
  · rcases hd with ⟨⟨i, hx, hy⟩, -⟩ | ⟨_, hr⟩
    · exact ⟨h.g_of fun l v he => by simp [Exec.issueOf, he] at hx,
        h.g_of fun l v he => by simp [Exec.issueOf, he] at hy⟩
    · exact h.rf_ends hr
  · simp only [Exec.Dep, h.sameUnit_g, h.writes_g, h.rf_ex]
theorem before_iff : G'.Before = Img g G.Before := by
  have hu : (fun a b => G'.Enables a b ∨ G'.Dep a b) = Img g (fun a b => G.Enables a b ∨ G.Dep a b) := by
    rw [h.waitsFor_iff, h.dep_iff]
    funext x y
    exact propext (img_union x y)
  funext x y
  apply propext
  unfold Exec.Before
  rw [hu]
  exact transGen_img h.g_inj x y
theorem poTc_iff : G'.CausalPo = Img g G.CausalPo :=
  eq_img (fun _ _ hp => h.g_of_po hp.1) fun a b => by
    simp only [Exec.CausalPo, h.po_g, h.tcgen05_g, h.allocator_g, h.beforeFence_g, h.afterFence_g]
theorem tcSync_iff : G'.TcSync = Img g G.TcSync := by
  refine eq_img (fun u v hs => ?_) fun a b => ?_
  · obtain ⟨-, -, w, r, hw, ho, -, hp⟩ := hs
    refine ⟨?_, (h.g_of_po hp).2⟩
    rcases hw with rfl | hw
    · rw [h.obs_iff] at ho; exact (img_ends ho).1
    · exact (h.g_of_po hw).1
  · simp only [Exec.TcSync, h.beforeFence_g, h.afterFence_g]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨w', r', hw, ho, hb, hp⟩
      rw [h.obs_iff] at ho
      obtain ⟨w, r, rfl, rfl, ho⟩ := ho
      exact ⟨w, r, hw.imp (h.g_inj ·) (h.po_g ..).1, ho, by rwa [h.blocks_g] at hb, (h.po_g ..).1 hp⟩
    · rintro ⟨w, r, hw, ho, hb, hp⟩
      exact ⟨g w, g r, hw.imp (congrArg g) (h.po_g ..).2, by rw [h.obs_iff, img_g h.g_inj]; exact ho,
        by rwa [h.blocks_g], (h.po_g ..).2 hp⟩
theorem joins_iff : G'.Joins = Img g G.Joins := by
  refine eq_img (fun x s hj => ?_) fun a b => ?_
  · obtain ⟨-, c, hc, w, -, _, _, _, _, _, _, hx, -⟩ := hj
    exact ⟨h.g_of fun l v he => by simp [he] at hx, (h.g_of_po hc).2⟩
  · simp only [Exec.Joins, h.upd_g, h.po_iff, h.hop_iff, ex_img_left h.g_inj, h.ev]
    refine and_congr_right fun _ => exists_congr fun c => and_congr_right fun _ =>
      exists_congr fun w => and_congr_right fun _ => ?_
    cases G.ev a <;> cases G.ev w <;> simp [Event.mapL]
/-- Every step of `G'`, whatever event it carries, is between `G`'s events. -/
theorem carries_ends {x u v : E'} (hc : G'.Carries x u v) : (∃ a, u = g a) ∧ ∃ b, v = g b := by
  rcases hc with hp | ⟨hs, -⟩ | ⟨hs, -⟩ | hp | ⟨hi, -⟩ | hg
  · exact h.g_of_po hp.1
  · rw [h.sync_iff] at hs; exact img_ends hs
  · rw [h.tcSync_iff] at hs; exact img_ends hs
  · rw [h.pipe_iff] at hp; exact img_ends hp
  · obtain ⟨b, rfl⟩ : ∃ b, v = g b := h.g_of fun l v he => by simp [Exec.issueOf, he] at hi
    rw [h.unitOf_g] at hi
    obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 hi
    exact ⟨⟨a, rfl⟩, b, rfl⟩
  · rw [h.starts_iff] at hg; exact img_ends hg
theorem carries_iff (x : E) : G'.Carries (g x) = Img g (G.Carries x) :=
  eq_img (fun _ _ => h.carries_ends) fun a b => by
    simp only [Exec.Carries, h.starts_iff, h.poTc_iff, h.sync_iff, h.tcSync_iff, h.pipe_iff, img_g h.g_inj, h.restricts_g, h.tmem_g, h.unitOf_g, h.obj_g, Option.map_eq_some_iff, h.g_inj.eq_iff, exists_eq_right]
theorem along_iff (x : E) (u v : E') : G'.Along (g x) u v ↔ u = v ∨ Img g (G.Along x) u v := by
  unfold Exec.Along
  rw [h.carries_iff]
  exact reflTransGen_img h.g_inj u v
theorem along_g (x a b : E) : G'.Along (g x) (g a) (g b) ↔ G.Along x a b := by
  rw [h.along_iff, img_g h.g_inj, h.g_inj.eq_iff]
  exact ⟨fun | .inl rfl => .refl | .inr hr => hr, .inr⟩
theorem aloneBefore_iff : G'.AloneBefore = Img g G.AloneBefore := by
  refine eq_img (fun x s hc => ?_) fun a b => ?_
  · rcases hc with hc | hj | ⟨-, hp⟩ | hg
    · rw [h.rep_iff] at hc; exact img_ends hc
    · rw [h.joins_iff] at hj; exact img_ends hj
    · exact h.g_of_po hp
    · rw [h.afterGrid_iff] at hg; exact img_ends hg
  · simp only [Exec.AloneBefore, h.afterGrid_iff, h.rep_iff, h.joins_iff, h.allocator_g, h.po_g, img_g h.g_inj]
theorem reach_iff (x y : E') : G'.BaseCause x y ↔ x = y ∨ Img g G.BaseCause x y := by
  constructor
  · rintro ⟨s, hs, hy⟩
    obtain ⟨a, rfl⟩ | rfl : (∃ a, x = g a) ∨ x = y := by
      rcases hs with _ | hs
      · rcases Relation.reflTransGen_iff_eq_or_transGen.1 hy with rfl | ht
        · exact .inr rfl
        · obtain ⟨_, hc, -⟩ := Relation.TransGen.head'_iff.1 ht
          exact .inl (h.carries_ends hc).1
      · rw [h.aloneBefore_iff] at hs; exact .inl (img_ends hs).1
    · obtain ⟨c, rfl, hc⟩ : ∃ c, s = g c ∧ Relation.ReflGen G.AloneBefore a c := by
        rcases hs with _ | hs
        · exact ⟨a, rfl, .refl⟩
        · rw [h.aloneBefore_iff] at hs
          obtain ⟨a', c, ha, rfl, hs⟩ := hs
          cases h.g_inj ha
          exact ⟨c, rfl, .single hs⟩
      rcases (h.along_iff _ _ _).1 hy with rfl | ⟨c', b, he, rfl, hy⟩
      · exact .inr ⟨a, c, rfl, rfl, c, hc, .refl⟩
      · cases h.g_inj he
        exact .inr ⟨a, b, rfl, rfl, c, hc, hy⟩
    · exact .inl rfl
  · rintro (rfl | ⟨a, b, rfl, rfl, s, hs, hy⟩)
    · exact ⟨_, .refl, .refl⟩
    · refine ⟨g s, ?_, (h.along_g ..).2 hy⟩
      rcases hs with _ | hs
      · exact .refl
      · exact .single (by rw [h.aloneBefore_iff, img_g h.g_inj]; exact hs)
private theorem reach_g (a b : E) : G'.BaseCause (g a) (g b) ↔ G.BaseCause a b := by
  rw [h.reach_iff, img_g h.g_inj, h.g_inj.eq_iff]
  exact ⟨fun | .inl rfl => ⟨a, .refl, .refl⟩ | .inr hr => hr, .inr⟩

/-- A crossing's fences are `G`'s events. -/
theorem proxyFence_ends {q f a : E'} (hp : G'.ProxyFence q f a) : (∃ e, q = g e) ∧ ∃ e, f = g e := by
  obtain ⟨-, hp⟩ := hp
  constructor <;> refine h.g_of fun l v he => ?_ <;> simp [he] at hp

theorem proxyFence_g (q f a : E) : G'.ProxyFence (g q) (g f) (g a) ↔ G.ProxyFence q f a := by
  unfold Exec.ProxyFence
  refine and_congr (by simp only [h.ctaOf_g, h.origin_g]) ?_
  have hr := h.restricts_g q a
  simp only [h.ev]
  cases G.ev q with
  | own t r k y => cases y with
    | fence fn => cases G.ev f with
      | own t' r' k' z => cases z with
        | fence fn' =>
          cases fn <;> cases fn' <;> simp only [Event.mapL, Ev.mapL, h.operand_g, Exec.deviceOf, h.launchAt_g, h.host.device]
          · rename_i c c'
            rcases c with _ | b | b <;> rcases c' with _ | b' | b' <;> simp
            cases b <;> cases b' <;> simp [h.proxy_g, hr]
          · refine and_congr h.g_inj.eq_iff (and_congr (by rw [h.proxy_g]) ((h.forall_in_g a _).trans ?_))
            rename_i w _
            cases w <;> simp only [h.space, h.home, h.ctaOf_g]
        | _ => cases fn <;> simp [Event.mapL, Ev.mapL]
      | _ => cases fn <;> simp [Event.mapL, Ev.mapL]
    | asyncWait d => cases G.ev f with
      | own t' r' k' z => cases z with
        | asyncWait d' =>
          cases d <;> cases d' <;> simp [Event.mapL, Ev.mapL, h.g_inj.eq_iff, h.proxy_g]
        | _ => cases d <;> simp [Event.mapL, Ev.mapL]
      | _ => cases d <;> simp [Event.mapL]
    | _ => simp [Event.mapL, Ev.mapL]
  | _ => simp [Event.mapL]

theorem wait_g (e : E) (d : AsyncWait) {t r k} :
    G'.ev (g e) = .own t r k (.asyncWait d) ↔ G.ev e = .own t r k (.asyncWait d) := by
  rw [h.ev]
  cases G.ev e with
  | own t' r' k' y => cases y <;> simp [Event.mapL, Ev.mapL]
  | _ => simp [Event.mapL]

theorem surfaces_g (x f : E) : G'.Surfaces (g x) (g f) ↔ G.Surfaces x f := by
  simp only [Exec.Surfaces, h.afterGrid_iff, h.proxy_g, h.proxyFence_g, h.isStart_g, h.isBulk_g, h.rep_iff, img_g h.g_inj, h.wait_g, ne_eq]

/-- What an event of `G` reaches is one of `G`'s. -/
private theorem reach_end {a : E} {y : E'} (hr : G'.BaseCause (g a) y) : ∃ b, y = g b := by
  rcases (h.reach_iff _ _).1 hr with rfl | hr
  exacts [⟨a, rfl⟩, (img_ends hr).2]

theorem across_g (x y f₀ e : E) : G'.Across (g x) (g y) (g f₀) (g e) ↔ G.Across x y f₀ e := by
  have fence (a : E) : (∃ t r k, G'.ev (g a) = .own t r k (.fence .aliased)) ↔
      ∃ t r k, G.ev a = .own t r k (.fence .aliased) := by
    simp only [h.ev]; ev_cases G.ev a
  unfold Exec.Across
  rw [h.along_g, h.address_g, h.address_g]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨a, ha, h1, h2⟩
    obtain ⟨a, rfl⟩ : ∃ e, a = g e := h.g_of fun l v he => by simp [Exec.IsStart, he] at ha
    exact ⟨a, ha.imp (fence a).1 (h.isStart_g a).1, (h.along_g ..).1 h1, (h.along_g ..).1 h2⟩
  · rintro ⟨a, ha, h1, h2⟩
    exact ⟨g a, ha.imp (fence a).2 (h.isStart_g a).2, (h.along_g ..).2 h1, (h.along_g ..).2 h2⟩

theorem pPBase_iff : G'.ProxyPreserved = Img g G.ProxyPreserved := by
  refine eq_img (fun x y hp => ?_) fun a b => ?_
  · obtain ⟨hne, hp⟩ := hp
    have hr : G'.BaseCause x y := by
      have on {f e} (ha : G'.Across x y f e) : G'.Along x f e := ha.elim (·.2) fun ⟨_, _, h1, h2⟩ => h1.trans h2
      rcases hp with ⟨hr, -⟩ | ⟨f, ⟨s, hs, hf⟩, -, ⟨-, hy⟩ | ⟨q, p, -, h1, h2, h3⟩⟩
      exacts [hr, ⟨s, hs, hf.trans (on hy)⟩, ⟨s, hs, ((hf.trans (on h1)).trans h2).trans h3⟩]
    rw [h.reach_iff] at hr
    rcases hr with rfl | hr
    exacts [absurd rfl hne, img_ends hr]
  · simp only [Exec.ProxyPreserved, h.g_inj.ne_iff, h.reach_g, h.proxy_g, h.ctaOf_g, h.address_g]
    refine and_congr_right fun _ => or_congr_right ⟨?_, ?_⟩
    · rintro ⟨f, hf, hs, hy⟩
      obtain ⟨f, rfl⟩ := h.reach_end hf
      refine ⟨f, (h.reach_g ..).1 hf, (h.surfaces_g ..).1 hs, hy.imp (And.imp_right (h.across_g ..).1) ?_⟩
      rintro ⟨q, p, hp, h1, h2, h3⟩
      obtain ⟨⟨q, rfl⟩, p, rfl⟩ := h.proxyFence_ends hp
      exact ⟨q, p, (h.proxyFence_g ..).1 hp, (h.across_g ..).1 h1, (h.along_g ..).1 h2, (h.along_g ..).1 h3⟩
    · rintro ⟨f, hf, hs, hy⟩
      refine ⟨g f, (h.reach_g ..).2 hf, (h.surfaces_g ..).2 hs, hy.imp (And.imp_right (h.across_g ..).2) ?_⟩
      rintro ⟨q, p, hp, h1, h2, h3⟩
      exact ⟨g q, g p, (h.proxyFence_g ..).2 hp, (h.across_g ..).2 h1, (h.along_g ..).2 h2, (h.along_g ..).2 h3⟩
theorem visible_iff : G'.MadeVisible = Img g G.MadeVisible := by
  refine eq_img (fun x y ⟨_, w, hw, hy, _⟩ => ?_) fun a b => ?_
  · rw [h.afterGrid_iff] at hw
    obtain ⟨⟨x, rfl⟩, w, rfl⟩ := img_ends hw
    rcases (h.along_iff ..).1 hy with rfl | hy
    exacts [⟨⟨x, rfl⟩, w, rfl⟩, ⟨⟨x, rfl⟩, (img_ends hy).2⟩]
  · simp only [Exec.MadeVisible, h.proxy_g]
    refine and_congr_right fun _ => ⟨fun ⟨w, hw, hy, hl⟩ => ?_, fun ⟨w, hw, hy, hl⟩ =>
      ⟨g w, by rwa [h.afterGrid_iff, img_g h.g_inj], (h.along_g ..).2 hy, by simpa only [h.launchAt_g] using hl⟩⟩
    rw [h.afterGrid_iff] at hw
    obtain ⟨w, rfl⟩ := (img_ends hw).2
    exact ⟨w, by rwa [img_g h.g_inj] at hw, (h.along_g ..).1 hy, by simpa only [h.launchAt_g] using hl⟩
theorem initSignal_iff : G'.MbarInitSignal = Img g G.MbarInitSignal := by
  refine eq_img (fun x s hi => ?_) fun a b => ?_
  · obtain ⟨hx, hs, -⟩ := hi
    exact ⟨h.g_of fun l v he => by simp [Exec.IsMbarInit, he] at hx,
      h.g_of fun l v he => by simp [Exec.obj, Exec.acc?, he] at hs⟩
  · simp only [Exec.MbarInitSignal, h.isFresh_g, h.obj_g, h.unitOf_ex, h.reach_g]
theorem cause_iff : G'.Cause = Img g G.Cause := by
  refine eq_img (fun x y hc => ?_) fun a b => ?_
  · rcases hc with hp | ⟨z, ho, hp⟩ | hv | hi
    · rw [h.pPBase_iff] at hp; exact img_ends hp
    · rw [h.obs_iff] at ho; rw [h.pPBase_iff] at hp; exact ⟨(img_ends ho).1, (img_ends hp).2⟩
    · rw [h.visible_iff] at hv; exact img_ends hv
    · rw [h.initSignal_iff] at hi; exact img_ends hi
  · simp only [Exec.Cause, h.pPBase_iff, h.obs_iff, h.visible_iff, h.initSignal_iff, img_g h.g_inj, ex_img_right h.g_inj]
theorem prior_iff (x y : E') : G'.BaseOrBefore x y ↔ x = y ∨ Img g G.BaseOrBefore x y := by
  simp only [Exec.BaseOrBefore, h.reach_iff, h.before_iff]
  constructor
  · rintro ((rfl | ⟨a, b, rfl, rfl, hr⟩) | ⟨a, b, rfl, rfl, hb⟩)
    · exact .inl rfl
    · exact .inr ⟨a, b, rfl, rfl, .inl hr⟩
    · exact .inr ⟨a, b, rfl, rfl, .inr hb⟩
  · rintro (rfl | ⟨a, b, rfl, rfl, hr | hb⟩)
    · exact .inl (.inl rfl)
    · exact .inl (.inr ⟨a, b, rfl, rfl, hr⟩)
    · exact .inr ⟨a, b, rfl, rfl, hb⟩
theorem com_iff : G'.Com = Img g G.Com := by
  refine eq_img (fun x y hc => ?_) fun a b => ?_
  · rcases hc with ⟨_, hr⟩ | hc | ⟨w, l, hr, -, -, hc⟩
    · exact h.rf_ends hr
    · rw [h.co] at hc
      obtain ⟨a, b, rfl, rfl, -⟩ := hc
      exact ⟨⟨a, rfl⟩, b, rfl⟩
    · rw [h.co] at hc
      obtain ⟨-, b, -, rfl, -⟩ := hc
      exact ⟨(h.rf_ends hr).2, b, rfl⟩
  · simp only [Exec.Com, h.rf_ex, h.co_g]
    refine or_congr_right (or_congr_right ⟨fun ⟨w', l', hr, hi, hne, hc⟩ => ?_, fun ⟨w, l, hr, hi, hne, hc⟩ =>
      ⟨g w, f l, (h.rf_g ..).2 hr, (h.in_g ..).2 hi, h.g_inj.ne hne, (h.co_g ..).2 hc⟩⟩)
    obtain ⟨w, l, r, rfl, rfl, hr', hr⟩ := (h.rf _ _ _).1 hr
    cases h.g_inj hr'
    exact ⟨w, l, hr, (h.in_g ..).1 hi, fun he => hne (he ▸ rfl), (h.co_g ..).1 hc⟩

end Ext
end Exec

end Lachesis
