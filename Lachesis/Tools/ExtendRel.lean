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
  [DecidableEq B] [Inhabited Cta] [Inhabited Clu] [Inhabited A] [Inhabited B]

/-- An event over locations `A` as one over `B`: its references to events sent by `g`, its locations by `f`. -/
def Event.mapL {E E' : Type} (g : E → E') (f : A → B) : Event (ids Th Cta Clu A) E → Event (ids Th Cta Clu B) E'
  | .init l v => .init (f l) v
  | .own t r k x => .own t r k (x.mapL f)
  | .unit i a => .unit (g i) ⟨a.fp.map f, a.op.mapR g⟩

theorem Op.mapR_mapR {R R' R'' : Type} {p : Perf} (a : Op R p) (f : R → R') (f' : R' → R'') :
    (a.mapR f).mapR f' = a.mapR (f' ∘ f) := by
  cases a <;> rfl

theorem Event.mapE_mapL {E E' E'' : Type} (g : E → E') (f : A → B) (g' : E' → E'')
    (x : Event (ids Th Cta Clu A) E) : (x.mapL g f).mapE g' = x.mapL (g' ∘ g) f := by
  cases x <;> simp [Event.mapL, Event.mapE, Op.mapR_mapR]

theorem Event.mapL_mapE {E E' E'' : Type} (g : E → E') (f : A → B) (g' : E' → E'')
    (x : Event (ids Th Cta Clu A) E) : (x.mapE g).mapL g' f = x.mapL (g' ∘ g) f := by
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

/-- **`G'` extends `G`**: `g` sends `G`'s events one-to-one into `G'`'s, and `f` its locations into `G'`'s. Every other
event of `G'` is the initial value of a location outside `f`'s image, which no other event touches. Reads-from,
coherence and the Fence-SC order are `G`'s, carried by `g` and `f`; so are the runs, the layout and the `try_cancel`
responses. -/
structure Ext {E E' : Type} (G : Exec (ids Th Cta Clu A) E) (G' : Exec (ids Th Cta Clu B) E') (g : E → E')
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

variable {E E' : Type} {G : Exec (ids Th Cta Clu A) E} {G' : Exec (ids Th Cta Clu B) E'} {g : E → E'} {f : A → B}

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

theorem reflGen_img {R : E → E → Prop} (x y : E') :
    Relation.ReflGen (Img g R) x y ↔ x = y ∨ Img g (Relation.ReflGen R) x y := by
  constructor
  · rintro (_ | ⟨a, b, rfl, rfl, hr⟩)
    · exact .inl rfl
    · exact .inr ⟨a, b, rfl, rfl, .single hr⟩
  · rintro (rfl | ⟨a, b, rfl, rfl, _ | hr⟩)
    · exact .refl
    · exact .refl
    · exact .single ⟨a, b, rfl, rfl, hr⟩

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
  simp only [Exec.fp, h.ev]; ev_cases G.ev e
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
theorem isNc_g (e : E) : G'.IsNc (g e) ↔ G.IsNc e := by
  simp only [Exec.IsNc, h.ev]; ev_cases G.ev e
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
  cases G.ev e <;> simp [Event.mapL, Op.obj_mapR, h.iss_g, List.all_map, Function.comp_def, h.space]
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
  simp only [Exec.tcBeforeFence, h.ev]; ev_cases G.ev e
theorem afterFence_g (e : E) : G'.tcAfterFence (g e) = G.tcAfterFence e := by
  simp only [Exec.tcAfterFence, h.ev]; ev_cases G.ev e
theorem isRestrictedFence_g (e : E) : G'.IsRestrictedFence (g e) ↔ G.IsRestrictedFence e := by
  simp only [Exec.IsRestrictedFence, h.ev]; ev_cases G.ev e
theorem isFresh_g (e : E) : G'.IsMbarInit (g e) ↔ G.IsMbarInit e := by
  simp only [Exec.IsMbarInit, h.ev]; ev_cases G.ev e
theorem upd_g (e : E) : G'.upd? (g e) = G.upd? e := by
  simp only [Exec.upd?, Exec.acc?, h.ev]; ev_cases G.ev e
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
private theorem g_of {x : E'} (hx : ∀ l v, G'.ev x ≠ .init l v) : ∃ e, x = g e := by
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
  split <;> simp [h.ctaOf_g, h.cluOf_g]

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
    | asyncWait d => cases d <;> simp [Event.mapL, Ev.mapL, h.po_g, h.commits_g, h.operand_g]
    | _ => rfl
  | unit i s => simp [Event.mapL, h.po_g, h.iss_g]
private theorem forall_in_g (e : E) (P : B → Prop) :
    (∀ l', G'.In (g e) l' → P l') ↔ ∀ l, G.In e l → P (f l) := by
  simp only [h.in_g_iff]
  exact ⟨fun H l hl => H _ ⟨l, rfl, hl⟩, fun H l' ⟨l, he, hl⟩ => he ▸ H l hl⟩

theorem restrictedAs_g (c : Restrict) (e : E) :
    (∃ t r k, G'.ev (g e) = .own t r k (.fence (.restricted c))) ↔ ∃ t r k, G.ev e = .own t r k (.fence (.restricted c)) := by
  simp only [h.ev]; ev_cases G.ev e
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
      h.mem_g, h.sameFp_g]
theorem atomicWith_iff : G'.AtomicWith = Img g G.AtomicWith := by
  refine eq_img (fun x y hm => ?_) fun a b => ?_
  · rcases hm with hm | ⟨hx, hy, -⟩
    · rw [h.morallyStrong_iff] at hm
      exact img_ends hm
    · exact ⟨h.g_of fun l v he => by simp [Exec.obj, Exec.acc?, he] at hx,
        h.g_of fun l v he => by simp [Exec.obj, Exec.acc?, he] at hy⟩
  · simp only [Exec.AtomicWith, h.morallyStrong_iff, img_g h.g_inj, h.obj_g, h.sameFp_g]
theorem hop_iff : G'.Hop = Img g G.Hop :=
  eq_img (fun _ _ ⟨⟨_, hr⟩, _⟩ => h.rf_ends hr) fun a b => by
    simp only [Exec.Hop, h.rf_ex, h.morallyStrong_iff, img_g h.g_inj]
theorem obs_iff : G'.Obs = Img g G.Obs := by
  have hr : (fun a b => (∃ l, G'.rf a l b) ∧ G'.AtomicWith a b) =
      Img g (fun a b => (∃ l, G.rf a l b) ∧ G.AtomicWith a b) :=
    eq_img (fun _ _ ⟨⟨_, hr⟩, _⟩ => h.rf_ends hr) fun a b => by
      simp only [h.rf_ex, h.atomicWith_iff, img_g h.g_inj]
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
  · simp only [Exec.Pipe, h.operand_g]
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
  · simp only [Exec.RelPattern, h.rel_g, h.strong_g, h.po_g, h.writes_g, h.sameFp_g, h.g_inj.eq_iff,
      h.unitOf_ex, h.iss_g]
theorem acqSide_iff : G'.AcqPattern = Img g G.AcqPattern := by
  refine eq_img (fun r y ha => ?_) fun a b => ?_
  · obtain ⟨hr, hy, -⟩ := ha
    exact ⟨h.g_of fun l v he => by simp [Exec.HeadsAcquire, Exec.acc?, he] at hr,
      h.g_of fun l v he => by simp [Exec.acq, Exec.acc?, he] at hy⟩
  · simp only [Exec.AcqPattern, h.heads_g, h.acq_g, h.strong_g, h.po_g, h.reads_g, h.sameFp_g, h.g_inj.eq_iff]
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
theorem waited_g (e : E) : G'.IsWait (g e) ↔ G.IsWait e := by
  simp only [Exec.IsWait, h.blocks_g, h.rep_iff]
  exact or_congr_right ⟨fun ⟨_, a, b, _, hb, hr⟩ => ⟨a, h.g_inj hb ▸ hr⟩,
    fun ⟨a, hr⟩ => ⟨g a, a, e, rfl, rfl, hr⟩⟩
theorem waitsFor_iff : G'.Enables = Img g G.Enables := by
  refine eq_img (fun x y hw => ?_) fun a b => ?_
  · rcases hw with ⟨-, hp, -⟩ | hu | ⟨hr, -⟩
    · exact h.g_of_po hp
    · obtain ⟨b, rfl⟩ : ∃ b, y = g b := h.g_of fun l v he => by simp [Exec.issueOf, he] at hu
      rw [h.unitOf_g] at hu
      obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 hu
      exact ⟨⟨a, rfl⟩, b, rfl⟩
    · rw [h.rep_iff] at hr
      exact img_ends hr
  · simp only [Exec.Enables, h.waited_g, h.po_g, h.acq_g, h.effect_g, h.reads_g, h.plainWrite_g, h.strong_g,
      h.unitOf_g, h.rep_iff, img_g h.g_inj, h.writes_g, Option.map_eq_some_iff, h.g_inj.eq_iff, exists_eq_right]
theorem objRf_iff : G'.WaitRf = Img g G.WaitRf :=
  eq_img (fun _ _ ⟨_, _, hr⟩ => h.rf_ends hr) fun a b => by
    simp only [Exec.WaitRf, h.obj_g, h.blocks_g, h.rf_ex]
theorem before_iff : G'.Before = Img g G.Before := by
  have hu : (fun a b => G'.Enables a b ∨ G'.WaitRf a b) = Img g (fun a b => G.Enables a b ∨ G.WaitRf a b) := by
    rw [h.waitsFor_iff, h.objRf_iff]
    funext x y
    exact propext (img_union x y)
  funext x y
  apply propext
  unfold Exec.Before
  rw [hu]
  exact transGen_img h.g_inj x y
theorem poTc_iff : G'.CausalPo = Img g G.CausalPo :=
  eq_img (fun _ _ hp => h.g_of_po hp.1) fun a b => by
    simp only [Exec.CausalPo, h.po_g, h.tcgen05_g, h.beforeFence_g, h.afterFence_g]
theorem issueEdge_iff : G'.IssueEdge = Img g G.IssueEdge := by
  refine eq_img (fun i x hi => ?_) fun a b => ?_
  · obtain ⟨-, hu⟩ := hi
    obtain ⟨b, rfl⟩ : ∃ b, x = g b := h.g_of fun l v he => by simp [Exec.issueOf, he] at hu
    rw [h.unitOf_g] at hu
    obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 hu
    exact ⟨⟨a, rfl⟩, b, rfl⟩
  · simp only [Exec.IssueEdge, h.obj_g, h.unitOf_g, Option.map_eq_some_iff, h.g_inj.eq_iff, exists_eq_right]
theorem syncTc_g (e : E) : G'.syncTc (g e) = G.syncTc e := by
  simp only [Exec.syncTc, Exec.asyncOp, h.tcgen05_g, h.ev]; ev_cases G.ev e
private theorem syncAfter_iff : (fun x s => G'.po x s ∧ G'.syncTc x) = Img g fun a b => G.po a b ∧ G.syncTc a :=
  eq_img (fun _ _ hp => h.g_of_po hp.1) fun a b => by simp only [h.po_g, h.syncTc_g]
private theorem syncBefore_iff : (fun i y => G'.po i y ∧ G'.syncTc y) = Img g fun a b => G.po a b ∧ G.syncTc b :=
  eq_img (fun _ _ hp => h.g_of_po hp.1) fun a b => by simp only [h.po_g, h.syncTc_g]
theorem endEdge_iff : G'.EndEdge = Img g G.EndEdge := by
  funext i y
  apply propext
  unfold Exec.EndEdge
  rw [h.issueEdge_iff, show (G'.po i y ∧ G'.syncTc y) = _ from congrFun (congrFun h.syncBefore_iff i) y]
  exact img_union i y
theorem bEdge_iff : G'.BaseEdge = Img g G.BaseEdge := by
  refine eq_img (fun x y hb => ?_) fun a b => ?_
  · rcases hb with hb | ⟨hb, -⟩ | hb | ⟨hb, -⟩
    · rw [h.poTc_iff] at hb; exact img_ends hb
    · rw [h.sync_iff] at hb; exact img_ends hb
    · rw [h.pipe_iff] at hb; exact img_ends hb
    · rw [h.issueEdge_iff] at hb; exact img_ends hb
  · simp only [Exec.BaseEdge, h.poTc_iff, h.sync_iff, h.pipe_iff, h.issueEdge_iff, img_g h.g_inj, h.isRestrictedFence_g,
      h.rel_g]
theorem base_iff : G'.BasePath = Img g G.BasePath := by
  funext x y
  apply propext
  unfold Exec.BasePath
  rw [h.bEdge_iff]
  exact transGen_img h.g_inj x y
private theorem reflImg_g {R : E → E → Prop} {R' : E' → E' → Prop} (hR : R' = Img g R) (a b : E) :
    Relation.ReflGen R' (g a) (g b) ↔ Relation.ReflGen R a b := by
  rw [hR, reflGen_img, img_g h.g_inj, h.g_inj.eq_iff]
  exact ⟨fun | .inl rfl => .refl | .inr hr => hr, .inr⟩
theorem releases_g (f₀ x : E) : G'.Releases (g f₀) (g x) ↔ G.Releases f₀ x := by
  unfold Exec.Releases
  refine and_congr (h.restricts_g ..) ⟨fun ⟨s', hxs, hsf⟩ => ?_, fun ⟨s₀, hxs, hsf⟩ =>
    ⟨g s₀, (h.reflImg_g h.rep_iff _ _).2 hxs, (h.reflImg_g h.base_iff _ _).2 hsf⟩⟩
  obtain ⟨s₀, rfl⟩ : ∃ s₀, s' = g s₀ := by
    rcases hxs with _ | hxs
    · exact ⟨x, rfl⟩
    · rw [h.rep_iff] at hxs; exact (img_ends hxs).2
  exact ⟨s₀, (h.reflImg_g h.rep_iff _ _).1 hxs, (h.reflImg_g h.base_iff _ _).1 hsf⟩
theorem restrictedHop_iff : G'.RestrictedSync = Img g G.RestrictedSync := by
  refine eq_img (fun x y hi => ?_) fun a b => ?_
  · obtain ⟨f, ⟨-, s, hxs, hsf⟩, hs, -⟩ := hi
    rw [h.sync_iff] at hs
    refine ⟨?_, (img_ends hs).2⟩
    rcases hxs with _ | hxs
    · rcases hsf with _ | hsf
      · exact (img_ends hs).1
      · rw [h.base_iff] at hsf; exact (img_ends hsf).1
    · rw [h.rep_iff] at hxs; exact (img_ends hxs).1
  · simp only [Exec.RestrictedSync]
    constructor
    · rintro ⟨f', hf, hs, hr, hq⟩
      rw [h.sync_iff] at hs
      obtain ⟨⟨f₀, rfl⟩, -⟩ := img_ends hs
      rw [img_g h.g_inj] at hs
      exact ⟨f₀, (h.releases_g ..).1 hf, hs, (h.restricts_g ..).1 hr,
        hq.imp (h.isRestrictedFence_g _).1 (h.isRestrictedFence_g _).1⟩
    · rintro ⟨f₀, hf, hs, hr, hq⟩
      exact ⟨g f₀, (h.releases_g ..).2 hf, by rw [h.sync_iff, img_g h.g_inj]; exact hs, (h.restricts_g ..).2 hr,
        hq.imp (h.isRestrictedFence_g _).2 (h.isRestrictedFence_g _).2⟩
theorem tcHop_iff : G'.TcHop = Img g G.TcHop := by
  refine eq_img (fun c f ht => ?_) fun a b => ?_
  · obtain ⟨-, w, r, ho, -, hp, hw⟩ := ht
    have hf := (h.g_of_po hp).2
    rcases hw with rfl | ⟨b, hb, -, hbw⟩
    · rw [h.obs_iff] at ho; exact ⟨(img_ends ho).1, hf⟩
    · rw [h.base_iff] at hb; exact ⟨(img_ends hb).1, hf⟩
  · simp only [Exec.TcHop, h.afterFence_g]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨w', r', ho, hbl, hp, hw⟩
      rw [h.obs_iff] at ho
      obtain ⟨w, r, rfl, rfl, ho⟩ := ho
      rw [h.blocks_g] at hbl
      refine ⟨w, r, ho, hbl, (h.po_g _ _).1 hp, ?_⟩
      rcases hw with hw | ⟨b', hb, hbf, hbw⟩
      · exact .inl (h.g_inj hw)
      · obtain ⟨⟨b0, rfl⟩, -⟩ := h.g_of_po hbw
        rw [h.beforeFence_g] at hbf
        refine .inr ⟨b0, ?_, hbf, (h.po_g _ _).1 hbw⟩
        rw [h.base_iff, img_g h.g_inj] at hb
        exact hb
    · rintro ⟨w, r, ho, hbl, hp, hw⟩
      refine ⟨g w, g r, by rw [h.obs_iff, img_g h.g_inj]; exact ho, by rw [h.blocks_g]; exact hbl,
        (h.po_g _ _).2 hp, ?_⟩
      rcases hw with rfl | ⟨b0, hb, hbf, hbw⟩
      · exact .inl rfl
      · refine .inr ⟨g b0, ?_, by rw [h.beforeFence_g]; exact hbf, (h.po_g _ _).2 hbw⟩
        rw [h.base_iff, img_g h.g_inj]
        exact hb
theorem tcSync_iff : G'.TcSync = Img g G.TcSync := by
  have ht : Relation.TransGen G'.TcHop = Img g (Relation.TransGen G.TcHop) := by
    funext x y; apply propext; rw [h.tcHop_iff]; exact transGen_img h.g_inj x y
  refine eq_img (fun x f hs => ?_) fun a b => ?_
  · obtain ⟨-, c, hc, hh⟩ := hs
    rw [h.rep_iff] at hc
    rw [ht] at hh
    exact ⟨(img_ends hc).1, (img_ends hh).2⟩
  · simp only [Exec.TcSync, ht, h.rep_iff, ex_img_right h.g_inj, img_g h.g_inj]
    refine and_congr_left fun _ => ⟨fun ⟨l', hl, hs⟩ => ?_, fun ⟨l, hl, hs⟩ => ⟨f l, (h.in_g a l).2 hl, ?_⟩⟩
    · obtain ⟨l, rfl, hl0⟩ := (h.in_g_iff a l').1 hl
      exact ⟨l, hl0, by rwa [h.space] at hs⟩
    · rwa [h.space]
theorem joins_iff : G'.Joins = Img g G.Joins := by
  refine eq_img (fun x s hj => ?_) fun a b => ?_
  · obtain ⟨-, c, hc, w, -, _, _, _, _, _, _, hx, -⟩ := hj
    exact ⟨h.g_of fun l v he => by simp [he] at hx, (h.g_of_po hc).2⟩
  · simp only [Exec.Joins, h.upd_g, h.po_iff, h.hop_iff, ex_img_left h.g_inj, h.ev]
    refine and_congr_right fun _ => exists_congr fun c => and_congr_right fun _ =>
      exists_congr fun w => and_congr_right fun _ => ?_
    cases G.ev a <;> cases G.ev w <;> simp [Event.mapL]
theorem exit_iff : G'.CarriedBy = Img g G.CarriedBy := by
  funext x s
  apply propext
  unfold Exec.CarriedBy
  rw [h.rep_iff, h.restrictedHop_iff, h.tcSync_iff, h.joins_iff,
    show (G'.po x s ∧ G'.syncTc x) = _ from congrFun (congrFun h.syncAfter_iff x) s, img_union x s,
    img_union x s, img_union x s]
  exact img_union x s
theorem reach_iff (x y : E') : G'.BaseCause x y ↔ x = y ∨ Img g G.BaseCause x y := by
  simp only [Exec.BaseCause, h.exit_iff, h.endEdge_iff, h.base_iff, reflGen_img]
  constructor
  · rintro ⟨s, i, hxs, hiy, hsi⟩
    rcases hxs with rfl | ⟨a, s0, rfl, rfl, hxs⟩
    · rcases hsi with rfl | ⟨s0, i0, rfl, rfl, hsi⟩
      · rcases hiy with rfl | ⟨i0, b, rfl, rfl, hiy⟩
        · exact .inl rfl
        · exact .inr ⟨i0, b, rfl, rfl, i0, i0, .refl, hiy, .refl⟩
      · rcases hiy with rfl | ⟨i1, b, hi, rfl, hiy⟩
        · exact .inr ⟨s0, i0, rfl, rfl, s0, i0, .refl, .refl, hsi⟩
        · cases h.g_inj hi
          exact .inr ⟨s0, b, rfl, rfl, s0, i0, .refl, hiy, hsi⟩
    · rcases hsi with rfl | ⟨s1, i0, hs, rfl, hsi⟩
      · rcases hiy with rfl | ⟨i0, b, hi, rfl, hiy⟩
        · exact .inr ⟨a, s0, rfl, rfl, s0, s0, hxs, .refl, .refl⟩
        · cases h.g_inj hi
          exact .inr ⟨a, b, rfl, rfl, s0, s0, hxs, hiy, .refl⟩
      · cases h.g_inj hs
        rcases hiy with rfl | ⟨i1, b, hi, rfl, hiy⟩
        · exact .inr ⟨a, i0, rfl, rfl, s0, i0, hxs, .refl, hsi⟩
        · cases h.g_inj hi
          exact .inr ⟨a, b, rfl, rfl, s0, i0, hxs, hiy, hsi⟩
  · rintro (rfl | ⟨a, b, rfl, rfl, s, i, hxs, hiy, hsi⟩)
    · exact ⟨_, _, .inl rfl, .inl rfl, .inl rfl⟩
    · exact ⟨g s, g i, .inr ⟨a, s, rfl, rfl, hxs⟩, .inr ⟨i, b, rfl, rfl, hiy⟩, .inr ⟨s, i, rfl, rfl, hsi⟩⟩

private theorem reach_g (a b : E) : G'.BaseCause (g a) (g b) ↔ G.BaseCause a b := by
  rw [h.reach_iff, img_g h.g_inj, h.g_inj.eq_iff]
  exact ⟨fun | .inl rfl => ⟨a, a, .refl, .refl, .refl⟩ | .inr hr => hr, .inr⟩

theorem proxyCovers_g (f₀ x : E) : G'.ProxyCovers (g f₀) (g x) ↔ G.ProxyCovers f₀ x := by
  unfold Exec.ProxyCovers
  refine or_congr ?_ (and_congr (by rw [h.proxy_g]) (and_congr (h.restrictedAs_g _ _) ⟨?_, ?_⟩))
  · simp only [h.ev]
    cases G.ev f₀ with
    | own t r k y => cases y with
      | fence fn => cases fn with
        | proxy sp =>
          simp only [Event.mapL, Ev.mapL]
          refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun sp' =>
            and_congr (by simp) ((h.forall_in_g x _).trans ?_)
          cases sp' <;> simp only [h.space, h.home, h.clu, h.cluOf_g, h.ctaOf_g]
        | _ => simp [Event.mapL, Ev.mapL]
      | _ => simp [Event.mapL, Ev.mapL]
    | _ => simp [Event.mapL]
  · rintro ⟨v, hv, hr, hs⟩
    rw [h.sync_iff] at hs
    obtain ⟨⟨v₀, rfl⟩, -⟩ := img_ends hs
    rw [img_g h.g_inj] at hs
    exact ⟨v₀, (h.restrictedAs_g _ _).1 hv, (h.releases_g ..).1 hr, hs⟩
  · rintro ⟨v₀, hv, hr, hs⟩
    exact ⟨g v₀, (h.restrictedAs_g _ _).2 hv, (h.releases_g ..).2 hr, by rw [h.sync_iff, img_g h.g_inj]; exact hs⟩
theorem proxyCovers_fst {f₀ x : E'} (hp : G'.ProxyCovers f₀ x) : ∃ e, f₀ = g e := by
  rcases hp with ⟨_, _, _, _, he, -⟩ | ⟨-, ⟨_, _, _, he⟩, -⟩ <;> exact h.g_of fun l v he' => by simp [he'] at he

/-- A fence of `g e` is `e`'s. -/
theorem fence_g (e : E) (fn : Fence) {t r k} :
    G'.ev (g e) = .own t r k (.fence fn) ↔ G.ev e = .own t r k (.fence fn) := by
  rw [h.ev]
  cases G.ev e with
  | own t' r' k' y => cases y <;> simp [Event.mapL, Ev.mapL]
  | _ => simp [Event.mapL]

/-- A tensormap release between `g x` and `g f₀` is one of `G`'s events. -/
private theorem release_g (x f₀ : E) (a : Nat) :
    (∃ q t r k b, G'.ev q = .own t r k (.fence (.tmapRelease b)) ∧ b ∈ [none, some a] ∧ G'.BaseCause (g x) q ∧
      G'.BaseCause q (g f₀)) ↔
      ∃ q t r k b, G.ev q = .own t r k (.fence (.tmapRelease b)) ∧ b ∈ [none, some a] ∧ G.BaseCause x q ∧
        G.BaseCause q f₀ := by
  constructor
  · rintro ⟨q, t, r, k, b, hq, hb, hx, hf⟩
    obtain ⟨e, rfl⟩ := h.g_of (x := q) fun l v he => by simp [he] at hq
    exact ⟨e, t, r, k, b, (h.fence_g ..).1 hq, hb, (h.reach_g ..).1 hx, (h.reach_g ..).1 hf⟩
  · rintro ⟨e, t, r, k, b, hq, hb, hx, hf⟩
    exact ⟨g e, t, r, k, b, (h.fence_g ..).2 hq, hb, (h.reach_g ..).2 hx, (h.reach_g ..).2 hf⟩

theorem cross_g (f₀ x y : E) : G'.Cross (g f₀) (g x) (g y) ↔ G.Cross f₀ x y := by
  simp only [Exec.Cross, h.proxy_g, h.proxyCovers_g, h.isBulk_g, h.rep_iff, img_g h.g_inj, h.fence_g, h.operand_g,
    h.release_g, h.reach_g]

/-- A crossing's fence and its first access are `G`'s events. -/
private theorem cross_ends {f x y : E'} (hc : G'.Cross f x y) : (∃ e, f = g e) ∧ ∃ e, x = g e := by
  unfold Exec.Cross at hc
  split at hc
  · obtain ⟨-, _, _, _, _, _, hf, -, q, _, _, _, _, hq, -, hx, -⟩ := hc
    refine ⟨h.g_of fun l v he => by simp [he] at hf, ?_⟩
    rw [h.reach_iff] at hx
    rcases hx with rfl | hx
    · exact h.g_of fun l v he => by simp [he] at hq
    · exact (img_ends hx).1
  · rcases hc.2 with ⟨hp, hx⟩ | ⟨-, hr⟩
    · have hf := h.proxyCovers_fst hp
      rw [h.reach_iff] at hx
      rcases hx with rfl | hx
      exacts [⟨hf, hf⟩, ⟨hf, (img_ends hx).1⟩]
    · rw [h.rep_iff] at hr
      exact (img_ends hr).symm

theorem fenced_iff : G'.Fenced = Img g G.Fenced := by
  refine eq_img (fun x y hf => ?_) fun a b => ?_
  · obtain ⟨_, -, f, hc, hy⟩ := hf
    obtain ⟨hf, hx⟩ := h.cross_ends hc
    rw [h.reach_iff] at hy
    refine ⟨hx, ?_⟩
    rcases hy with rfl | hy
    exacts [hf, (img_ends hy).2]
  · simp only [Exec.Fenced, h.proxy_g]
    constructor
    · rintro ⟨hne, hxy, f', hc, hy⟩
      obtain ⟨⟨f₀, rfl⟩, -⟩ := h.cross_ends hc
      exact ⟨hne, (h.reach_g ..).1 hxy, f₀, (h.cross_g ..).1 hc, (h.reach_g ..).1 hy⟩
    · rintro ⟨hne, hxy, f₀, hc, hy⟩
      exact ⟨hne, (h.reach_g ..).2 hxy, g f₀, (h.cross_g ..).2 hc, (h.reach_g ..).2 hy⟩

theorem pPBase_iff : G'.ProxyPreserved = Img g G.ProxyPreserved := by
  refine eq_img (fun x y hp => ?_) fun a b => ?_
  · obtain ⟨hne, ⟨hr, -⟩ | hf⟩ := hp
    · rw [h.reach_iff] at hr
      rcases hr with rfl | hr
      exacts [absurd rfl hne, img_ends hr]
    · rw [h.fenced_iff] at hf
      exact img_ends hf
  · simp only [Exec.ProxyPreserved, h.g_inj.ne_iff, h.reach_g, h.proxy_g, h.ctaOf_g, h.fenced_iff, img_g h.g_inj]
theorem initSignal_iff : G'.MbarInitSignal = Img g G.MbarInitSignal := by
  refine eq_img (fun x s hi => ?_) fun a b => ?_
  · obtain ⟨hx, hs, -⟩ := hi
    exact ⟨h.g_of fun l v he => by simp [Exec.IsMbarInit, he] at hx,
      h.g_of fun l v he => by simp [Exec.obj, Exec.acc?, he] at hs⟩
  · simp only [Exec.MbarInitSignal, h.isFresh_g, h.obj_g, h.sameFp_g, h.unitOf_ex, h.reach_g]
theorem cause_iff : G'.Cause = Img g G.Cause := by
  refine eq_img (fun x y hc => ?_) fun a b => ?_
  · rcases hc with hp | ⟨z, ho, hp⟩ | hi
    · rw [h.pPBase_iff] at hp; exact img_ends hp
    · rw [h.obs_iff] at ho; rw [h.pPBase_iff] at hp; exact ⟨(img_ends ho).1, (img_ends hp).2⟩
    · rw [h.initSignal_iff] at hi; exact img_ends hi
  · simp only [Exec.Cause, h.pPBase_iff, h.obs_iff, h.initSignal_iff, img_g h.g_inj, ex_img_right h.g_inj]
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
theorem dep_iff : G'.Dep = Img g G.Dep := by
  refine eq_img (fun x y hd => ?_) fun a b => ?_
  · rcases hd with ⟨i, fp, hy⟩ | ⟨hx, _, _, _, _, _, _, _, -, hy⟩ | ⟨⟨i, hx, hy⟩, -⟩ | ⟨_, hr⟩
    · obtain ⟨b, rfl⟩ : ∃ b, y = g b := h.g_of fun l v he => by simp [he] at hy
      rw [h.ev] at hy
      refine ⟨?_, b, rfl⟩
      cases hb : G.ev b with
      | unit i0 s =>
        rw [hb] at hy
        obtain ⟨fp0, op⟩ := s
        cases op <;> simp only [Event.mapL, Op.mapR, Event.unit.injEq, Access.mk.injEq, reduceCtorEq, and_false] at hy
        obtain ⟨-, -, hc⟩ := hy
        cases hc
        exact ⟨_, rfl⟩
      | _ => rw [hb] at hy; simp [Event.mapL] at hy
    · exact ⟨h.g_of fun l v he => by simp [Exec.Reads, Exec.acc?, he] at hx,
        h.g_of fun l v he => by simp [he] at hy⟩
    · exact ⟨h.g_of fun l v he => by simp [Exec.issueOf, he] at hx,
        h.g_of fun l v he => by simp [Exec.issueOf, he] at hy⟩
    · exact h.rf_ends hr
  · simp only [Exec.Dep, h.ev, h.reads_g, h.rf_ex, h.sameUnit_g, h.writes_g, h.operand_g]
    cases G.ev b with
    | unit i0 s =>
      obtain ⟨fp0, op⟩ := s
      refine or_congr ?_ (or_congr_left (and_congr_right fun _ => ?_))
      · cases op <;> simp [Event.mapL, Op.mapR, h.g_inj.eq_iff]
      · constructor
        · rintro ⟨i, d, s, t, fp, w, n, hi, he⟩
          obtain ⟨j, rfl, hi'⟩ := (h.issued_g ..).1 hi
          simp only [Event.mapL, Event.unit.injEq, Access.mk.injEq] at he
          obtain ⟨hj, -, ho⟩ := he
          cases h.g_inj hj
          cases op <;> simp [Op.mapR] at ho
          obtain ⟨rfl, rfl⟩ := ho
          exact ⟨i0, d, s, t, fp0, _, _, hi', rfl⟩
        · rintro ⟨i, d, s, t, fp, w, n, hi, he⟩
          simp only [Event.unit.injEq, Access.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          exact ⟨g i0, d, s, t, fp0.map f, w, n, (h.issued_g ..).2 ⟨i0, rfl, hi⟩, rfl⟩
    | _ => simp [Event.mapL]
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
