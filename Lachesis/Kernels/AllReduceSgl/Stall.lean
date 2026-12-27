import Kernels.AllReduceSgl.Final
import Kernels.AllReduceSgl.Safe
import Proofs.Kit.Answer

/-! # The program does not hang

Suppose it does. Launches come in groups of eight, one of each rank: a call's copies in, its sums, its copies out. Take the first group with a launch that has not ended (`ended`): nothing keeps its threads back (`free`), so each has ended or waits. Of these waits take the one of least label and stage. Then every thread of the group has done all of its script before that (`Fate.before`), so all have come for whom the wait is: a warp to its meeting, a block to its barrier, the eight ranks to the word (`last_value`). -/

namespace Lachesis.AllReduceSgl
open Front Flow Exec

/-- A run that hangs: `D` is done, `R` are the blocks that have begun. -/
structure Halt (S : Launches) extends Host S where
  runs : S.Thread → List Rec
  E : Type
  X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E
  D : E → Prop
  R : Nat × Nat → Prop
  G : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) {e // D e}
  hi : S.prog.Runs runs
  hx : S.prog.Executes runs X
  hang : X.HangAt D R
  hp : X.RestrictsTo D G
  ok : G.Admitted
  blocked : ∀ b, X.WaitsAt D b → R (X.cluOf b) → X.Blocked D G b
  clean : ∀ e t r k, D e → X.ev e ≠ .own t r k .fail
  stop : ∀ t, ∃ z, Run (S.prog.env t) (S.prog.env t).start (runs t) z ∧ ((∀ e, X.thOf e = some t → D e) →
    (∀ r y, ¬Valid (S.prog.env t) z r y) ∨ ∃ e t' q r, D e ∧ X.ev e = .own t' q 0 (.issue (.tryCancel r)) ∧ S.prog.answer r = some (some (S.prog.clu (S.prog.cta t))))

namespace Halt
open Host (base isSum Takes Arrives wordOf)
open Classical
open Hist (Arr Tk Lk Pass index)
variable {S : Launches} (q : Halt S) {t u : S.Thread} {a b k n m : Nat} {x y : Ev (Option Nat × Loc)} {e : q.E}

/-- What is done. -/
noncomputable abbrev h : Hist S := Hist.done q.toHost q.hi q.hx q.hang q.hp q.ok

theorem own_of (he : q.X.ev e = .own t (t, n) k x) : ∃ r, (q.runs t)[n]? = some r ∧ ∃ st, r.own[k]? = some st ∧ x ∈ st := by
  obtain ⟨_, _, _, hn, _⟩ := q.hx.upTo
  obtain ⟨i, j, eq, -, ho⟩ := Prog.own_name hn he
  cases eq
  obtain ⟨r, hr, st, hs, hj⟩ := by simpa only [ownAt, Option.bind_eq_some_iff] using ho
  exact ⟨r, hr, st, hs, List.mem_of_getElem? hj⟩

theorem name_of (he : q.X.ev e = .own t (u, n) k x) : u = t := by
  obtain ⟨_, _, _, hn, _⟩ := q.hx.upTo
  obtain ⟨i, j, eq, -⟩ := Prog.own_name hn he
  cases eq; rfl

theorem launchOf (t : S.Thread) : q.X.launchOf t = t.1.val := by
  obtain ⟨_, _, _, _, _, hc, hl, _⟩ := q.hx.upTo
  unfold Exec.launchOf; rw [hc, hl]; rfl

/-- Thread `t` waits at `b`, in stage `k` of its action `a`. -/
structure Waits (t : S.Thread) (a k : Nat) (b : q.E) (y : Ev (Option Nat × Loc)) : Prop where
  at_ : q.X.WaitsAt q.D b
  ev : q.X.ev b = .own t (t, q.h.pos t a) k y
  act : ∃ r, (a, r) ∈ q.h.acts t ∧ ∃ st, r.own[k]? = some st ∧ y ∈ st

/-- A wait is at an action of the script. -/
theorem waits {b : q.E} (w : q.X.WaitsAt q.D b) (ht : q.X.thOf b = some t) : ∃ a k y, q.Waits t a k b y := by
  obtain ⟨t', ⟨u, i⟩, k, y, hb⟩ := blocks_thread w.2.1
  obtain rfl : t = t' := Eq.symm <| by simpa [Exec.thOf, hb] using ht
  have eq := q.name_of hb; subst u
  obtain ⟨r, hr, st, hs, hj⟩ := q.own_of hb
  rcases (q.h.prefix_ t).cover i r hr (by rintro rfl; simp at hs) with ⟨p, hp, rfl, rfl⟩ | ⟨j, z, hj', hz, m, p, w', off, v, hq, -, rfl, ne⟩
  · exact ⟨p.1, k, y, w, hb, _, hp, st, hs, hj⟩
  · exfalso
    change (q.runs t)[j]? = _ at hz
    have at0 : ownAt q.runs t j 0 0 = some (.acc ⟨par t.1 p.name w' off, .read .weak .ret v⟩) := by rw [ownAt, hz]; rfl
    rcases Nat.lt_or_eq_of_le hj' with lt | rfl
    · obtain ⟨a, ha⟩ := q.hx.own_event at0
      obtain ⟨_, _, _, _, ro, _⟩ := q.hx.upTo
      have da := w.2.2 _ (Prog.po_own ro ha hb (.inl lt))
      exact ne (q.h.param_load hq (q.hp.own (x := ⟨a, da⟩) ha))
    · rw [hr] at hz; cases hz
      rcases k with _ | k <;> simp [arg, one] at hs
      subst hs; obtain rfl := List.mem_singleton.1 hj
      have := w.2.1; simp [blocks, acc?, hb, Op.blocks] at this

variable {q}

/-- All before a wait is done. -/
theorem Waits.before {b : q.E} {a' k' : Nat} {r : Rec} {st} (w : q.Waits t a k b y) (lt : a' < a ∨ a' = a ∧ k' < k) (m : (a', r) ∈ q.h.script t (q.h.o t)) (hs : r.own[k']? = some st) (hx : x ∈ st) : ∃ e, q.h.At e t a' k' x := by
  obtain ⟨r', m', -⟩ := w.act
  have m : (a', r) ∈ q.h.acts t := by
    rcases lt with lt | ⟨rfl, lt⟩
    · exact Hist.acts_down m' lt m
    · rw [Hist.unique m (Hist.script_of m')]; exact m'
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
  obtain ⟨e, he⟩ := q.hx.own_event (t := t) (i := q.h.pos t a') (k := k') (j := j) (x := x) (by rw [ownAt, show (q.runs t)[q.h.pos t a']? = some r from (q.h.prefix_ t).record _ m, Option.bind_some, hs]; exact hj)
  obtain ⟨_, _, _, _, ro, _⟩ := q.hx.upTo
  have de := w.at_.2.2 _ (Prog.po_own ro he w.ev (by
    rcases lt with lt | ⟨rfl, lt⟩
    · exact .inl ((q.h.prefix_ t).inc _ m _ m' lt)
    · exact .inr ⟨rfl, lt⟩))
  exact ⟨⟨e, de⟩, q.hp.own (x := ⟨e, de⟩) he, _, m, st, hs, hx⟩

variable (q)

theorem ended_h (en : q.X.Ended q.D t) : q.h.X.Ended (fun _ => True) t := by
  obtain ⟨e, de, ⟨_, _, he⟩ | ⟨_, _, _, _, he, _⟩⟩ := en
  · exact ⟨⟨e, de⟩, trivial, .inl ⟨_, _, q.hp.own (x := ⟨e, de⟩) he⟩⟩
  · exact (Hist.no_request (h := q.h) (e := ⟨e, de⟩) (q.hp.own (x := ⟨e, de⟩) he)).elim

/-- A thread has ended, or waits at a label and stage no less than `a`, `k`. -/
def Fate (t : S.Thread) (a k : Nat) : Prop := q.X.Ended q.D t ∨ ∃ b a' k' y, q.Waits t a' k' b y ∧ (a < a' ∨ a = a' ∧ k ≤ k')

variable {q}

theorem Fate.before {a' k' : Nat} {r : Rec} {st} (f : q.Fate t a k) (lt : a' < a ∨ a' = a ∧ k' < k) (m : (a', r) ∈ q.h.script t (q.h.o t)) (hs : r.own[k']? = some st) (hx : x ∈ st) : ∃ e, q.h.At e t a' k' x := by
  rcases f with en | ⟨b, a2, k2, y, w, le⟩
  · exact Hist.ended (q.ended_h en) m hs hx
  · exact w.before (by omega) m hs hx

variable (q)

/-- A thread with nothing left to do has ended. -/
theorem over (own : ∀ e, q.X.IsThread e → q.X.thOf e = some t → q.D e) : q.X.Ended q.D t := by
  have there {i k j : Nat} {x} (ho : ownAt q.runs t i k j = some x) : ∃ e, q.D e ∧ q.X.ev e = .own t (t, i) k x := by
    obtain ⟨e, he⟩ := q.hx.own_event ho
    exact ⟨e, own e ⟨_, _, _, _, he⟩ (by simp [Exec.thOf, he]), he⟩
  have loads {j : Nat} {r} (hz : (q.runs t)[j]? = some r) : ¬Refused t r := by
    rintro ⟨m, p, w', off, v, hq, -, rfl, ne⟩
    obtain ⟨e, de, he⟩ := there (i := j) (k := 0) (j := 0) (x := .acc ⟨par t.1 p.name w' off, .read .weak .ret v⟩) (by rw [ownAt, hz]; rfl)
    exact ne (q.h.param_load hq (q.hp.own (x := ⟨e, de⟩) he))
  have all : ∀ e, q.X.thOf e = some t → q.D e := fun e ht => by
    cases he : q.X.ev e with
    | init => simp [Exec.thOf, he] at ht
    | own => exact own e ⟨_, _, _, _, he⟩ ht
    | unit i b =>
      exfalso
      obtain ⟨name, _, _, hn, _⟩ := q.hx.upTo
      obtain ⟨u, n, _, j, r, b0, -, hr, hb, hi, -⟩ := Prog.unit_name hn he
      have hx := hn i
      rw [hi] at hx
      simp only [Prog.evAt] at hx
      obtain ⟨x, ho, -⟩ := Option.map_eq_some_iff.1 hx
      have ev := Prog.ev_own hn hi ho
      obtain rfl : u = t := by simpa [Exec.thOf, he, ev] using ht
      rcases (q.h.prefix_ u).cover n r hr (by rintro rfl; simp at hb) with ⟨p, hp, rfl, -⟩ | ⟨j, z, -, hz, bad⟩
      · rw [Hist.script_unit q.toHost (Hist.script_of (h := q.h) hp)] at hb; simp at hb
      · exact loads hz bad
  obtain ⟨z, run, last⟩ := q.stop t
  have last := (last all).resolve_right fun ⟨e, _, _, _, de, he, _⟩ => Hist.no_request (h := q.h) (e := ⟨e, de⟩) (q.hp.own (x := ⟨e, de⟩) he)
  obtain ⟨P⟩ := (Script.trace (q.h.follows t) (q.h.script_inc t) run.issues).2
  have failed : ∀ p ∈ P.acts, ¬Fails p.2 := fun p hp hf => by
    obtain ⟨e, de, he⟩ := there (i := P.pos p.1) (k := 1) (j := 0) (x := .fail) (by rw [ownAt, P.record p hp, Option.bind_some, hf]; rfl)
    exact q.clean _ _ _ _ de he
  rcases P.stop with ⟨j, _, hz, bad⟩ | ⟨r, y, v⟩ | ⟨-, eq | ⟨p, hp, hf⟩⟩
  · exact (loads hz bad).elim
  · exact (last _ _ v).elim
  · have m : (Host.stop t, one .exit) ∈ P.acts := eq ▸ Hist.stop_mem (h := q.h) P.o
    obtain ⟨e, de, he⟩ := there (i := P.pos (Host.stop t)) (k := 0) (j := 0) (x := .exit) (by rw [ownAt, P.record _ m]; rfl)
    exact ⟨e, de, .inl ⟨_, _, he⟩⟩
  · exact (failed p hp hf).elim

/-- Which launches a launch waits for: the earlier ones of its rank. -/
theorem order (p : q.X.Prereq u t ∨ q.X.InFlight u t) : u.1.val < t.1.val ∧ u.1.val % 8 = t.1.val % 8 := by
  unfold Prereq InFlight at p
  rw [launchOf, launchOf] at p
  change u.1.val ∈ (S.launches[t.1.val]?).elim [] (·.prereqs) ∨ u.1.val ∈ (S.launches[t.1.val]?).elim [] (·.inFlight) at p
  rw [List.getElem?_eq_getElem t.1.isLt] at p
  exact ((q.launch t.1).1.order u.1).1 p

theorem order' (lt : u.1.val < t.1.val) (same : u.1.val % 8 = t.1.val % 8) : q.X.Prereq u t ∨ q.X.InFlight u t := by
  unfold Prereq InFlight
  rw [launchOf, launchOf]
  change u.1.val ∈ (S.launches[t.1.val]?).elim [] (·.prereqs) ∨ u.1.val ∈ (S.launches[t.1.val]?).elim [] (·.inFlight)
  rw [List.getElem?_eq_getElem t.1.isLt]
  exact ((q.launch t.1).1.order u.1).2 ⟨lt, same⟩

theorem ran {g : q.E} (dg : q.D g) (hg : q.X.IsThread g) (hc : q.X.ctaOf g = q.X.cta t) : q.R (q.X.clu (q.X.cta t)) := by
  have := q.hang.2.1.1.1 g hg dg
  unfold Exec.cluOf at this; rwa [hc] at this

theorem ran_ended (en : q.X.Ended q.D t) : q.R (q.X.clu (q.X.cta t)) := by
  obtain ⟨e, de, ⟨_, _, he⟩ | ⟨_, _, _, _, he, _⟩⟩ := en
  · exact q.ran de ⟨_, _, _, _, he⟩ (ctaOf_own he)
  · exact (Hist.no_request (h := q.h) (e := ⟨e, de⟩) (q.hp.own (x := ⟨e, de⟩) he)).elim

/-- **Nothing keeps back a thread of the first group that has not ended.** -/
theorem free (prev : ∀ u : S.Thread, u.1.val / 8 < t.1.val / 8 → q.X.Ended q.D u) (ht : q.X.thOf e = some t) : ¬q.X.KeptBack q.D q.R e := by
  have old {u : S.Thread} (p : q.X.Prereq u t ∨ q.X.InFlight u t) : q.X.Ended q.D u := by
    have := q.order p; exact prev u (by omega)
  rintro ⟨t', ht', back⟩
  obtain rfl : t = t' := Option.some.inj (ht.symm.trans ht')
  rcases back with ⟨_, w, u, ⟨v, hv, hw⟩, hu, hwe⟩ | ⟨no, ⟨u, dep, hu⟩ | ⟨u, held, hu, ne, dev⟩⟩
  · have hw' : q.X.thOf w = some t := by
      rcases hwe with rfl | ⟨_, _, _, _, _, _, _, a, c, _⟩
      · exact ht
      · simpa [Exec.thOf, a, c] using ht
    obtain rfl : v = t := Option.some.inj (hv.symm.trans hw')
    exact hu (old (hw.imp And.right And.right))
  · exact hu (old dep)
  · rw [launchOf, launchOf] at ne dev
    rw [q.h.device, q.h.device] at dev
    rcases Nat.lt_or_gt_of_ne ne with lt | lt
    · exact hu (prev u (by omega))
    · refine no ?_
      have H := q.hang.2.1.1.2 t u held
      rcases q.order' lt dev.symm with p | p
      · exact q.ran_ended (H.1 p)
      · rcases H.2 p with ⟨g, dg, ⟨_, _, _, hg⟩, hc⟩ | ⟨en, -⟩
        · exact q.ran dg ⟨_, _, _, _, hg⟩ hc
        · exact q.ran_ended en

/-- **So each has ended or waits.** -/
theorem fate (prev : ∀ u : S.Thread, u.1.val / 8 < t.1.val / 8 → q.X.Ended q.D u) : q.X.Ended q.D t ∨ ∃ b a k y, q.Waits t a k b y ∧ q.R (q.X.cluOf b) := by
  refine or_iff_not_imp_left.2 fun no => ?_
  have no := mt q.over no
  push Not at no
  obtain ⟨e, it, ht, nd⟩ := no
  obtain ⟨r, b, wb, hbe⟩ := ((q.hang.2.1.2 e it).1 nd).resolve_right (q.free prev ht)
  have hb : q.X.thOf b = some t := by
    rcases hbe with rfl | ⟨_, _, _, _, _, _, _, a, c, _⟩
    · exact ht
    · simpa [Exec.thOf, a, c] using ht
  obtain ⟨a, k, y, w⟩ := q.waits wb hb
  refine ⟨b, a, k, y, w, ?_⟩
  obtain ⟨v, _, _, _, he⟩ := it
  obtain rfl : v = t := by simpa [Exec.thOf, he] using ht
  unfold Exec.cluOf at r ⊢
  rwa [ctaOf_own w.ev, ← ctaOf_own he]

/-! ## What a thread can wait for -/

/-- A wait of a warp for its threads, of a block for its own, or of a rank for all eight. -/
inductive Kind (h : Hist S) (t : S.Thread) : Nat → Nat → Ev (Option Nat × Loc) → Prop
  | warp {m : Nat} {v : Val} : m < 2 → isSum t → Kind h t (gate m) 1 (.acc ⟨[(some t.1.val, .meet t.2.1.val (t.2.2.val / 32) full m)], .read .weak (.wait (.reached 32)) v⟩)
  | block {m : Nat} : m < 2 → isSum t → Kind h t (gate m) 3 (h.waiting t m)
  | ranks {j : Nat} {v : Val} : j < 2 → Takes t → ¬ready (h.o t (base j + 2)) → Kind h t (base j + 3) 1 (.acc ⟨wordOf t, .read (.strong .acquire .sys) (.wait owed) v⟩)

variable {q}

theorem Waits.kind {b : q.E} (w : q.Waits t a k b y) : Kind q.h t a k y := by
  obtain ⟨r, m', st, hs, hx⟩ := w.act
  have m' := Hist.script_of m'
  have hs' := List.mem_of_getElem? hs
  have bl := w.at_.2.1
  have ev := w.ev
  have go : ∀ {pc m : Nat}, m < 2 → isSum t → (bar (S.prog.env t) pc m (q.h.o t (gate m))).own[k]? = some st → Kind q.h t (gate m) k y := fun {pc m} hm s hs => by
    have mt : (S.prog.env t).meet full = fun n => (some t.1.val, .meet t.2.1.val (t.2.2.val / 32) full n) := funext fun n => TopkMask.History.meet _ _ _
    unfold bar at hs
    split at hs <;> rcases k with _ | _ | _ | _ | k <;> simp [met, unmet, syncEvs, meetEv, barEvs] at hs <;> subst st <;> simp at hx <;> (try casesm* _ ∨ _) <;> subst y <;> simp [blocks, acc?, ev, Op.blocks] at bl
    · rw [mt, q.h.peers t]; exact .warp hm s
    · have := Kind.block (h := q.h) hm s
      rwa [Hist.waiting, ← Hist.barrier_eq] at this
  cases q.toHost.line t m' with
  | bar0 s => exact go (m := 0) (by decide) s hs
  | bar1 s => exact go (m := 1) (by decide) s hs
  | look hj T nr =>
    rcases k with _ | _ | k <;> simp [look] at hs <;> subst st <;> simp at hx <;> subst y
    · simp [blocks, acc?, ev, Op.blocks] at bl
    · exact .ranks hj T nr
  | gather | scatter | fetch | put =>
    obtain rfl := List.mem_singleton.1 hs'
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
    simp [blocks, acc?, ev, Op.blocks] at bl
  | _ => simp [arg, one, letGo, arrive, take, add] at hs' <;> subst st <;> simp at hx <;> subst y <;> simp [blocks, acc?, ev, Op.blocks] at bl

/-- A thread that has come to a block's meeting and is not before its first wait has met. -/
theorem Fate.met {m : Nat} (f : q.Fate t (gate m) k) (hk : 1 ≤ k) (hm : m < 2) (s : isSum t) : q.h.Met t m := by
  obtain ⟨pc, hb⟩ := Hist.gate_mem (h := q.h) s hm (q.h.o t)
  refine ⟨pc, ?_⟩
  by_cases ag : agrees pc (q.h.o t (gate m)) = true
  · unfold bar at hb; rwa [ite_eq_left ag] at hb
  exfalso
  unfold bar at hb; rw [ite_eq_right ag] at hb
  have no : ¬∃ e, q.h.At e t (gate m) 1 .fail := fun ⟨e, he⟩ => q.clean e.1 _ _ _ e.2 (q.hp.own_iff.1 he.ev)
  rcases f with en | ⟨b, a2, k2, y, w, lt | ⟨rfl, le⟩⟩
  · exact no (Hist.ended (q.ended_h en) hb (k := 1) rfl (.head _))
  · exact no (w.before (.inl lt) hb (k' := 1) rfl (.head _))
  · obtain ⟨r, m', st, hs, hx⟩ := w.act
    obtain rfl := Hist.unique (Hist.script_of m') hb
    have bl := w.at_.2.1
    rcases k2 with _ | _ | k2
    · omega
    · simp [unmet] at hs; subst st; simp at hx; subst y; simp [blocks, acc?, w.ev] at bl
    · simp [unmet] at hs

/-- **A warp's wait has its answer.** -/
theorem warp_free {b : q.E} {m : Nat} {v : Val} (hm : m < 2) (s : isSum t) (w : q.Waits t (gate m) 1 b (.acc ⟨[(some t.1.val, .meet t.2.1.val (t.2.2.val / 32) full m)], .read .weak (.wait (.reached 32)) v⟩))
    (f : ∀ u : S.Thread, u.1 = t.1 → q.Fate u (gate m) 1) : ¬q.X.Blocked q.D q.G b := by
  let l : Option Nat × Loc := (some t.1.val, .meet t.2.1.val (t.2.2.val / 32) full m)
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).Lone l := by unfold l; infer_instance
  have hc : q.X.Counted l := MegaMoeEightGpus.Crew.meet_counted (K := ⟨S, t.1⟩) q.hi.issued.1 q.hx.upTo _ _ _ _
  have fin : {a | q.X.Arrival l a}.Finite := Exec.Counted.finite q.hx.upTo l
  let A := fin.toFinset.filter q.D
  have hA : ∀ a, a ∈ A ↔ q.X.Arrival l a ∧ q.D a := by simp [A]
  have each (j : Fin 32) : ∃ a, ∃ u : S.Thread, ∃ r k s y, u.2.2.val % 32 = j.val ∧ q.D a ∧ q.X.ev a = .own u r k (.acc ⟨[l], .rmw s .rendezvousArrive none y⟩) := by
    have tl := q.tid_lt t; rw [Host.threads, show (if t.1.val % 24 / 8 = 1 then 512 else 128) = 512 from ite_eq_left s] at tl
    obtain ⟨u, h1, h2, h3⟩ := q.thread t.1 (c := t.2.1.val) (u := 32 * (t.2.2.val / 32) + j.val) (q.cta_lt t) (by rw [Host.threads, show (if t.1.val % 24 / 8 = 1 then 512 else 128) = 512 from ite_eq_left s]; omega)
    obtain ⟨pc, mt⟩ := (f u h1).met le_rfl hm (by unfold Host.isSum; rw [h1]; exact s)
    obtain ⟨e, he⟩ := (f u h1).before (.inr ⟨rfl, Nat.zero_lt_one⟩) mt (k' := 0) rfl (.tail _ (.head _))
    refine ⟨e.1, u, (u, q.h.pos u (gate m)), 0, .weak, (q.h.o u (gate m)).1.own 0, by omega, e.2, (q.hp.own_iff.1 he.ev).trans ?_⟩
    have loc : (S.prog.env u).meet full m = l := by
      rw [TopkMask.History.meet]
      exact Prod.ext (congrArg (fun κ : Fin S.launches.length => some κ.val) h1) (by simp only [h2, h3]; congr 1; omega)
    rw [← loc]; rfl
  choose a u r k s' y' hu hd he using each
  have inj : Function.Injective a := fun i j e => Fin.ext (by
    have := he i; rw [e, he j] at this
    rw [← hu i, ← hu j, (Event.own.inj this).1])
  have le := Finset.card_le_card (s := Finset.univ.image a) (t := A) fun x hx => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact (hA _).2 ⟨⟨_, _, _, _, _, he j⟩, hd j⟩
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin] at le
  obtain ⟨z0, hz0⟩ := MegaMoeEightGpus.inits_of q.hx l
  have i0 : q.X.IsInit z0 := ⟨_, _, hz0⟩
  obtain ⟨⟨z, hz, hl, last⟩, hv⟩ := hc.last q.hp q.ok i0 (by simp [In, Exec.fp, hz0]) (q.hang.1 _ i0) hA
  refine AnswersLast.not_blocked ⟨.arrived A.card, rfl, ⟨z, l, by rw [In, fp_own w.ev]; exact lone.mem.2 (.head _), hz, hl, last⟩, ?_, by simp [acc?, w.ev, Op.withVal, Op.answers, Cond.eval, le]⟩
  intro z' l' hbl h1 h2 h3
  obtain rfl : l' = l := (List.mem_singleton.1 (by rwa [In, fp_own w.ev] at hbl)).trans lone.byte
  exact hv z' h1 h2 h3

/-- **A block's wait has its answer.** -/
theorem block_free {b : q.E} {m : Nat} (hm : m < 2) (s : isSum t) (w : q.Waits t (gate m) 3 b (q.h.waiting t m)) (f : ∀ u : S.Thread, u.1 = t.1 → q.Fate u (gate m) 3) : ¬q.X.Blocked q.D q.G b := by
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).Lone (Hist.barrier t) := by unfold Hist.barrier; infer_instance
  have B : q.G.BarWord (Hist.barrier t) (t.1.val, t.2.1.val) 0 512 (fun _ => 1) q.h.turn := Hist.barWord (h := q.h) s
  have come {u : S.Thread} (bl : Hist.Block t u) : ∃ e : q.h.E, q.h.At e u (gate m) 2 (q.h.arrival u m) := by
    obtain ⟨r, m1, o2, -⟩ := Hist.met_own ((f u bl.2.1).met (by decide) hm bl.isSum)
    exact (f u bl.2.1).before (.inr ⟨rfl, by decide⟩) m1 o2 (.head _)
  obtain ⟨a0, h0⟩ := come (u := t) ⟨s, rfl, rfl⟩
  have ph := B.phase q.ok (Hist.arrives_of h0 ⟨s, rfl, rfl⟩)
  rw [h0.turn hm, show q.G.rv a0 = (q.h.o t (gate m)).1.own 2 by have : q.G.ev a0 = _ := h0.ev; simp [rv, acc?, this, Hist.arrival, Op.rv?]] at ph
  refine (past_phase q.ok B ?_ (p := m) ⟨_, _, _, by rw [w.ev, Hist.waiting, ph]⟩ (Hist.cta (h := q.h) t) ?_).not_blocked
  · obtain ⟨z0, hz0⟩ := MegaMoeEightGpus.inits_of q.hx (Hist.barrier t)
    have i0 : q.X.IsInit z0 := ⟨_, _, hz0⟩
    exact ⟨⟨z0, q.hang.1 _ i0⟩, (q.hp.IsInit _).2 i0, (q.hp.In _ _).2 (by simp [In, Exec.fp, hz0])⟩
  · intro u hu
    have hu : q.h.X.cta u = _ := hu
    rw [Hist.cta] at hu
    obtain ⟨u1, u2⟩ := Prod.mk.inj hu
    have bl : Hist.Block t u := ⟨s, Fin.ext u1, u2⟩
    obtain ⟨e, he⟩ := come bl
    exact ⟨e, Hist.arrives_of he bl, he.turn hm⟩

theorem owed_none {v : Nat} (hv : v < 2 ^ 31) : owed.eval (.num v) = some true := by
  have c : ¬toInt 32 v < toInt 32 0 := by rw [Hist.sign _ (by omega), Hist.sign _ (by decide)]; simp; omega
  unfold owed
  rw [Cond.eval_cmp, show Cmp.on .lt 32 true v 0 = false from decide_eq_false c]; rfl

/-- **A rank's wait has its answer.** -/
theorem ranks_free {b : q.E} {j : Nat} {v : Val} (hj : j < 2) (T : Takes t) (nr : ¬ready (q.h.o t (base j + 2))) (w : q.Waits t (base j + 3) 1 b (.acc ⟨wordOf t, .read (.strong .acquire .sys) (.wait owed) v⟩))
    (prev : ∀ u : S.Thread, u.1.val / 8 < t.1.val / 8 → q.X.Ended q.D u) (f : ∀ u : S.Thread, u.1.val / 8 = t.1.val / 8 → q.Fate u (base j + 3) 1) : ¬q.X.Blocked q.D q.G b := by
  have hc := Hist.block_lt q.h T.1
  have np0 : ∀ {j i : Nat}, j < 2 → base j + (i + 1) ∉ [2, 3, 4, 20, far + 20] ∨ 5 ≤ i := fun {j i} hj => by unfold Host.base; split <;> simp [far] <;> omega
  -- the take is done, and no pass
  obtain ⟨T0, htk⟩ := w.before (.inl (by omega)) (Host.Line.mem _ _ (.take hj T) ((np0 (i := 1) hj).resolve_right (by decide))) (k' := 0) rfl (List.mem_singleton_self _)
  have tk : q.h.Tk t j T0 := ⟨hj, T, htk⟩
  have np : ∀ p, ¬q.h.Pass t j p := by
    rintro p (⟨r, -⟩ | ⟨-, -, v', hp⟩)
    · exact nr r
    obtain ⟨name, inj, _, hn, _⟩ := q.hx.upTo
    obtain ⟨i, l, e1, n1, o1⟩ := Prog.own_name hn (q.hp.own_iff.1 hp.ev)
    obtain ⟨i', l', e2, n2, o2⟩ := Prog.own_name hn w.ev
    cases e1; cases e2
    obtain ⟨r, m, -⟩ := w.act
    have m0 := Hist.script_of m
    obtain rfl := Hist.unique m0 (Host.Line.mem _ _ (.look hj T nr) ((np0 (i := 2) hj).resolve_right (by decide)))
    have rec_ : (q.runs t)[q.h.pos t (base j + 3)]? = _ := (q.h.prefix_ t).record _ m
    simp only [ownAt, rec_, Option.bind_some, look, List.getElem?_cons_succ, List.getElem?_cons_zero] at o1 o2
    obtain rfl : l = 0 := by have := (List.getElem?_eq_some_iff.1 o1).1; simpa using this
    obtain rfl : l' = 0 := by have := (List.getElem?_eq_some_iff.1 o2).1; simpa using this
    exact w.at_.1 (inj (n1.trans n2.symm) ▸ p.2)
  -- all have come
  have all : ∀ i ≤ index t j, ∀ r < 8, ∃ u n a, q.h.Arr u n a ∧ u.1.val % 8 = r ∧ Hist.On u (t.1.val % 8) t.2.1 ∧ index u n = i := fun i hi r hr => by
    have s := T.1; unfold Host.isSum at s
    have len := q.hc.calls.2
    have tl := t.1.isLt
    unfold index at hi
    obtain ⟨u, h1, A, h2, on, ix⟩ := q.h.sum_thread (i := i) (r := r) (c := t.2.1) (v := t.1.val % 8) hr hc (by omega) (by omega)
    have line := Host.Line.mem q.toHost u (o := q.h.o u) (.arrive (Nat.mod_lt i (by decide : 0 < 2)) A) ((np0 (i := 0) (Nat.mod_lt i (by decide))).resolve_right (by decide))
    refine ⟨u, i % 2, ?_⟩
    suffices ∃ e, q.h.At e u (base (i % 2) + 1) 0 (.acc ⟨wordOf u, .rmw (.strong (.relaxed, .release) .sys) (.atom (.alu (.add 32)) [1] 4) none ((q.h.o u (base (i % 2) + 1)).1.own 0)⟩) from let ⟨e, he⟩ := this; ⟨e, ⟨Nat.mod_lt _ (by decide), A, _, he⟩, h2, on, ix⟩
    by_cases old : u.1.val / 8 < t.1.val / 8
    · exact Hist.ended (q.ended_h (prev u old)) line (k := 0) rfl (List.mem_singleton_self _)
    · refine (f u (by omega)).before (.inl ?_) line (k' := 0) rfl (List.mem_singleton_self _)
      rcases (by omega : i % 2 = j ∨ i % 2 = 0 ∧ j = 1) with e | ⟨e, rfl⟩ <;> rw [e]
      · omega
      · exact Hist.base_lt 1 3 (by decide)
  -- the last write
  obtain ⟨z0, hz0⟩ := MegaMoeEightGpus.inits_of q.hx (none, .heap (8 + t.1.val % 8) (128 * t.2.1.val + 4 + 0))
  have i0 : q.X.IsInit z0 := ⟨_, _, hz0⟩
  obtain ⟨z, zs, last⟩ := Hist.last_step (h := q.h) (z0 := ⟨z0, q.hang.1 _ i0⟩) (by omega) tk.step ((q.hp.IsInit _).2 i0) ((q.hp.In _ _).2 (by simp [In, Exec.fp, hz0]))
  obtain ⟨n, hn, val⟩ := Hist.last_value tk np hc all zs last
  have fb : q.X.fp b = cell (t.1.val % 8) t.2.1 := by
    rw [fp_own w.ev]; simp only [Ev.fp, wordOf, word]
    rw [Hist.map_mem, (Hist.memory_work q.toHost t.1 _ T.arrives.2).2.1, T.2]; rfl
  rintro ⟨_, v', ret, fail⟩
  rw [fb] at ret
  have eq : v' = .num n := by
    refine last_num (G := q.G) (w := z) zs.fp val (fun l hl => by
      have : q.G.space l = _ := Hist.cell_space (h := q.h) hl
      rw [this]; rfl) (by simp [cell, bytes]; omega) (fun l hl => ⟨by rw [In, fb]; exact hl, zs.writes, zs.in_ hl, fun w' hw hin => last w' hw l hl hin⟩) ?_ ret
    rintro u l ⟨hl, uw, ul, ulast⟩
    rw [In, fb] at hl
    by_contra ne
    exact (q.ok.wf.co_total _ _ uw zs.writes ⟨l, ul, zs.in_ hl⟩ ne).elim (ulast z zs.writes (zs.in_ hl)) (last u uw l hl ul)
  rw [eq, acc?, w.ev] at fail
  change some (owed.eval (.num n) == some true) = some false at fail
  rw [owed_none hn] at fail
  cases fail

/-- A thread that waits has not ended. -/
theorem Waits.not_ended {b : q.E} (w : q.Waits t a k b y) : ¬q.X.Ended q.D t := fun en => by
  obtain ⟨e, he⟩ := Hist.ended (q.ended_h en) (Hist.stop_mem (h := q.h) _) (k := 0) rfl (.head _)
  have lt : a < Host.stop t := by
    cases w.kind with
    | warp hm s | block hm s => rw [Host.stop_sum t s]; unfold gate; split <;> simp [far]
    | ranks hj T => rw [Host.stop_sum t T.1]; unfold Host.base; split <;> simp [far]
  obtain ⟨r, m, -⟩ := w.act; obtain ⟨r', m', -⟩ := he.act
  obtain ⟨_, _, _, _, ro, _⟩ := q.hx.upTo
  exact w.at_.1 (q.hang.before (fun _ _ _ => q.hx.upTo.po_trans) _ _ e.2 (Prog.po_own ro w.ev (q.hp.own_iff.1 he.ev) (.inl ((q.h.prefix_ t).inc _ m _ m' lt))))

/-! ## So every launch ends -/

variable (q)

theorem ended : ∀ n, ∀ t : S.Thread, t.1.val / 8 = n → q.X.Ended q.D t := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have prev {t : S.Thread} (ht : t.1.val / 8 = n) : ∀ u : S.Thread, u.1.val / 8 < t.1.val / 8 → q.X.Ended q.D u := fun u lt => ih _ (by omega) u rfl
  by_contra! no
  obtain ⟨t0, ht0, no⟩ := no
  have some_ : ∃ i, ∃ (t : S.Thread) (b : q.E) (a k : Nat) (y : _), t.1.val / 8 = n ∧ q.Waits t a k b y ∧ q.R (q.X.cluOf b) ∧ 4 * a + k = i := by
    obtain ⟨b, a, k, y, w, r⟩ := (q.fate (prev ht0)).resolve_left no
    exact ⟨_, t0, b, a, k, y, ht0, w, r, rfl⟩
  obtain ⟨t, b, a, k, y, ht, w, r, eq⟩ := Nat.find_spec some_
  have small {t a k b y} (w : q.Waits t a k b y) : k < 4 := by cases w.kind <;> decide
  have f : ∀ u : S.Thread, u.1.val / 8 = t.1.val / 8 → q.Fate u a k := fun u hu => (q.fate (prev (hu.trans ht))).imp id fun ⟨b', a', k', y', w', r'⟩ => ⟨b', a', k', y', w', by
    have le := Nat.find_min' some_ ⟨u, b', a', k', y', hu.trans ht, w', r', rfl⟩
    have := small w; have := small w'
    omega⟩
  refine absurd (q.blocked b w.at_ r) ?_
  have same (u : S.Thread) (hu : u.1 = t.1) : u.1.val / 8 = t.1.val / 8 := by rw [hu]
  cases w.kind with
  | warp hm s => exact warp_free hm s w fun u hu => f u (same u hu)
  | block hm s => exact block_free hm s w fun u hu => f u (same u hu)
  | ranks hj T nr => exact ranks_free hj T nr w (prev ht) f

end Halt

/-- **The program does not hang.** -/
theorem no_hang (H : Host S) : ¬S.prog.Hangs := by
  classical
  rintro ⟨runs, sched, E, X, D, R, hx, hang, clean, stop⟩
  obtain ⟨_, _, _, _, G, hp, ok, blocked⟩ := id hang
  let q : Halt S := ⟨H, runs, E, X, D, R, G, Prog.Runs.of_post sched stop, hx, hang, hp, ok, blocked, clean, stop⟩
  obtain ⟨e, it, nd⟩ := hang.2.2.2.1
  obtain ⟨t, r, k, x, he⟩ := it
  have en (u : S.Thread) : X.Ended D u := q.ended _ u rfl
  rcases (hang.2.1.2 e ⟨t, r, k, x, he⟩).1 nd with ⟨_, b, wb, hbe⟩ | back
  · obtain ⟨v, _, _, _, hb⟩ := blocks_thread wb.2.1
    obtain ⟨a, k, y, w⟩ := q.waits (t := v) wb (by change X.thOf b = _; unfold Exec.thOf; rw [hb])
    exact w.not_ended (en v)
  · exact q.free (t := t) (fun u _ => en u) (by change X.thOf e = _; unfold Exec.thOf; rw [he]) back

end Lachesis.AllReduceSgl
