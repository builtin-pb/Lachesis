import Kernels.GatedDelta.JournalOfEvents
import Proofs.Kit.Round

/-! # The barrier behind the initialization

All threads of a block meet at barrier 0 once, after the initialization
of every mbarrier by one lane and before anything else at one. So an
event past it follows the initialization of any word, also in what is
done of a stalled execution. -/

namespace Lachesis.GatedDelta
open Front Flow Exec

variable {k : KLaunch} {d : KDecoded}

theorem mb_mem {c o : Nat} {l : Loc} : l ∈ mb c o ↔ ∃ i < 8, l = sm c (o+i) := by simp [mb, eq_comm]

namespace Paths
variable {P : Paths k d} {H : History k d} {h : ∀ t, P.Halt H t} {bs : Nat → Nat → List Beat}

namespace Ledger
variable (L : Ledger h bs) {t u : Thread k} {i i' : Nat} {x y : Tree.Item}

/-- The words ahead of record `i`. -/
def left (t : Thread k) (i : Nat) : List MbWord := ((L.due t i).seeds).getD []

variable {L} in
theorem At.turn (hx : L.At t i x) : (L.due t (i+1)).seeds = (L.due t i).seeds ∨
    (∃ w ws, (L.due t i).seeds = some (w :: ws) ∧ (L.due t (i+1)).seeds = some ws ∧ x.recd = ⟨[[.acc ⟨mb t.1 w.off, .fresh w.initial⟩]], []⟩) ∨
    ((L.due t i).seeds = some [] ∧ (L.due t (i+1)).seeds = none ∧ (L.due t (i+1)).fenced = false ∧ x.recd = Tree.meetRecord t x.m 356 0 false (ArgOk 0 x.told.ins)
      (barEvs (.bar t.1 0) (0, none) 0 384 1 true (x.told.own 2) (x.told.own 3)) true x.told) := by
  have D := hx.does
  have K := hx.keeps
  generalize x.act = a at D K
  generalize L.due t i = s, L.due t (i+1) = s' at K
  cases K with
  | init g => obtain ⟨_, e, -⟩ := D; exact .inr (.inl ⟨_, _, rfl, rfl, e⟩)
  | start => obtain ⟨_, e, -⟩ := D; exact .inr (.inr ⟨rfl, rfl, rfl, e⟩)
  | _ => exact .inl rfl

/-- A record of the path is silent or an action's. -/
theorem whole (lt : i < (h t).pre.length) : ((h t).tags[i]? = some none ∧ L.due t (i+1) = L.due t i) ∨
    ∃ x, L.At t i x ∧ (h t).tags[i]? = some (some x) ∧ x.Good := by
  have hr : (H.runs t)[i]? = some (h t).pre[i] := by rw [(h t).runs, List.getElem?_append_left lt, List.getElem?_eq_getElem lt]
  rcases L.step hr lt.le with ⟨-, tag, -, e⟩ | ⟨x, hx, eff, keep, cnt, ⟨_, tag, good⟩ | ⟨e, -⟩⟩
  · exact .inl ⟨tag, e⟩
  · exact .inr ⟨x, ⟨by rw [hr, hx], ⟨x.pick, hx ▸ eff, .inl good⟩, keep, cnt, lt.le, fun _ => ⟨lt, tag, good⟩⟩, tag, good⟩
  · omega

/-- Where a thread has an event, each earlier record is silent or an action's, and whole. -/
theorem before {e : H.E} {p : Nat} {z : Ev Loc} (he : H.X.ev e = .own t (t, i') p z) (lt : i < i') :
    L.due t (i+1) = L.due t i ∨ ∃ x, L.At t i x ∧ H.Here t i := by
  have le := reach (h := h) he
  rcases L.whole (t := t) (i := i) (by omega) with ⟨-, e⟩ | ⟨x, hx, -⟩
  · exact .inl e
  · exact .inr ⟨x, hx, fun j hj _ _ _ hz => H.earlier he (.inl (by omega)) hz⟩

/-- The words between two records are initialized there, in order. -/
theorem span {e : H.E} {p : Nat} {z : Ev Loc} (he : H.X.ev e = .own t (t, i') p z) : ∀ {n : Nat}, i ≤ n → n ≤ i' →
    ∃ ws, L.left t i = ws ++ L.left t n ∧ ∀ w ∈ ws, ∃ j x, i ≤ j ∧ j < n ∧ L.At t j x ∧ H.Here t j ∧
      x.recd = ⟨[[.acc ⟨mb t.1 w.off, .fresh w.initial⟩]], []⟩ := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact fun _ => ⟨[], rfl, by simp⟩
  | succ n hn ih =>
    intro le
    obtain ⟨ws, e1, all⟩ := ih (by omega)
    have wide : ∀ w ∈ ws, ∃ j x, i ≤ j ∧ j < n+1 ∧ L.At t j x ∧ H.Here t j ∧ x.recd = ⟨[[.acc ⟨mb t.1 w.off, .fresh w.initial⟩]], []⟩ := fun w hw => by
      obtain ⟨j, x, h1, h2, h3⟩ := all w hw; exact ⟨j, x, h1, by omega, h3⟩
    rcases L.before he (i := n) (by omega) with e2 | ⟨x, hx, here⟩
    · exact ⟨ws, by rw [e1, left, left, e2], wide⟩
    rcases hx.turn with e2 | ⟨w, ws', e2, e3, e4⟩ | ⟨e2, e3, -⟩
    · exact ⟨ws, by rw [e1, left, left, e2], wide⟩
    · refine ⟨ws ++ [w], by rw [e1, left, left, e2, e3]; simp, fun v hv => ?_⟩
      rcases List.mem_append.1 hv with hv | hv
      · exact wide v hv
      · obtain rfl := List.mem_singleton.1 hv
        exact ⟨n, x, hn, by omega, hx, here, e4⟩
    · exact ⟨ws, by rw [e1, left, left, e2, e3]; rfl, wide⟩

/-- Once a thread is past the barrier it stays there. -/
theorem past {e : H.E} {p : Nat} {z : Ev Loc} (he : H.X.ev e = .own t (t, i') p z) (hs : (L.due t i).seeds = none) : ∀ {n : Nat}, i ≤ n → n ≤ i' →
    (L.due t n).seeds = none := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact fun _ => hs
  | succ n hn ih =>
    intro le
    have ih := ih (by omega)
    rcases L.before he (i := n) (by omega) with e | ⟨x, hx, -⟩
    · rw [e, ih]
    · rcases hx.turn with e | ⟨_, _, e, -⟩ | ⟨e, -⟩
      · rw [e, ih]
      · rw [ih] at e; cases e
      · rw [ih] at e; cases e

/-- A thread past the barrier has been through it. -/
theorem through {e : H.E} {p : Nat} {z : Ev Loc} (he : H.X.ev e = .own t (t, i') p z) : ∀ {n : Nat}, n ≤ i' → (L.due t n).seeds = none →
    ∃ j x, j < n ∧ L.At t j x ∧ H.Here t j ∧ (L.due t j).seeds = some [] ∧ (L.due t (j+1)).seeds = none ∧ (L.due t (j+1)).fenced = false ∧
      x.recd = ⟨Tree.met t x.m 356 0 false x.told ++ barEvs (.bar t.1 0) (0, none) 0 384 1 true (x.told.own 2) (x.told.own 3), []⟩ := by
  intro n
  induction n with
  | zero => intro _ hs; rw [L.first] at hs; cases hs
  | succ n ih =>
    intro le hs
    have wide : (L.due t n).seeds = none → _ := ih (by omega)
    rcases L.before he (i := n) (by omega) with e | ⟨x, hx, here⟩
    · obtain ⟨j, x, lt, r⟩ := wide (by rw [← e, hs]); exact ⟨j, x, by omega, r⟩
    · rcases hx.turn with e | ⟨_, _, _, e, -⟩ | ⟨e1, e2, e3, e4⟩
      · obtain ⟨j, x, lt, r⟩ := wide (by rw [← e, hs]); exact ⟨j, x, by omega, r⟩
      · rw [hs] at e; cases e
      · refine ⟨n, x, by omega, hx, here, e1, e2, e3, ?_⟩
        have good := (hx.mark here).2.2.1
        rw [e4] at good
        exact e4.trans (Tree.meetRecord_ok good).2.2.2

/-- A fence between a record without one and a record behind one. -/
theorem fence {e : H.E} {p : Nat} {z : Ev Loc} (he : H.X.ev e = .own t (t, i') p z) (hs : (L.due t i).seeds = none) (hf : (L.due t i).fenced = false) :
    ∀ {n : Nat}, i ≤ n → n ≤ i' → (L.due t n).fenced = true → ∃ j x, i ≤ j ∧ j < n ∧ L.At t j x ∧ x.recd = ⟨[[.fence .tcAfter]], []⟩ := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => intro _ e; rw [hf] at e; cases e
  | succ n hn ih =>
    intro le e
    have wide (e : (L.due t n).fenced = true) : ∃ j x, i ≤ j ∧ j < n+1 ∧ L.At t j x ∧ x.recd = ⟨[[.fence .tcAfter]], []⟩ := by
      obtain ⟨j, x, h1, h2, h3⟩ := ih (by omega) e; exact ⟨j, x, h1, by omega, h3⟩
    rcases L.before he (i := n) (by omega) with e' | ⟨x, hx, -⟩
    · exact wide (by rw [← e', e])
    have D := hx.does
    have K := hx.keeps
    have now := L.past he hs hn (by omega)
    generalize x.act = a at D K
    generalize e1 : L.due t n = s, e2 : L.due t (n+1) = s' at K
    rw [e2] at e; rw [e1] at now wide
    cases K with
    | fence => obtain ⟨_, r, -⟩ := D; exact ⟨n, x, hn, Nat.lt_succ_self _, hx, r⟩
    | start | init => cases now
    | _ => exact wide e

variable {L} in
theorem At.ahead (hx : L.At t i x) {op : MbOp} (tick : x.act.tick = some op) : (L.due t i).seeds = none := by
  have K := hx.keeps
  generalize x.act = a at K tick
  generalize L.due t i = s, L.due t (i+1) = s' at K
  cases K with
  | quiet q => rw [q.1] at tick; cases tick
  | meet g => rw [g.tick] at tick; cases tick
  | fence | init | start => cases tick
  | wait | arrive => rfl
  | handle => cases tick

theorem left_nodup (t : Thread k) : ((L.left t 0).map MbWord.off).Nodup := by
  rw [left, L.first, Option.getD_some]
  split
  · exact seeds_exact.1
  · exact List.nodup_nil

/-- One thread initializes a word at one record. -/
theorem init_once {e e' : H.E} {p p' : Nat} {z z' : Ev Loc} {w w' : MbWord} {ws ws' : List MbWord} (he : H.X.ev e = .own t (t, i) p z) (he' : H.X.ev e' = .own t (t, i') p' z')
    (hs : (L.due t i).seeds = some (w :: ws)) (hn : (L.due t (i+1)).seeds = some ws) (hs' : (L.due t i').seeds = some (w' :: ws')) (hn' : (L.due t (i'+1)).seeds = some ws')
    (ho : w.off = w'.off) : i = i' := by
  have key : ∀ {e : H.E} {i i' p : Nat} {z : Ev Loc} {w w' : MbWord} {ws ws' : List MbWord}, H.X.ev e = .own t (t, i') p z →
      (L.due t i).seeds = some (w :: ws) → (L.due t (i+1)).seeds = some ws → (L.due t i').seeds = some (w' :: ws') → w.off = w'.off → ¬i < i' := by
    intro e i i' p z w w' ws ws' he hs hn hs' ho lt
    obtain ⟨l, h1, -⟩ := L.span he (i := 0) (n := i) (by omega) (by omega)
    obtain ⟨l', h2, -⟩ := L.span he (i := i+1) (n := i') (by omega) le_rfl
    have nd := L.left_nodup t
    simp only [left, hs, hs', hn, Option.getD_some] at h1 h2
    rw [left, h1, h2, List.map_append, List.map_cons, List.map_append, List.map_cons] at nd
    have := (List.nodup_cons.1 (List.nodup_append.1 nd).2.1).1
    exact this (List.mem_append_right _ (ho ▸ List.mem_cons_self ..))
  have a := key he' hs hn hs' ho
  have b := key he hs' hn' hs ho.symm
  omega

theorem start_once {e e' : H.E} {p p' : Nat} {z z' : Ev Loc} (he : H.X.ev e = .own t (t, i) p z) (he' : H.X.ev e' = .own t (t, i') p' z')
    (hs : (L.due t i).seeds = some []) (hn : (L.due t (i+1)).seeds = none) (hs' : (L.due t i').seeds = some []) (hn' : (L.due t (i'+1)).seeds = none) : i = i' := by
  rcases Nat.lt_trichotomy i i' with lt | rfl | lt
  · have := L.past he' hn (n := i') (by omega) le_rfl; rw [hs'] at this; cases this
  · rfl
  · have := L.past he hn' (n := i) (by omega) le_rfl; rw [hs] at this; cases this

theorem off_mem {e : H.E} {c o : Nat} {y : Op Empty .thread} {q : Thread k × Nat} {p : Nat} {l : Loc} (he : H.X.ev e = .own t q p (.acc ⟨mb c o, y⟩))
    (hl : H.X.In e l) : ∃ i < 8, l = sm c (o+i) := by
  rw [Exec.In, Exec.fp, he] at hl; exact mb_mem.1 hl

/-- What an event of an operation touches. -/
theorem fp_mark {e : H.E} {op : MbOp} (r : Protocol.Record H t i op) (hn : Protocol.name H e = Protocol.position t i op) :
    H.X.fp e = mb t.1 (match op with | .wait w _ => w | .arrive w _ _ => w).off := by
  cases op with
  | wait w m => obtain ⟨_, he⟩ := r.wait hn; rw [Exec.fp, he]; rfl
  | arrive w m p =>
    cases hs : Protocol.signal (wp t) w p with
    | none => obtain ⟨_, he⟩ := r.direct hs hn; rw [Exec.fp, he]; rfl
    | some => obtain ⟨_, _, he, _⟩ := r.unit hs hn; rw [Exec.fp, he]; rfl

/-- The events at barrier 0. -/
theorem at_bar {c : Nat} {e : H.E} (hl : H.X.In e (.bar c 0)) (hi : ¬H.X.IsInit e) : ∃ t i x, (t.1 : Nat) = c ∧ L.At t i x ∧
    (L.due t i).seeds = some [] ∧ (L.due t (i+1)).seeds = none ∧ (Protocol.name H e = .own t i 2 0 ∨ Protocol.name H e = .own t i 3 0) ∧
      ((∃ v, H.X.ev e = .own t (t, i) 2 (.acc ⟨[.bar t.1 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 384 1) none v⟩)) ∨
        ∃ p v, H.X.ev e = .own t (t, i) 3 (.acc ⟨[.bar t.1 0], .read (.strong .acquire .cta) (.wait (.past p)) v⟩)) := by
  have no {c' o : Nat} (h : Loc.bar c 0 ∈ mb c' o) : False := by obtain ⟨_, _, h⟩ := mb_mem.1 h; cases h
  obtain ⟨t, i, x, hx, deed⟩ := L.low hl (fun h => h rfl) hi
  cases deed with
  | init _ _ _ ev => rw [Exec.In, Exec.fp, ev] at hl; exact (no hl).elim
  | start now next hn ev =>
    refine ⟨t, i, x, ?_, hx, now, next, hn, ev⟩
    rcases ev with ⟨_, ev⟩ | ⟨_, _, ev⟩ <;>
      · rw [Exec.In, Exec.fp, ev] at hl; exact (Loc.bar.inj (List.mem_singleton.1 hl)).1.symm
  | test tick hn => obtain ⟨_, ev⟩ := (hx.record tick).test hn; rw [Exec.In, Exec.fp, ev] at hl; exact (no hl).elim
  | mark tick hn => rw [Exec.In, fp_mark (hx.record tick) hn] at hl; exact (no hl).elim

open Classical in
theorem bar_word (L : Ledger h bs) (c : Fin k.nctas) : H.X.BarWord (.bar c 0) (c : Nat) 0 384 (fun _ => 1) (fun _ => 0) := by
  obtain ⟨_, _, _, _, _, hcta, _⟩ := id H.graph
  have cta (t : Thread k) : H.X.cta t = (t.1 : Nat) := by rw [hcta]; rfl
  refine ⟨?_, fun e hl hi => ?_, ⟨1, fun _ _ _ => Nat.zero_lt_one⟩, fun t a a' ha ha' _ => ?_, fun _ _ _ h => (Nat.lt_irrefl _ h).elim, fun _ _ => Nat.zero_lt_one, ?_⟩
  · rintro a ⟨l, v, ha⟩ hl
    have : Loc.bar c 0 = l := by simpa [Exec.In, Exec.fp, ha] using hl
    subst this
    simp [Exec.wv, ha, H.graph.initial_value ha, KLaunch.prog, KLaunch.init, Loc.init, Exec.acc?]
  · obtain ⟨t, i, x, hc, -, -, -, -, ⟨v, ev⟩ | ⟨p, v, ev⟩⟩ := L.at_bar hl hi
    · exact ⟨t, (cta t).trans hc, .inl ⟨_, _, v, by rw [← hc]; exact ev⟩⟩
    · exact ⟨t, (cta t).trans hc, .inr ⟨p, _, _, v, by rw [← hc]; exact ev⟩⟩
  · have at_ {a : H.E} (ha : H.X.Arrives (.bar c 0) 0 384 1 t a) : ∃ i p z, H.X.ev a = .own t (t, i) p z ∧ (L.due t i).seeds = some [] ∧ (L.due t (i+1)).seeds = none ∧
        Protocol.name H a = .own t i 2 0 := by
      obtain ⟨-, -, hl, hi⟩ := BarWord.arr_ev ha
      obtain ⟨r, k', u, he⟩ := ha
      obtain ⟨t', i, x, hc, hx, h1, h2, hn, ev⟩ := L.at_bar hl hi
      rcases ev with ⟨v, ev⟩ | ⟨p, v, ev⟩
      · have hh := he.symm.trans ev
        simp only [Event.own.injEq] at hh
        obtain ⟨rfl, rfl, rfl, -⟩ := hh
        refine ⟨i, _, _, ev, h1, h2, hn.resolve_right fun hn => ?_⟩
        obtain ⟨_, bad⟩ := Protocol.named_own hn
        rw [ev] at bad; simp at bad
      · have hh := he.symm.trans ev; simp at hh
    obtain ⟨i, _, _, e1, h1, h2, n1⟩ := at_ ha
    obtain ⟨i', _, _, e2, h3, h4, n2⟩ := at_ ha'
    obtain rfl := L.start_once e1 e2 h1 h2 h3 h4
    exact Protocol.name_inj H (n1.trans n2.symm)
  · have hsum : ∑ _ : Fin k.nthreads, (1 : Nat) = 384 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, H.setup.nthreads]; rfl
    refine Eq.trans ?_ hsum
    have mem t := @Finset.mem_filter _ (H.X.cta · = (c : Nat)) (fun _ => Classical.propDecidable _) Finset.univ t
    refine Finset.sum_nbij' (fun t => t.2) (fun q => (c, q)) (fun _ _ => Finset.mem_univ _)
      (fun _ _ => (mem _).2 ⟨Finset.mem_univ _, cta _⟩) (fun t ht => ?_) (fun _ _ => rfl) (fun _ _ => rfl)
    have ht := ((mem _).1 ht).2
    rw [cta] at ht
    exact Prod.ext (Fin.ext ht.symm) rfl

/-- **Past the barrier every word is ready**: one thread has initialized it, and this is before all that follows the wait. -/
theorem ready {e : H.E} {p : Nat} {z : Ev Loc} (he : H.X.ev e = .own t (t, i) p z) (hs : (L.due t i).seeds = none) {w : MbWord} (hw : w ∈ seeds) :
    ∃ (u : Thread k) (n : Nat) (y : Tree.Item) (a b : H.E) (j j' : Nat) (z' : Ev Loc), u.1 = t.1 ∧ L.At u n y ∧ L.Deed u n y a ∧
      H.X.ev a = .own u (u, n) 0 (.acc ⟨mb u.1 w.off, .fresh w.initial⟩) ∧ H.X.ev b = .own t (t, j) j' z' ∧ j < i ∧ H.X.tcgen05 b = false ∧ H.X.allocator b = false ∧
      (L.due t (j+1)).seeds = none ∧ (L.due t (j+1)).fenced = false ∧ H.X.BasePath a b := by
  obtain ⟨_, _, _, _, _, hcta, _⟩ := id H.graph
  have cta (t : Thread k) : H.X.cta t = (t.1 : Nat) := by rw [hcta]; rfl
  obtain ⟨j, x, lt, hx, here, s1, s2, s3, r⟩ := L.through he le_rfl hs
  obtain ⟨a0, h0⟩ := here j le_rfl (p := 2) (q := 0) (z := _) (by rw [ownAt, hx.runs, r]; rfl)
  obtain ⟨b, hb⟩ := here j le_rfl (p := 3) (q := 0) (z := _) (by rw [ownAt, hx.runs, r]; rfl)
  have W := L.bar_word t.1
  -- the lane that warp 0 elects
  have room : k.leader t.1 0 full % 32 < k.nthreads := by have := H.setup.nthreads; omega
  let u : Thread k := (t.1, ⟨k.leader t.1 0 full % 32, room⟩)
  have wu : wp u = 0 := by change k.leader t.1 0 full % 32 / 32 = 0; omega
  have win : elected u := by unfold elected; rw [wu]; change k.leader t.1 0 full % 32 = k.leader t.1 0 full % 32 % 32; omega
  obtain ⟨a', ha', -⟩ := W.arrived H.ok ⟨_, _, _, hb⟩ u (cta u)
  obtain ⟨-, -, hl, hi⟩ := BarWord.arr_ev ha'
  have ha2 := ha'
  obtain ⟨r', k', v, hev⟩ := ha'
  obtain ⟨u', n', x', hc, hx', s1', s2', -, ev⟩ := L.at_bar hl hi
  obtain ⟨rfl, rfl⟩ : u = u' ∧ r' = (u', n') := by
    rcases ev with ⟨_, ev⟩ | ⟨_, _, ev⟩ <;>
      · have hh := hev.symm.trans ev; simp only [Event.own.injEq] at hh; exact ⟨hh.1, hh.2.1⟩
  obtain ⟨ws, e1, all⟩ := L.span hev (i := 0) (n := n') (Nat.zero_le _) le_rfl
  have : w ∈ ws := by
    rw [left, left, L.first, s1', ite_eq_left ⟨wu, win⟩] at e1
    simp only [Option.getD_some, List.append_nil] at e1
    exact e1 ▸ hw
  obtain ⟨n, y, -, lt', hy, hhere, hr⟩ := all w this
  obtain ⟨a, ha⟩ := hhere n le_rfl (p := 0) (q := 0) (z := _) (by rw [ownAt, hy.runs, hr]; rfl)
  have near : H.X.In a (sm u.1 w.off) := by rw [Exec.In, Exec.fp, ha]; exact mb_mem.2 ⟨0, by decide, rfl⟩
  obtain ⟨u2, n2, y2, hy2, deed⟩ := L.low near (fun c => absurd (c rfl) (by have := (seeds_exact.2.2 w hw).1; omega)) (not_init_own ha)
  have same : u2 = u ∧ n2 = n := by
    have g : ∀ {p : Nat} {z : Ev Loc}, H.X.ev a = .own u2 (u2, n2) p z → u2 = u ∧ n2 = n := fun ev => by
      have hh := ha.symm.trans ev; simp only [Event.own.injEq, Prod.mk.injEq] at hh; exact ⟨hh.1.symm, hh.2.1.2.symm⟩
    cases deed with
    | init _ _ _ ev => exact g ev
    | start _ _ _ ev => rcases ev with ⟨_, ev⟩ | ⟨_, _, ev⟩ <;> exact g ev
    | test tick hn => obtain ⟨_, ev⟩ := (hy2.record tick).test hn; exact g ev
    | mark tick hn =>
      obtain ⟨_, _, _, ev, hb, _⟩ := Protocol.position_issuer hn
      rcases hb with rfl | hb
      · exact g ev
      · simp [Exec.issueOf, ha] at hb
  obtain ⟨rfl, rfl⟩ := same
  refine ⟨u, n2, y2, a, b, j, 3, _, rfl, hy2, deed, ha, hb, lt, by simp [Exec.tcgen05, hb], by simp [Exec.allocator, Exec.tcgen05, hb], s2, s3, ?_⟩
  have sync := W.sync H.ok ha2 ⟨_, _, _, hb⟩ (Nat.zero_le _)
  exact (CausalPo.ordinary (H.po ha hev (.inl lt')) (by simp [Exec.tcgen05, ha]) (by simp [Exec.tcgen05, hev])).base.trans
    (sync.base (not_restrictedFence_acc hev) (not_restrictedFence_acc hb))

end Ledger
end Paths
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Paths.Ledger.ready
