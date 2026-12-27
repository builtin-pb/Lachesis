import Kernels.GatedDelta.Dispatch
import Kernels.GatedDelta.Safety
import Kernels.GatedDelta.MeetIndex
import Kernels.GatedDelta.ProtocolJournal

/-! # A path for every thread of the launch

The proof of the text has two consumers. A complete path gives
the sequence of events, with the numerical replies that produced it.
A stalled path still gives the order of everything that preceded
the blocked record. Neither consumer needs to replay any code. -/

namespace Lachesis.GatedDelta
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

/-- `Sim.follow`, with the path's count of meetings that of its records. -/
theorem counted_run {e : Env Nat Loc} {n : Nat} {rs : List Rec} {s z : State} {q : Tree} (h : Tree.Follows e n s q) (hr : Run e s rs z) :
    ∃ pre post tags m q', rs = pre ++ post ∧ pre.length ≤ n ∧ (Tree.plan e).Path s.meets q pre tags m q' ∧ m = s.meets + meetIndex pre ∧
      ((post = [] ∧ ((∃ r y, Valid e z r y) ∨ q' = .done ∧ Exited e z)) ∨
        pre.length < n ∧ ∃ r tail tg, post = r :: tail ∧ (Tree.plan e).stops m q' r tg) := by
  induction n generalizing rs s q with
  | zero => exact h.elim
  | succ n ih =>
    rcases h with ⟨he, hn⟩ | ⟨_, hs, _⟩ | ⟨hc, h⟩
    · cases rs with
      | nil => obtain rfl : z = s := hr; exact ⟨[], [], [], _, q, rfl, Nat.zero_le _, .nil, rfl, .inl ⟨rfl, .inr he⟩⟩
      | cons r rs => obtain ⟨y, hv, -⟩ := hr; exact (hn _ _ hv).elim
    · exact hs.elim
    · cases rs with
      | nil => obtain rfl : z = s := hr; exact ⟨[], [], [], _, q, rfl, Nat.zero_le _, .nil, rfl, .inl ⟨rfl, .inl hc⟩⟩
      | cons r rs =>
        obtain ⟨y, hv, hr⟩ := hr
        rcases h r y hv trivial with ⟨tg, q', hd, h⟩ | ⟨tg, hs⟩
        · obtain ⟨pre, post, ts, m, q'', h1, h2, p, hm, h3⟩ := ih h hr
          refine ⟨r :: pre, post, tg :: ts, m, q'', by rw [h1]; rfl, Nat.succ_le_succ h2, .does hd p, ?_, h3.imp_right (.imp_left Nat.succ_lt_succ)⟩
          rw [hm, (Warp.next_meets (.inl hv)).1, meetIndex_cons, Nat.add_assoc]
        · exact ⟨[], r :: rs, [], _, q, rfl, Nat.zero_le _, .nil, rfl, .inr ⟨Nat.succ_pos _, r, rs, tg, rfl, hs⟩⟩

/-- `Tree.walk`, with the same count. -/
theorem counted {e : Env Nat Loc} {n : Nat} {rs : List Rec} {s z : State} {q : Tree} (sim : Tree.Follows e n s q) (h : Issues e s rs z) :
    ∃ pre post tags m q', rs = pre ++ post ∧ pre.length ≤ n ∧ (Tree.plan e).Path s.meets q pre tags m q' ∧ m = s.meets + meetIndex pre ∧
      ((post = [] ∧ Run e s pre z ∧ ((∃ r y, Valid e z r y) ∨ q' = .done ∧ Exited e z)) ∨
        pre.length < n ∧ ∃ r tail tg, post = r :: tail ∧ (Tree.plan e).stops m q' r tg) := by
  obtain ⟨p, tail, u, rfl, run, stop⟩ : ∃ pre post u, rs = pre ++ post ∧ Run e s pre u ∧ ((post = [] ∧ u = z) ∨ Prog.NoStep e u) := by
    clear sim
    induction rs generalizing s with
    | nil => exact ⟨[], [], s, rfl, rfl, .inl ⟨rfl, Eq.symm h⟩⟩
    | cons r rs ih =>
      obtain ⟨w, hv | hf, h⟩ := h
      · obtain ⟨pre, post, u, rfl, hi, he⟩ := ih h
        exact ⟨r :: pre, post, u, rfl, ⟨w, hv, hi⟩, he⟩
      · exact ⟨[], r :: rs, s, rfl, rfl, .inr hf.noStep⟩
  obtain ⟨pre, post, tags, m, q', rfl, bound, path, hm, hdone⟩ := counted_run sim run
  refine ⟨pre, post ++ tail, tags, m, q', List.append_assoc .., bound, path, hm, ?_⟩
  rcases hdone with ⟨rfl, more⟩ | ⟨lt, r, rest, tg, rfl, bad⟩
  · rcases stop with ⟨rfl, rfl⟩ | stuck
    · exact .inl ⟨rfl, by simpa using run, more⟩
    · exfalso
      rcases more with ⟨r, y, hv⟩ | hx
      · exact stuck.2 r y hv
      · exact stuck.1 hx.2
  · exact .inr ⟨lt, r, rest ++ tail, tg, rfl, bad⟩

/-- The six walks, with their common dispatch removed. -/
structure Paths (k : KLaunch) (d : KDecoded) where
  body : Thread k → Tree
  valid : ∀ t, Role.Path d t (role (wp t)) (body t)

namespace Paths

variable (P : Paths k d) (h : Setup k d)

def root (t : Thread k) : Tree := Tree.prologue t (Tree.dispatch t (P.body t))

def fuel (k : KLaunch) (c : Nat) := budget k c + 382

theorem project (t : Thread k) :
    (P.root t).Projects (Protocol.trace k t.1 (wp t) (ln t) (decide (elected t))) := by
  apply Tree.Projects.prologue
  unfold Tree.dispatch
  split
  · exact (P.valid t).project
  · exact Tree.Projects.silent rfl (P.valid t).project

include h in
theorem walk (t : Thread k) :
    Tree.Follows (env k d t) (fuel k t.1) (env k d t).start (P.root t) :=
  Walk.prologue h (Walk.dispatch h (P.valid t))

/-- All checks strictly before the current node are already satisfied.
The path has counted every meeting of its records. The record at the
current node has been issued, and the execution has all its own events
and those before. -/
def Checked (H : History k d) : Prop :=
  ∀ {t pre post tags m a next} {x : Tree.Item} {r},
    H.runs t = pre ++ r :: post → H.Here t pre.length →
    (Tree.plan (env k d t)).Path 0 (P.root t) pre tags m (.ask a next) →
    m = meetIndex pre → x.AtNode m a r → x.Good

structure Segment (H : History k d) (t : Thread k) where
  tags : List (Option Tree.Item)
  m : Nat
  last : Tree
  path : (Tree.plan (env k d t)).Path 0 (P.root t) (H.runs t) tags m last
  bounded : (H.runs t).length ≤ fuel k t.1
  can : ∃ z, Run (env k d t) (env k d t).start (H.runs t) z ∧
    ((∃ r y, Valid (env k d t) z r y) ∨ last = .done ∧ Exited (env k d t) z)

variable {P} {H : History k d}

theorem Checked.segment (hc : P.Checked H) (he : (k.prog d).Executes H.runs H.X)
    (t : Thread k) : Nonempty (P.Segment H t) := by
  obtain ⟨z,hz⟩ := H.issued.1 t
  obtain ⟨pre, post, tags, m, q, eq, len, p, count, fin⟩ :=
    counted (P.walk H.setup t) hz
  rw [show (env k d t).start.meets = 0 from rfl,Nat.zero_add] at count
  rcases fin with ⟨rfl, run, done⟩ | ⟨_,r,tail,tg,rfl,a,next,x,rfl,rfl,atNode,bad⟩
  · rw [List.append_nil] at eq
    subst pre
    exact ⟨⟨_,_,_,p,len,z,run,done⟩⟩
  · exact (bad (hc eq (.all he _ _) p count atNode)).elim

/-- **A thread of a stalled execution**: a path over the records that
the execution has whole, each of them good, and the node at the first
record it has not. If it has them all, the path is complete. -/
structure Halt (P : Paths k d) (H : History k d) (t : Thread k) where
  pre : List Rec
  post : List Rec
  runs : H.runs t = pre ++ post
  tags : List (Option Tree.Item)
  m : Nat
  last : Tree
  path : (Tree.plan (env k d t)).Path 0 (P.root t) pre tags m last
  bounded : pre.length ≤ fuel k t.1
  here : ∀ i < pre.length, H.Here t i
  stop : (post = [] ∧ ∃ z, Run (env k d t) (env k d t).start pre z ∧
      ((∃ r y, Valid (env k d t) z r y) ∨ last = .done ∧ Exited (env k d t) z)) ∨
    ∃ r rest a next, ∃ x : Tree.Item, post = r :: rest ∧ last = .ask a next ∧ x.AtNode m a r ∧ ¬H.Here t pre.length

/-- A path through a record that has events of its own has a node there. -/
private theorem split {e : Env Nat Loc} {m n q q' xs r ys ts} (p : (Tree.plan e).Path m q (xs ++ r :: ys) ts n q') :
    ∃ ts₁ m' q₁, (Tree.plan e).Path m q xs ts₁ m' q₁ ∧
      (r = ⟨[],[]⟩ ∨ ∃ a next, ∃ x : Tree.Item, q₁ = .ask a next ∧ x.AtNode m' a r) := by
  induction xs generalizing m q ts with
  | nil =>
    cases p with
    | skip h _ => exact h.elim
    | @does _ _ _ tg _ _ _ _ _ _ h _ =>
      cases tg with
      | none => exact ⟨[],_,_,.nil,.inl h.1⟩
      | some x =>
        obtain ⟨a,next,rfl,hx,_⟩ := h
        exact ⟨[],_,_,.nil,.inr ⟨a,next,x,rfl,hx⟩⟩
  | cons y xs ih =>
    cases p with
    | skip h _ => exact h.elim
    | does h p =>
      obtain ⟨_,_,_,p,hx⟩ := ih p
      exact ⟨_,_,_,.does h p,hx⟩

theorem Checked.halt (hc : P.Checked H) (t : Thread k) : Nonempty (P.Halt H t) := by
  classical
  obtain ⟨z,hz⟩ := H.issued.1 t
  obtain ⟨pre, post, tags, m, q, eq, len, p, count, fin⟩ :=
    counted (P.walk H.setup t) hz
  rw [show (env k d t).start.meets = 0 from rfl,Nat.zero_add] at count
  by_cases all : ∀ i < pre.length, H.Here t i
  · refine ⟨⟨pre,post,eq,tags,m,q,p,len,all,?_⟩⟩
    rcases fin with ⟨rfl, run, done⟩ | ⟨_,r,tail,tg,rfl,a,next,x,rfl,rfl,atNode,bad⟩
    · exact .inl ⟨rfl,z,run,done⟩
    · exact .inr ⟨r,tail,a,next,x,rfl,rfl,atNode,fun hh => bad (hc eq hh p count atNode)⟩
  · have ex : ∃ i, i < pre.length ∧ ¬H.Here t i := by push Not at all; exact all
    let n := Nat.find ex
    obtain ⟨hn,out⟩ : n < pre.length ∧ ¬H.Here t n := Nat.find_spec ex
    have before : ∀ i < n, H.Here t i := fun i hi => by
      by_contra h; exact Nat.find_min ex hi ⟨hi.trans hn,h⟩
    have hs : pre = pre.take n ++ pre[n] :: pre.drop (n+1) := by simp
    have ln : (pre.take n).length = n := by simp; omega
    rw [hs] at p
    obtain ⟨ts,m',q',p',hx⟩ := split p
    refine ⟨⟨pre.take n, pre[n] :: (pre.drop (n+1) ++ post), ?_, ts, m', q', p', by omega, by rwa [ln], .inr ?_⟩⟩
    · rw [eq]
      exact (congrArg (· ++ post) hs).trans (by simp only [List.append_assoc,List.cons_append])
    · rcases hx with hr | ⟨a,next,x,hq,hx⟩
      · refine (out fun j hj p q z hz => ?_).elim
        rcases Nat.lt_or_eq_of_le hj with h | rfl
        · exact before j h j le_rfl hz
        · have : (H.runs t)[n]? = some ⟨[],[]⟩ := by
            rw [eq,List.getElem?_append_left hn,List.getElem?_eq_getElem hn,hr]
          simp only [ownAt] at hz
          erw [this] at hz
          simp at hz
      · exact ⟨_,_,a,next,x,rfl,hq,hx,by rwa [ln]⟩

theorem Segment.clean (s : P.Segment H t) {r} (hr : r ∈ H.runs t) : r.fails = false := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hr
  rcases (Tree.records s.path).2 i r hi with ⟨_,rfl⟩ | ⟨x,_,rfl,good⟩
  · rfl
  · exact good.1

theorem Checked.passes (hc : P.Checked H) (he : (k.prog d).Executes H.runs H.X) : ¬H.X.Failed := by
  rintro ⟨e,t,q,n,fail⟩
  obtain ⟨i,j,_,ho⟩ := H.own fail
  obtain ⟨r,hr,ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨st,hst,hm⟩ := Option.bind_eq_some_iff.mp ho
  have ok := (hc.segment he t).some.clean (List.mem_of_getElem? hr)
  have bad : r.fails = true := StepOut.fails_iff.mpr ⟨st,List.mem_of_getElem? hst,List.mem_of_getElem? hm⟩
  exact Bool.false_ne_true (ok.symm.trans bad)

theorem Segment.front (s : P.Segment H t) :
    s.tags.filterMap Tree.mark <+: Protocol.trace k t.1 (wp t) (ln t) (decide (elected t)) := by
  obtain ⟨ys,he,_⟩ := Tree.project s.path (P.project t)
  exact ⟨ys,he.symm⟩

def limit (k : KLaunch) := ((List.range k.nctas).map (fuel k)).sum

theorem Checked.length (hc : P.Checked H) (he : (k.prog d).Executes H.runs H.X)
    (t : Thread k) : (H.runs t).length ≤ limit k := by
  have upper : ∀ (xs : List Nat) (x : Nat), x ∈ xs → x ≤ xs.sum := by
    intro xs x hx
    induction xs with
    | nil => cases hx
    | cons y ys ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp hx with rfl | h
      · omega
      · specialize ih h
        omega
  exact (hc.segment he t).some.bounded.trans
    (upper _ _ (List.mem_map.mpr ⟨t.1,List.mem_range.mpr t.1.isLt,rfl⟩))

theorem Checked.whole (hc : P.Checked H) (he : (k.prog d).Executes H.runs H.X)
    (done : (k.prog d).Complete H.runs) (t : Thread k) :
    ∃ s : P.Segment H t, s.last = .done := by
  obtain ⟨z,run,exit⟩ := done.run (done.not_cancels H.setup.noCancel) t
  obtain ⟨pre,post,tags,m,q,eq,len,p,count,fin⟩ := counted_run (P.walk H.setup t) run
  rw [show (env k d t).start.meets = 0 from rfl,Nat.zero_add] at count
  rcases fin with ⟨rfl, ⟨r,y,hv⟩ | ends⟩ | ⟨_,r,tail,tg,rfl,a,next,x,rfl,rfl,atNode,bad⟩
  · exact (exit.no_valid _ _ hv).elim
  · rw [List.append_nil] at eq
    subst pre
    exact ⟨⟨_,_,_,p,len,z,run,.inr ends⟩,ends.1⟩
  · exact (bad (hc eq (.all he _ _) p count atNode)).elim

theorem Segment.allTicks (s : P.Segment H t) (last : s.last = .done) :
    s.tags.filterMap Tree.mark = Protocol.trace k t.1 (wp t) (ln t) (decide (elected t)) := by
  obtain ⟨ys,he,hy⟩ := Tree.project s.path (P.project t)
  rw [last] at hy
  cases hy
  simpa using he.symm

/-- A per-thread word-by-word certificate supplies a block journal
without copying instruction positions into the protocol proof. -/
def journal (c : Fin k.nctas) (s : ∀ t, P.Segment H t)
    (cert : ∀ {t i y op}, t.1 = c → (s t).tags[i]? = some y → Tree.mark y = some op →
      Protocol.Record H t i op) : Protocol.Journal H c where
  lead w := k.leader c w full % 32
  xs t := (s t).tags
  front := by
    intro t ht
    have hf := (s t).front
    subst c
    simpa only [show decide (elected t) = decide (ln t = k.leader t.1 (wp t) full % 32) by
      simp only [elected, eq_comm (a := ln t)]] using hf
  record := cert

end Paths
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Paths.Checked.segment
#print axioms Lachesis.GatedDelta.Paths.Checked.passes
#print axioms Lachesis.GatedDelta.Paths.Checked.whole
#print axioms Lachesis.GatedDelta.Paths.Checked.halt
