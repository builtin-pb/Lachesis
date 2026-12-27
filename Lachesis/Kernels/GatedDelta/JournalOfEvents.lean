import Kernels.GatedDelta.JournalOfSteps
import Kernels.GatedDelta.MeetHistory

/-! # The action behind an event -/

namespace Lachesis.GatedDelta
open Front Flow

variable {k : KLaunch} {d : KDecoded}

/-- A list of one event has one position. -/
theorem alone {α : Type} {xs : List (List α)} (h : xs.flatten.length ≤ 1) {n j n' j' : Nat} {a b : α}
    (ha : (xs[n]?).bind (·[j]?) = some a) (hb : (xs[n']?).bind (·[j']?) = some b) : n = n' ∧ a = b := by
  induction xs generalizing n n' with
  | nil => simp at ha
  | cons x xs ih =>
    have mem {n j : Nat} {a : α} (h : (xs[n]?).bind (·[j]?) = some a) : a ∈ xs.flatten := by
      obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      exact List.mem_flatten.2 ⟨st, List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩
    rw [List.flatten_cons, List.length_append] at h
    cases n with
    | zero =>
      have hx : 0 < x.length := List.length_pos_of_mem (List.mem_of_getElem? (by simpa using ha))
      cases n' with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.bind_some] at ha hb
        have h1 := (List.getElem?_eq_some_iff.1 ha).1
        have h2 := (List.getElem?_eq_some_iff.1 hb).1
        obtain rfl : j = j' := by omega
        exact ⟨rfl, Option.some.inj (ha.symm.trans hb)⟩
      | succ n' => have := List.length_pos_of_mem (mem (by simpa using hb)); omega
    | succ n =>
      have h1 := List.length_pos_of_mem (mem (by simpa using ha))
      cases n' with
      | zero =>
        have hx : 0 < x.length := List.length_pos_of_mem (List.mem_of_getElem? (by simpa using hb))
        omega
      | succ n' =>
        obtain ⟨h2, h3⟩ := ih (by omega) (by simpa using ha) (by simpa using hb)
        exact ⟨congrArg _ h2, h3⟩

namespace Paths
variable {P : Paths k d} {H : History k d} {h : ∀ t, P.Halt H t} {bs : Nat → Nat → List Beat} (L : Ledger h bs)

namespace Ledger

/-- The action `x` at record `i` of thread `t`, of which the execution has an event. -/
structure At (t : Thread k) (i : Nat) (x : Tree.Item) : Prop where
  runs : (H.runs t)[i]? = some x.recd
  does : x.act.Does x.m x.told x.recd
  keeps : x.act.Keeps t (L.due t i) (L.due t (i+1))
  count : x.m + (L.due t i).meets = (L.due t 0).meets
  le : i ≤ (h t).pre.length
  mark : H.Here t i → i < (h t).pre.length ∧ (h t).tags[i]? = some (some x) ∧ x.Good

variable {L} in
theorem At.unique {t : Thread k} {i : Nat} {x y : Tree.Item} (hx : L.At t i x) (hy : L.At t i y) : x.recd = y.recd :=
  Option.some.inj (hx.runs.symm.trans hy.runs)

theorem reach {e : H.E} {t : Thread k} {i p : Nat} {y : Ev Loc} (he : H.X.ev e = .own t (t, i) p y) : i ≤ (h t).pre.length := by
  by_contra lt
  rcases (h t).stop with ⟨no, -⟩ | ⟨r, rest, a, next, x, hp, hq, hx, out⟩
  · obtain ⟨i', j, hi, hj⟩ := H.own he
    obtain rfl := (Prod.mk.inj hi).2
    obtain ⟨r, hr, -⟩ := Option.bind_eq_some_iff.1 hj
    have := (List.getElem?_eq_some_iff.1 hr).1
    rw [(h t).runs, no, List.append_nil] at this
    omega
  · exact out fun j hj p q z hz => H.earlier he (.inl (by omega)) hz

theorem own {e : H.E} {t : Thread k} {q : Thread k × Nat} {p : Nat} {y : Ev Loc} (he : H.X.ev e = .own t q p y) :
    ∃ (i j : Nat) (x : Tree.Item), q = (t, i) ∧ L.At t i x ∧ (x.recd.own[p]?).bind (·[j]?) = some y ∧
      Protocol.name H e = .own t i p j := by
  obtain ⟨i, j, rfl, hn, hj⟩ := Prog.own_name (Protocol.names H) he
  have le := reach (h := h) he
  obtain ⟨r, hr, hy⟩ := Option.bind_eq_some_iff.1 hj
  rcases L.step hr le with ⟨-, -, rfl, -⟩ | ⟨x, rfl, eff, keep, cnt, fin⟩
  · simp at hy
  refine ⟨i, j, x, rfl, ⟨hr, ⟨x.pick, eff, ?_⟩, keep, cnt, le, fun here => ?_⟩, hy, hn⟩
  · rcases fin with ⟨_, _, good⟩ | ⟨rfl, out, -⟩
    · exact .inl good
    · right
      by_contra calm
      refine out fun j' hj' p' q z hz => ?_
      rcases Nat.lt_or_eq_of_le hj' with lt | rfl
      · exact (h t).here j' lt j' le_rfl hz
      · refine H.rest he (fun {n j a} ha => ?_) hz
        obtain ⟨r', hr', ha⟩ := Option.bind_eq_some_iff.1 ha
        obtain rfl := Option.some.inj (hr.symm.trans hr')
        obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 ha
        exact Bool.eq_false_iff.2 fun hb => calm ⟨a, List.mem_flatten.2 ⟨st, List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩, hb⟩
  · rcases fin with ⟨lt, tag, good⟩ | ⟨rfl, out, -⟩
    · exact ⟨lt, tag, good⟩
    · exact (out here).elim

theorem unit {e s : H.E} {b : Access Loc H.E .unit} (he : H.X.ev e = .unit s b) :
    ∃ (t : Thread k) (i u j : Nat) (x : Tree.Item) (b' : Access Loc Nat .unit) (y : Ev Loc), L.At t i x ∧ H.X.ev s = .own t (t, i) 0 y ∧ (x.recd.unit[u]?).bind (·[j]?) = some b' ∧
      (⟨b.fp, b.op.mapR (Protocol.name H)⟩ : Access Loc _ .unit) = ⟨b'.fp, b'.op.mapR (.unit t i u)⟩ ∧ Protocol.name H e = .unit t i u j := by
  have hn := Protocol.names H
  obtain ⟨t, i, u, j, r, b', hne, hr, hb, hs, hc⟩ := Prog.unit_name hn he
  obtain ⟨y, hy⟩ := Protocol.named_own hs
  obtain ⟨i', _, x, hi, hx, -, -⟩ := L.own hy
  obtain rfl := (Prod.mk.inj hi).2
  obtain rfl := Option.some.inj (hr.symm.trans hx.runs)
  exact ⟨t, i, u, j, x, b', y, hx, hy, hb, hc, hne⟩

/-- A meeting that has an action is one of the protocol's own. -/
theorem At.meets {L : Ledger h bs} {t : Thread k} {i : Nat} {x : Tree.Item} (hx : L.At t i x) {l : Loc} {o : Offer} {ins : Offers}
    (hm : Ev.meet l o ins ∈ x.recd.own.flatten) : l = .meet t.1 (wp t) full x.m ∧ x.act.meets = 1 ∧ ins = x.told.ins ∧ Rows (ln t) o := by
  have D := hx.does
  have K := hx.keeps
  generalize x.act = a at D K
  generalize L.due t i = s, L.due t (i+1) = s' at K
  cases K with
  | quiet q => exact ((q.2.2 D).1 _ hm).elim
  | handle => obtain ⟨_, e, -⟩ := D; rw [show x.recd = _ from e] at hm; simp at hm
  | fence => obtain ⟨_, e, -⟩ := D; rw [show x.recd = _ from e] at hm; simp at hm
  | meet g => obtain ⟨h1, h2, h3⟩ := g.offer D hm; exact ⟨h1, g.one, h2, h3⟩
  | init => obtain ⟨_, e, -⟩ := D; rw [show x.recd = _ from e] at hm; simp at hm
  | start =>
    obtain ⟨_, e, -⟩ := D
    rw [show x.recd = _ from e, Tree.meetRecord] at hm
    split at hm
    · simp [Tree.met, barEvs] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      exact ⟨rfl, rfl, rfl, Action.rows_plain (by decide +kernel)⟩
    · simp at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      exact ⟨rfl, rfl, rfl, Action.rows_plain (by decide +kernel)⟩
  | wait => obtain ⟨_, e, -⟩ := D; rw [show x.recd = _ from e] at hm; simp at hm
  | arrive g _ _ _ =>
    have := g.2.2 D
    split at this
    · obtain ⟨_, e⟩ := this; rw [e] at hm; simp at hm
    · obtain ⟨_, _, e, -⟩ := this; rw [e] at hm; simp at hm

/-- **Past a meeting, every lane has come to it.** -/
theorem met {t : Thread k} {q : Thread k × Nat} {n m : Nat} {b : H.E} {s : Strength Rd} {v : Val}
    (hb : H.X.ev b = .own t q n (.acc ⟨[.meet t.1 (wp t) full m], .read s (.wait (.reached 32)) v⟩)) {u : Thread k} (hc : u.1 = t.1) (hw : wp u = wp t) :
    ∃ i x a p y, L.At u i x ∧ x.m = m ∧ x.act.meets = 1 ∧ H.X.ev a = .own u (u, i) p y ∧
      ∀ {i' p' j' o ins}, ownAt H.runs u i' p' j' = some (.meet (.meet t.1 (wp t) full m) o ins) → Rows (ln u) o := by
  have single : d.paired = false := by rw [H.setup.program]; rfl
  rw [← H.setup.peers t] at hb
  obtain ⟨_, -, -, a, ⟨i, p, s', v', ha, j, o, y, hm⟩, -⟩ := Warp.joined (.unpaired single) H.issued.1 H.graph H.covered H.ok hb
    (congrArg Fin.val hc) hw ((by decide : ∀ q : Fin 32, full.testBit q = true) _)
  obtain ⟨i', _, x, hi, hx, -, -⟩ := L.own ha
  obtain rfl := (Prod.mk.inj hi).2
  obtain ⟨r, hr, hm⟩ := Option.bind_eq_some_iff.1 hm
  obtain rfl := Option.some.inj (hr.symm.trans hx.runs)
  have mem {p j : Nat} {e : Ev Loc} (h : (x.recd.own[p]?).bind (·[j]?) = some e) : e ∈ x.recd.own.flatten := by
    obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    exact List.mem_flatten.2 ⟨st, List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩
  obtain ⟨h1, h2, -⟩ := hx.meets (mem hm)
  refine ⟨i, x, a, p, _, hx, (Loc.meet.inj h1).2.2.2.symm, h2, ha, fun {i' p' j' o' ins} h' => ?_⟩
  have e1 := (H.meet_index (i := i) (k' := p) (j := j) (by rw [ownAt, hr]; exact hm)).2.2
  have e2 := (H.meet_index h').2.2
  obtain ⟨r', hr', hm'⟩ := Option.bind_eq_some_iff.1 h'
  have less {i i' : Nat} {r : Rec} (hr : (H.runs u)[i]? = some r) (hm : ∃ l o ins, Warp.MeetR r l o ins) (lt : i < i') :
      meetIndex ((H.runs u).take i) < meetIndex ((H.runs u).take i') := by
    obtain ⟨xs, hxs⟩ : (H.runs u).take (i+1) <+: (H.runs u).take i' := (List.take_prefix_take_left (by omega))
    have : meetIndex ((H.runs u).take (i+1)) = meetIndex ((H.runs u).take i) + 1 := by
      rw [List.take_add_one, hr, meetIndex_append]
      simp only [Option.toList_some, meetIndex_cons, ite_eq_left hm]; rfl
    rw [← hxs, meetIndex_append]; omega
  obtain rfl : i = i' := by
    rcases Nat.lt_trichotomy i i' with lt | rfl | lt
    · have := less hr ⟨_, _, _, _, _, hm⟩ lt; omega
    · rfl
    · have := less hr' ⟨_, _, _, _, _, hm'⟩ lt; omega
  obtain rfl := Option.some.inj (hr.symm.trans hr')
  exact (hx.meets (mem hm')).2.2.2

/-- What the lanes offered to one that has met them. -/
theorem heard {t : Thread k} {i : Nat} {x : Tree.Item} (hx : L.At t i x) {n i' i'' p : Nat} {e : H.E} {y : Ev Loc} {s : Strength Rd} {v : Val} {o : Offer}
    (he : H.X.ev e = .own t (t, i) n y) (lt : i' < n)
    (wait : (x.recd.own[i']?).bind (·[p]?) = some (.acc ⟨[.meet t.1 (wp t) full x.m], .read s (.wait (.reached 32)) v⟩))
    (meet : (x.recd.own[i'']?).bind (·[0]?) = some (.meet (.meet t.1 (wp t) full x.m) o x.told.ins)) :
    ∀ q o, x.told.ins q = some o → Rows q o := by
  intro q o' hq
  obtain ⟨b, hb⟩ := H.earlier he (.inr ⟨rfl, lt⟩) (z := _) (by rw [ownAt, hx.runs]; exact wait)
  obtain ⟨t', _, _, _, _, hm, rfl⟩ := (H.issued.2.1 t i i'' 0 _ o _ (by rw [ownAt, hx.runs]; exact meet) q o').1 hq
  obtain ⟨h1, h2, -⟩ := H.meet_index hm
  obtain ⟨_, _, _, _, _, -, -, -, -, h3⟩ := L.met hb (u := t') (Fin.ext h1.symm) h2.symm
  exact h3 hm

/-- What an event is that touches an mbarrier, or the word of the first barrier. -/
inductive Deed (t : Thread k) (i : Nat) (x : Tree.Item) (e : H.E) : Prop
  | init {w : MbWord} {ws : List MbWord} (lead : wp t = 0 ∧ elected t) (now : (L.due t i).seeds = some (w :: ws))
      (next : (L.due t (i+1)).seeds = some ws) (ev : H.X.ev e = .own t (t, i) 0 (.acc ⟨mb t.1 w.off, .fresh w.initial⟩))
  | start (now : (L.due t i).seeds = some []) (next : (L.due t (i+1)).seeds = none)
      (name : Protocol.name H e = .own t i 2 0 ∨ Protocol.name H e = .own t i 3 0)
      (ev : (∃ v, H.X.ev e = .own t (t, i) 2 (.acc ⟨[.bar t.1 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 384 1) none v⟩)) ∨
        ∃ p v, H.X.ev e = .own t (t, i) 3 (.acc ⟨[.bar t.1 0], .read (.strong .acquire .cta) (.wait (.past p)) v⟩))
  | test {y : MbWord} {m : Nat} (tick : x.act.tick = some (.wait y m)) (name : Protocol.name H e = .own t i 0 0)
  | mark {op : MbOp} (tick : x.act.tick = some op) (name : Protocol.name H e = Protocol.position t i op)

theorem low {e : H.E} {l : Loc} (hl : H.X.In e l) (dirty : ¬Clean l) (hi : ¬H.X.IsInit e) : ∃ t i x, L.At t i x ∧ L.Deed t i x e := by
  have mem {α : Type} {xs : List (List α)} {p j : Nat} {e : α} (h : (xs[p]?).bind (·[j]?) = some e) : e ∈ xs.flatten := by
    obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    exact List.mem_flatten.2 ⟨st, List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩
  cases he : H.X.ev e with
  | init l v => exact (hi ⟨l, v, he⟩).elim
  | own t q p y =>
    obtain ⟨i, j, x, rfl, hx, hy, hn⟩ := L.own he
    have hl : l ∈ y.fp := by simpa [Exec.In, Exec.fp, he] using hl
    refine ⟨t, i, x, hx, ?_⟩
    have D := hx.does
    have K := hx.keeps
    generalize hs : L.due t i = s, hs' : L.due t (i+1) = s' at K
    generalize ha : x.act = a at D K
    cases K with
    | quiet q => exact (dirty (Mild.clean ((q.2.2 D).1 _ (mem hy)) l hl)).elim
    | handle =>
      obtain ⟨_, e, -⟩ := D
      rw [show x.recd = _ from e] at hy
      have := mem hy; simp at this; subst this
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 (show l ∈ handle t.1 from hl)
      exact (dirty (clean_sm (Nat.le_add_right ..))).elim
    | fence =>
      obtain ⟨_, e, -⟩ := D
      rw [show x.recd = _ from e] at hy
      have := mem hy; simp at this; subst this; simp [Ev.fp] at hl
    | meet g =>
      rcases g.clean D hy with c | ⟨⟨i', lt, s, v, hw⟩, ⟨i'', o, hm⟩, c⟩
      · exact (dirty (Beat.Grade.clean c l hl)).elim
      · exact (dirty (Beat.Grade.clean (c (L.heard hx he lt hw hm)) l hl)).elim
    | init g =>
      obtain ⟨_, e, -⟩ := D
      rw [show x.recd = _ from e] at hy
      obtain ⟨rfl, rfl⟩ : p = 0 ∧ y = _ := alone (by simp) hy (n' := 0) (j' := 0) rfl
      exact .init g (by rw [hs]) (by rw [hs']) he
    | start =>
      obtain ⟨_, e, -⟩ := D
      rw [show x.recd = _ from e, Tree.meetRecord] at hy
      split at hy
      · rcases p with _ | _ | _ | _ | p <;> rcases j with _ | _ | j <;> simp [Tree.met, barEvs] at hy <;> subst hy
        · exact (dirty (by simp [Ev.fp] at hl; subst hl; trivial)).elim
        · exact (dirty (by simp [Ev.fp] at hl; subst hl; trivial)).elim
        · exact (dirty (by simp [Ev.fp] at hl; subst hl; trivial)).elim
        · exact .start (by rw [hs]) (by rw [hs']) (.inl hn) (.inl ⟨_, he⟩)
        · exact .start (by rw [hs]) (by rw [hs']) (.inr hn) (.inr ⟨_, _, he⟩)
      · have := mem hy; simp at this
        rcases this with rfl | rfl <;> simp [Ev.fp] at hl
        subst hl; exact (dirty trivial).elim
    | wait =>
      obtain ⟨_, e, -⟩ := D
      rw [show x.recd = _ from e] at hy
      rcases p with _ | _ | p <;> rcases j with _ | j <;> simp at hy
      · exact .test (by rw [ha]) hn
      · exact .mark (op := .wait _ _) (by rw [ha]) hn
    | arrive g _ _ _ =>
      have G := g.2.2 D
      split at G
      · next hsig =>
        obtain ⟨_, e⟩ := G
        rw [e] at hy
        rcases p with _ | p <;> rcases j with _ | j <;> simp at hy
        exact .mark (by rw [ha]; exact g.1) (by rw [hn, Protocol.position, hsig])
      · obtain ⟨_, _, e, -⟩ := G
        rw [e] at hy
        have := mem hy; simp at this; subst this; simp [Ev.fp] at hl
  | unit s b =>
    obtain ⟨t, i, u, j, x, b', y, hx, hy, hb, hc, hn⟩ := L.unit he
    have hl : l ∈ b'.fp := by
      rw [← show b.fp = b'.fp from congrArg Access.fp hc]; simpa [Exec.In, Exec.fp, he] using hl
    refine ⟨t, i, x, hx, ?_⟩
    have D := hx.does
    have K := hx.keeps
    generalize hs : L.due t i = s, hs' : L.due t (i+1) = s' at K
    generalize ha : x.act = a at D K
    cases K with
    | quiet q => exact (dirty (Quiet.clean ((q.2.2 D).2 _ (mem hb)) l hl)).elim
    | handle => obtain ⟨_, e, -⟩ := D; rw [show x.recd = _ from e] at hb; simp at hb
    | fence => obtain ⟨_, e, -⟩ := D; rw [show x.recd = _ from e] at hb; simp at hb
    | meet g => exact (dirty (Quiet.clean (g.unit D _ (mem hb)) l hl)).elim
    | init g => obtain ⟨_, e, -⟩ := D; rw [show x.recd = _ from e] at hb; simp at hb
    | start => obtain ⟨_, e, -⟩ := D; rw [show x.recd = _ from e, Tree.meetRecord] at hb; split at hb <;> simp at hb
    | wait => obtain ⟨_, e, -⟩ := D; rw [show x.recd = _ from e] at hb; simp at hb
    | arrive g _ _ _ =>
      have G := g.2.2 D
      split at G
      · obtain ⟨_, e⟩ := G; rw [e] at hb; simp at hb
      · next hsig =>
        obtain ⟨_, _, -, -, -, h3⟩ := G
        rcases h3 _ _ _ hb with ⟨rfl, rfl⟩ | c
        · exact .mark (by rw [ha]; exact g.1) (by rw [hn, Protocol.position, hsig])
        · exact (dirty (Quiet.clean c l hl)).elim

theorem At.record {L : Ledger h bs} {t : Thread k} {i : Nat} {x : Tree.Item} (hx : L.At t i x) {op : MbOp} (tick : x.act.tick = some op) :
    Protocol.Record H t i op := by
  have D := hx.does
  have K := hx.keeps
  generalize ha : x.act = a at D K tick
  generalize L.due t i = s, L.due t (i+1) = s' at K
  cases K with
  | quiet q => rw [q.1] at tick; cases tick
  | meet g => rw [g.tick] at tick; cases tick
  | fence | init | start | handle => cases tick
  | wait =>
    cases tick
    obtain ⟨_, e, -⟩ := D
    exact ⟨_, hx.runs, _, _, by rw [show x.recd = _ from e]; rfl, by rw [show x.recd = _ from e]; rfl⟩
  | arrive g _ _ _ =>
    cases g.1.symm.trans tick
    have G := g.2.2 D
    unfold Protocol.Record
    split at G
    · next hs => obtain ⟨v, e⟩ := G; exact ⟨_, hx.runs, v, by simp only [hs]; rw [e]; rfl⟩
    · next hs => obtain ⟨_, v, -, -, h, -⟩ := G; exact ⟨_, hx.runs, v, by simp only [hs]; exact h⟩

end Ledger
end Paths
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Paths.Ledger.low
#print axioms Lachesis.GatedDelta.Paths.Ledger.met
