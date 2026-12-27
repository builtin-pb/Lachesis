import Kernels.GatedDelta.WordsKind
import Kernels.FA4Causal.Ring.Last

/-! # The five barriers of a block

A barrier's rounds are counted by what is still due to a warp: all the
warps that meet there have the same number of rounds ahead at the start.
What passes a wait follows each member's arrival in that round. -/

namespace Lachesis.GatedDelta
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded}

/-- The place of a warp among those that meet at the barrier. -/
def Bar.seat (z : Bar) (w : Nat) : Option Nat := match z with
  | .start => if w < 12 then some w else none
  | .alloc => if w ≤ 8 then some w else if w = 10 then some 9 else none
  | .inverse => if w < 4 then some w else none
  | .finish => if w < 8 then some w else none
  | .state => if 4 ≤ w ∧ w < 8 then some (w-4) else none

theorem Bar.seat_lt {z : Bar} {w s l : Nat} (h : z.seat w = some s) (hl : l < 32) : 32*s + l < z.size := by
  cases z <;> simp only [Bar.seat] at h <;> split_ifs at h <;> (try simp at h) <;> simp [Bar.size, Bar.count] <;> omega

theorem Bar.seat_inj {z : Bar} {w w' s : Nat} (h : z.seat w = some s) (h' : z.seat w' = some s) : w = w' := by
  cases z <;> simp only [Bar.seat] at h h' <;> split_ifs at h h' <;> (try simp at h h') <;> omega

theorem Bar.id_inj {z z' : Bar} (h : z.id = z'.id) : z = z' := by cases z <;> cases z' <;> first | rfl | exact absurd h (by decide)

/-- Only its members have the barrier ahead. -/
def Members (bs : Nat → Nat → List Beat) : Prop := ∀ c w z, w < 12 → .bar z ∈ bs c w → (z.seat w).isSome

namespace Paths
variable {P : Paths k d} {H : History k d} {h : ∀ t, P.Halt H t} {bs : Nat → Nat → List Beat}

namespace Ledger
variable (L : Ledger h bs) {t u : Thread k} {i i' : Nat} {x y : Tree.Item} {z : Bar}

/-- How often the barrier is ahead of record `i`. -/
def ahead (t : Thread k) (z : Bar) (i : Nat) : Nat := (L.due t i).beats.count (.bar z)

/-- What is due becomes less. -/
theorem suffix (lt : i ≤ i') (le : i' ≤ (h t).pre.length) : (L.due t i').beats <:+ (L.due t i).beats := by
  obtain ⟨p, e, -, -⟩ := L.done (t := t) (i := i) (lt.trans le)
  induction i', lt using Nat.le_induction with
  | base => exact List.suffix_rfl
  | succ n hn ih =>
    refine .trans ?_ (ih (by omega))
    rcases L.whole (t := t) (i := n) (by omega) with ⟨-, e⟩ | ⟨x, hx, -⟩
    · rw [e]
    · have K := hx.keeps
      generalize x.act = a at K
      generalize L.due t n = s, L.due t (n+1) = s' at K
      cases K with
      | arrive _ _ _ last => rcases last with rfl | ⟨-, rfl⟩ <;> simp
      | _ => simp

theorem ahead_le (lt : i ≤ i') (le : i' ≤ (h t).pre.length) : L.ahead t z i' ≤ L.ahead t z i := (L.suffix lt le).sublist.count_le _

variable {L} in
theorem Special.ahead (s : L.Special t i x (.bar z)) : L.ahead t z i = L.ahead t z (i+1) + 1 := by
  rw [Ledger.ahead, s.now, List.count_cons_self]; rfl

/-- The record of a round of the barrier that is no longer ahead. -/
theorem round {n : Nat} : ∀ {i : Nat}, i ≤ (h t).pre.length → L.ahead t z i ≤ n → n < L.ahead t z 0 →
    ∃ j < i, ∃ x, L.At t j x ∧ x.Good ∧ L.Special t j x (.bar z) ∧ L.ahead t z j = n+1 := by
  intro i
  induction i with
  | zero => intro _ h1 h2; omega
  | succ i ih =>
    intro le h1 h2
    by_cases h3 : L.ahead t z i ≤ n
    · obtain ⟨j, lt, r⟩ := ih (by omega) h3 h2; exact ⟨j, by omega, r⟩
    rcases L.whole (t := t) (i := i) (by omega) with ⟨-, e⟩ | ⟨x, hx, -, good⟩
    · rw [Ledger.ahead, e] at h1; exact (h3 h1).elim
    have sp : L.Special t i x (.bar z) := by
      by_cases one : x.act.meets = 1
      · rcases hx.special L one with ⟨b, sp⟩ | ⟨bs', e1, e2, -⟩
        · by_cases e : b = .bar z
          · exact e ▸ sp
          · rw [Ledger.ahead, sp.now, List.count_cons_of_ne e] at h3; exact (h3 h1).elim
        · rw [Ledger.ahead, e1, List.count_cons_of_ne (by simp)] at h3; rw [Ledger.ahead, e2] at h1; exact (h3 h1).elim
      · exfalso
        have K := hx.keeps
        unfold Ledger.ahead at h1 h3
        generalize x.act = a at K one
        generalize L.due t i = s, L.due t (i+1) = s' at K h1 h3
        cases K with
        | quiet => exact h3 h1
        | meet g => exact one g.one
        | start => exact one rfl
        | wait => rw [List.count_cons_of_ne (by simp)] at h3; exact h3 h1
        | arrive _ _ _ last =>
          rcases last with rfl | ⟨-, rfl⟩
          · exact h3 h1
          · rw [List.count_cons_of_ne (by simp)] at h3; exact h3 h1
        | _ => exact h3 h1
    exact ⟨i, by omega, x, hx, good, sp, by have := sp.ahead; omega⟩

/-- A lane's arrival at the barrier, and its wait. -/
def arrival (z : Bar) (c : Nat) (x : Tree.Item) : Ev Loc :=
  .acc ⟨[.bar c z.id], .rmw (.strong (.relaxed, .release) .cta) (.bar (z.count, none) 0 z.size 1) none (x.told.own 2)⟩
def passage (z : Bar) (c : Nat) (x : Tree.Item) : Ev Loc :=
  .acc ⟨[.bar c z.id], .read (.strong .acquire .cta) (.wait (.past (x.told.own 2).phase)) (x.told.own 3)⟩

/-- Thread `t` of block `c` is at the barrier at record `i`, for the round `m`. -/
structure Turn (z : Bar) (c : Nat) (m : Nat) (t : Thread k) (i : Nat) (x : Tree.Item) : Prop where
  blk : (t.1 : Nat) = c
  at_ : L.At t i x
  special : L.Special t i x (.bar z)
  round : L.ahead t z i + m = L.ahead t z 0

def plan (z : Bar) (c : Nat) : Plan Unit H.E where
  dom _ := True
  mode _ := .bar z.count z.size
  arr _ m p a := ∃ t i x, L.Turn z c m t i x ∧ (∃ s, z.seat (wp t) = some s ∧ 32*s + ln t = p) ∧ H.X.ev a = .own t (t, i) 2 (arrival z c x)
  wait _ m a := ∃ t i x, (∃ n, m = n + 1 ∧ L.Turn z c n t i x) ∧ H.X.ev a = .own t (t, i) 3 (passage z c x)

variable {L} in
theorem Special.own (s : L.Special t i x (.bar z)) : ∃ pc arg, x.recd = ⟨Tree.met t x.m pc arg false x.told ++ [[arrival z t.1 x], [passage z t.1 x]], []⟩ := by
  obtain ⟨pc, arg, v, -, e⟩ := s.recd
  exact ⟨pc, arg, e⟩

theorem at_barrier {e : H.E} {c : Nat} (hl : H.X.In e (.bar c z.id)) (hi : ¬H.X.IsInit e) : ∃ t i x, (t.1 : Nat) = c ∧ L.At t i x ∧ L.Special t i x (.bar z) ∧
    (H.X.ev e = .own t (t, i) 2 (arrival z c x) ∨ H.X.ev e = .own t (t, i) 3 (passage z c x)) := by
  obtain ⟨t, i, x, hx, K⟩ := L.kind hi
  refine ⟨t, i, x, ?_⟩
  have no {c' o : Nat} (h : Loc.bar c z.id ∈ mb c' o) : False := by obtain ⟨_, _, h⟩ := mb_mem.1 h; cases h
  cases K with
  | own ev is =>
    rename_i y
    rw [Exec.In, Exec.fp, ev] at hl
    cases y with
    | acc => exact (is.2.calm hl nofun).elim
    | meet => exact is.elim
    | _ => simp [Ev.fp] at hl
  | unit ev from_ is => rw [Exec.In, Exec.fp, ev] at hl; exact (is.2.calm hl nofun).elim
  | meet ev is =>
    rw [Exec.In, Exec.fp, ev] at hl
    obtain ⟨_, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ := is <;> simp [Ev.fp] at hl
  | handle _ _ _ ev => rw [Exec.In, Exec.fp, ev] at hl; obtain ⟨_, -, e⟩ := List.mem_map.1 hl; cases e
  | seed _ ev => rw [Exec.In, Exec.fp, ev] at hl; exact (no hl).elim
  | test tick hn => obtain ⟨_, ev⟩ := (hx.record tick).test hn; rw [Exec.In, Exec.fp, ev] at hl; exact (no hl).elim
  | mark tick hn => rw [Exec.In, fp_mark (hx.record tick) hn] at hl; exact (no hl).elim
  | @tail b p y is ev at_ =>
    obtain ⟨j, v, hy, -⟩ := at_
    rw [Exec.In, Exec.fp, ev] at hl
    have mem : y ∈ (b.tail t x.m x.told v).flatten := by
      obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hy
      exact List.mem_flatten.2 ⟨st, List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩
    cases b with
    | bar z' =>
      have : t.1.val = c ∧ z'.id = z.id := by
        simp only [Beat.tail, barEvs, ite_true] at mem
        simp at mem
        rcases mem with rfl | rfl <;> · have := List.mem_singleton.1 hl; simp only [Loc.bar.injEq] at this; exact ⟨this.1.symm, this.2.symm⟩
      obtain ⟨hc, hz⟩ := this
      obtain rfl := Bar.id_inj hz
      subst hc
      refine ⟨rfl, hx, is, ?_⟩
      rcases p with _ | _ | p <;> rcases j with _ | j <;> simp [Beat.tail, barEvs] at hy
      · subst hy; exact .inl ev
      · subst hy; exact .inr ev
    | take =>
      simp only [Beat.tail, Tree.allocTail] at mem
      split at mem <;> simp at mem
      · rcases mem with rfl | rfl | rfl | rfl | rfl
        · simp [Ev.fp] at hl
        · simp only [Ev.fp] at hl; obtain ⟨_, _, _, _, e⟩ := mem_rectangle.1 hl; cases e
        · obtain ⟨_, -, e⟩ := List.mem_map.1 hl; cases e
        · simp [Ev.fp] at hl
        · simp [Ev.fp] at hl
      · subst mem; simp [Ev.fp] at hl
    | free =>
      simp only [Beat.tail] at mem
      split at mem <;> simp at mem
      rcases mem with rfl | rfl
      · simp [Ev.fp] at hl
      · simp only [Ev.fp] at hl; obtain ⟨_, _, _, _, e⟩ := mem_rectangle.1 hl; cases e
    | give => simp only [Beat.tail] at mem; split at mem <;> simp at mem; subst mem; simp [Ev.fp] at hl
    | regs => simp [Beat.tail] at mem; subst mem; simp [Ev.fp] at hl
    | _ => simp [Beat.tail] at mem

/-- A stage of one event has it once. -/
theorem stage_one {r : Rec} {p : Nat} {y y₁ y₂ : Ev Loc} {a b : H.E} (hr : (H.runs t)[i]? = some r) (hs : r.own[p]? = some [y])
    (ha : H.X.ev a = .own t (t, i) p y₁) (hb : H.X.ev b = .own t (t, i) p y₂) : a = b := by
  have go {a : H.E} {y₁ : Ev Loc} (ha : H.X.ev a = .own t (t, i) p y₁) : Protocol.name H a = .own t i p 0 := by
    obtain ⟨i', j, e, hn, hj⟩ := Prog.own_name (Protocol.names H) ha
    obtain rfl := (Prod.mk.inj e).2
    obtain ⟨r', hr', hj⟩ := Option.bind_eq_some_iff.1 hj
    obtain rfl := Option.some.inj (hr.symm.trans hr')
    rw [hs] at hj
    cases j with
    | zero => exact hn
    | succ j => simp at hj
  exact Protocol.name_inj H ((go ha).trans (go hb).symm)

variable {L} in
theorem Turn.same {c m m' : Nat} (T : L.Turn z c m t i x) (T' : L.Turn z c m' t i' y) (e : m = m') : i = i' := by
  subst e
  have go {i i' x y} (T : L.Turn z c m t i x) (T' : L.Turn z c m t i' y) (lt : i < i') : False := by
    have := T.special.ahead
    have := L.ahead_le (z := z) (show i+1 ≤ i' from lt) T'.at_.le
    have := T.round; have := T'.round
    omega
  rcases Nat.lt_trichotomy i i' with lt | e | lt
  · exact (go T T' lt).elim
  · exact e
  · exact (go T' T lt).elim

variable {L} in
theorem Turn.seat (fit : Members bs) {c m : Nat} (T : L.Turn z c m t i x) : ∃ s, z.seat (wp t) = some s := by
  have : Beat.bar z ∈ (L.due t 0).beats := (L.suffix (Nat.zero_le _) T.at_.le).subset (by rw [T.special.now]; exact .head _)
  rw [L.first] at this
  exact Option.isSome_iff_exists.1 (fit _ _ _ (H.setup.wp_lt t) this)

/-- What the events at a barrier's word are. -/
theorem bar_use (fit : Members bs) {e : H.E} {c : Nat} (hl : H.X.In e (.bar c z.id)) (hi : ¬H.X.IsInit e) :
    (∃ m p, (L.plan z c).arr () m p e) ∨ ∃ m, (L.plan z c).wait () m e := by
  obtain ⟨t, i, x, hc, hx, sp, ev⟩ := L.at_barrier hl hi
  have T : L.Turn z c (L.ahead t z 0 - L.ahead t z i) t i x := ⟨hc, hx, sp, by have := L.ahead_le (z := z) (Nat.zero_le i) hx.le; omega⟩
  rcases ev with ev | ev
  · obtain ⟨s, hs⟩ := T.seat fit
    exact .inl ⟨_, _, t, i, x, T, ⟨s, hs, rfl⟩, ev⟩
  · exact .inr ⟨_, t, i, x, ⟨_, rfl, T⟩, ev⟩

theorem bar_rules (fit : Members bs) (c : Nat) : (L.plan z c).Rules H.X := by
  have who {t t' : Thread k} {s : Nat} (hc : (t.1 : Nat) = c) (hc' : (t'.1 : Nat) = c) (hs : z.seat (wp t) = some s) (hs' : z.seat (wp t') = some s) (e : ln t = ln t') : t = t' := by
    have := Bar.seat_inj hs hs'
    refine Prod.ext (Fin.ext (hc.trans hc'.symm)) (Fin.ext ?_)
    unfold wp at this; unfold ln at e; omega
  have lt (t : Thread k) : ln t < 32 := Nat.mod_lt _ (by decide)
  have arr {a m p} (h : (L.plan z c).arr () m p a) : ∃ t q x, H.X.ev a = .own t q 2 (arrival z c x) := by obtain ⟨t, i, x, -, -, e⟩ := h; exact ⟨t, _, x, e⟩
  have wait {a m} (h : (L.plan z c).wait () m a) : ∃ t q x, H.X.ev a = .own t q 3 (passage z c x) := by obtain ⟨t, i, x, -, e⟩ := h; exact ⟨t, _, x, e⟩
  refine ⟨H.graph.finite_noninitial, fun _ _ => trivial, fun _ => trivial, fun _ => trivial, fun _ => show 0 < z.size by cases z <;> decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => by simp [Ledger.plan, Mode.named] at h⟩
  · rintro ⟨⟩ -
    obtain ⟨z0, hz⟩ := H.initial (.bar c z.id)
    have fz (l : Loc) : H.X.In z0 l ↔ l = .bar c z.id := by simp [Exec.In, Exec.fp, hz]
    refine ⟨z0, ⟨_, (fz _).2 rfl⟩, by simp [Exec.Writes, hz], by simp [Exec.Reads, Exec.acc?, hz], ?_, ?_, fun _ _ _ _ _ _ => .inl ⟨_, _, hz⟩, ?_, ?_, ?_⟩
    · simp [Exec.wv, hz, Ledger.plan, Mode.state, KLaunch.prog, KLaunch.init, Loc.init]
    · intro a _ ha ⟨l, h1, h2⟩
      obtain rfl := (fz l).1 h2
      by_cases hi : H.X.IsInit a
      · obtain ⟨l', v', ha'⟩ := id hi
        obtain rfl : Loc.bar c z.id = l' := by simpa [Exec.In, Exec.fp, ha'] using h1
        exact .inr (.inl (H.graph.init_unique ha' hz))
      rcases L.bar_use fit h1 hi with h | ⟨m, h⟩
      · exact .inr (.inr h)
      · obtain ⟨_, _, _, e⟩ := wait h; simp [Exec.Writes, Exec.acc?, e, passage, _root_.Lachesis.Op.writes] at ha
    · rintro a ⟨m, p, h⟩ l
      obtain ⟨_, _, _, e⟩ := arr h; rw [fz]; simp [Exec.In, Exec.fp, e, arrival, Ev.fp]
    · rintro a ⟨m, h⟩ l
      obtain ⟨_, _, _, e⟩ := wait h; rw [fz]; simp [Exec.In, Exec.fp, e, passage, Ev.fp]
    · rintro a ⟨m, p, h⟩ b _ hr ho hf hi
      obtain ⟨_, _, _, e⟩ := arr h
      have hb := (hf _).2 ((fz _).2 rfl)
      refine .inr ⟨by simp [Exec.obj, Exec.acc?, e, arrival, _root_.Lachesis.Op.obj, Upd.obj], ?_, fun l => ?_⟩
      · rcases L.bar_use fit hb hi with ⟨m, p, h⟩ | ⟨m, h⟩
        · obtain ⟨_, _, _, e⟩ := arr h; simp [Exec.obj, Exec.acc?, e, arrival, _root_.Lachesis.Op.obj, Upd.obj]
        · obtain ⟨_, _, _, e⟩ := wait h; simp [Exec.obj, Exec.acc?, e, passage, _root_.Lachesis.Op.obj, Cond.obj]
      · rw [hf l, fz]; simp [Exec.In, Exec.fp, e, arrival, Ev.fp]
  · rintro ⟨⟩ m p a ⟨t, i, x, T, ⟨s, hs, rfl⟩, -⟩; exact Bar.seat_lt hs (lt t)
  · rintro ⟨⟩ m p a a' ⟨t, i, x, T, ⟨s, hs, rfl⟩, e⟩ ⟨t', i', x', T', ⟨s', hs', e2⟩, e'⟩
    have := lt t; have := lt t'
    obtain rfl : s = s' := by omega
    obtain rfl := who T.blk T'.blk hs hs' (by omega)
    obtain rfl := T.same T' rfl
    exact stage_one T.at_.runs (by obtain ⟨_, _, r⟩ := T.special.own; rw [r]; rfl) e e'
  · rintro ⟨⟩ m p m' p' a ⟨t, i, x, T, ⟨s, hs, rfl⟩, e⟩ ⟨t', i', x', T', ⟨s', hs', rfl⟩, e'⟩
    have e := e.symm.trans e'
    simp only [Event.own.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, ⟨-, rfl⟩, -⟩ := e
    have := T.round; have := T'.round
    rw [hs] at hs'; cases hs'
    exact ⟨by omega, rfl⟩
  · rintro ⟨⟩ m p a h
    obtain ⟨_, _, _, e⟩ := arr h
    exact ⟨.thread, _, none, _, by rw [Exec.acc?, e]; rfl, trivial⟩
  · rintro ⟨⟩ m q ⟨t, i, x, ⟨n, rfl, T⟩, e⟩
    obtain ⟨pc, arg, r⟩ := T.special.own
    obtain ⟨s, hs⟩ := T.seat fit
    obtain ⟨a, ha⟩ := H.earlier e (.inr ⟨rfl, show 2 < 3 by decide⟩) (n := 2) (j := 0) (z := arrival z c x) (by rw [ownAt, T.at_.runs, r, T.blk]; rfl)
    have hrv : H.X.rv a = x.told.own 2 := by simp [Exec.rv, Exec.acc?, ha, arrival, _root_.Lachesis.Op.rv?]
    refine .inr ⟨rfl, n, _, a, rfl, ⟨t, i, x, T, ⟨s, hs, rfl⟩, ha⟩, ?_, ?_⟩
    · exact H.ok.base_cause (CausalPo.ordinary (H.po ha e (.inr ⟨rfl, by decide⟩)) (by simp [Exec.tcgen05, ha, arrival]) (by simp [Exec.tcgen05, e, passage])).base
        (proxy_own ha (by simp [arrival])) (proxy_own e (by simp [passage]))
    · rw [hrv]; exact ⟨_, _, _, _, _, _, e⟩
  · rintro ⟨⟩ m p a ⟨t, i, x, T, ⟨s, hs, rfl⟩, e⟩ -
    obtain ⟨j, lt, y, hy, -, sp, eq⟩ := L.round (z := z) (n := L.ahead t z i) T.at_.le le_rfl (by have := T.round; omega)
    obtain ⟨pc, arg, r⟩ := sp.own
    obtain ⟨q, hq⟩ := H.earlier e (.inl lt) (n := 3) (j := 0) (z := passage z c y) (by rw [ownAt, hy.runs, r, T.blk]; rfl)
    refine ⟨q, ⟨t, j, y, ⟨m, rfl, T.blk, hy, sp, by have := T.round; omega⟩, hq⟩, ?_⟩
    exact .single (.inl (.inl ⟨.inl (by simp [Exec.blocks, Exec.acc?, hq, passage, _root_.Lachesis.Op.blocks]), H.po hq e (.inl lt), .inl (by simp [Exec.acq, Exec.acc?, hq, passage, _root_.Lachesis.Op.acq])⟩))

end Ledger
end Paths
end Lachesis.GatedDelta
