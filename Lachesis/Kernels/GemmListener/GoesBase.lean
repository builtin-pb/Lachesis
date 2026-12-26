import Kernels.GemmListener.GoesTime
import Proofs.Kit.One
import Proofs.Kit.Protocol.Prefix

/-! # The first wait of a stall, and how far everyone else has come -/

namespace Lachesis.GemmListener
open Front Exec

variable {k : KLaunch} {d : KDecoded}

/-- In which order the waits of one record come. -/
def sub (j : Nat) : Op Empty .thread → Nat
  | .read _ (.wait (.reached n)) _ => if n = 32 then 0 else 5
  | .read _ (.wait (.cmp .eq ..)) _ => if j = 4 then 2 else 4
  | .read _ (.wait (.cmp ..)) _ => 3
  | _ => 1
theorem sub_le (j : Nat) (op : Op Empty .thread) : sub j op ≤ 5 := by unfold sub; split <;> (try split) <;> omega

/-- Something of the record stands before its waits. -/
theorem Did.late {c w l p m j n : Nat} {act : Act} {q : St} {r : Rec} {m' : Nat} {q' : St} {a : Access Loc Empty .thread} (h : Did k d c w l p m act q r m' q') (h0 : q.ptr = 0) (ha : (r.own[j]?).bind (·[n]?) = some (.acc a)) (hb : a.op.blocks = true) :
    0 < j ∧ ∃ y, (r.own[0]?).bind (·[0]?) = some y := by
  have one {y : Ev Loc} (hy : (([[y]] : List (List (Ev Loc)))[j]?).bind (·[n]?) = some (.acc a)) (hn : ∀ a, y = .acc a → a.op.blocks = false) : False := by
    rcases j with _ | j <;> rcases n with _ | n <;> simp at hy
    rw [hn _ hy] at hb; cases hb
  have two {st : List (Ev Loc)} (hy : (([st] : List (List (Ev Loc)))[j]?).bind (·[n]?) = some (.acc a)) (hn : ∀ a, Ev.acc a ∈ st → a.op.blocks = false) : False := by
    rcases j with _ | j <;> simp at hy
    rw [hn _ (List.mem_of_getElem? hy)] at hb; cases hb
  have three {st : List (Ev Loc)} {rest : List (List (Ev Loc))} {y : Ev Loc} {st' : List (Ev Loc)} (hs : st = y :: st') (ha : ((st :: rest)[j]?).bind (·[n]?) = some (.acc a)) (hn : ∀ a, Ev.acc a ∈ st → a.op.blocks = false) :
      0 < j ∧ ∃ y, ((st :: rest)[0]?).bind (·[0]?) = some y := by
    refine ⟨?_, y, by simp [hs]⟩
    rcases j with _ | j
    · simp at ha; rw [hn _ (List.mem_of_getElem? ha)] at hb; cases hb
    · omega
  cases h
  case loose hp _ _ _ => exact absurd h0 hp
  case load => exact (two ha fun a h => by simp at h).elim
  case ask => exact (two ha fun a h => by simp at h).elim
  case commit => exact (two ha fun a h => by simp at h).elim
  case mma => exact (two ha fun a h => by simp at h).elim
  case cols => exact (two ha fun a h => by obtain ⟨p, -, h⟩ := List.mem_map.1 h; cases h; rfl).elim
  case put => exact (two ha fun a h => by obtain ⟨p, -, h⟩ := List.mem_map.1 h; cases h; rfl).elim
  all_goals first
    | (refine three rfl ha fun a h => ?_; simp at h <;> (subst h; rfl); done)
    | (refine (one ha fun a h => ?_).elim; cases h <;> rfl)

namespace World
variable {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {D : E → Prop} (W : World k d {e // D e})

/-- `b` waits, at stage `j` of thread `t`'s `i`-th record, which is entry `x`'s. -/
structure Halt (G : Exec (ids (Thread k) Nat Nat Loc) E) (t : Thread k) (i : Nat) (x : Entry) (j : Nat) (a : Access Loc Empty .thread) (b : E) : Prop where
  waits : G.WaitsAt D b
  ev : G.ev b = .own t (t, i) j (.acc a)
  what : (∃ (r : Rec) (n : Nat), W.Rcd t i x r ∧ (r.own[j]?).bind (·[n]?) = some (.acc a)) ∨ x.act.isMeet = true ∧ (∃ s v, a = ⟨[.meet t.1 (wp t) full x.m], .read s (.wait (.reached 32)) v⟩) ∧
    ∃ e j' s v, W.H.ev e = .own t (t, i) j' (.acc ⟨[.meet t.1 (wp t) full x.m], .rmw s .rendezvousArrive none v⟩)
  tag : W.tag t i = some x
  mem : x ∈ W.prog t
  does : Does t x
  /-- What stands before it in its record, and before its record on the list, is done. -/
  done : ∀ {r : Rec} {j' n' : Nat} {y : Ev Loc}, (W.runs t)[i]? = some r → j' < j → (r.own[j']?).bind (·[n']?) = some y → ∃ e, W.H.ev e = .own t (t, i) j' y
  past : ∀ x' ∈ W.prog t, Does t x' → x'.lt x → ∃ (i' : Nat) (r' : Rec), W.Over t i' x' r'

/-- When it waits. -/
def rank (t : Thread k) (x : Entry) (j : Nat) (a : Access Loc Empty .thread) : Nat := 8 * tau k (rk k t.1) (wp t) x + sub j a.op

variable {W} (R : W.Right) (S : W.Stall G) {t u : Thread k} {i j : Nat} {x y : Entry} {a : Access Loc Empty .thread} {b : E}

theorem blocks_own {r : Thread k × Nat} (h : G.ev b = .own t r j (.acc a)) (hb : G.blocks b) : a.op.blocks = true := by
  obtain ⟨fp, op⟩ := a
  cases op with
  | read s u v => cases u <;> first | rfl | (simp [Exec.blocks, acc?, h, Op.mapR, Op.blocks] at hb)
  | rmw s u b v => rcases b with _ | b <;> [skip; cases b] <;> first | rfl | (simp [Exec.blocks, acc?, h, Op.mapR, Op.blocks] at hb)
  | _ => simp [Exec.blocks, acc?, h, Op.mapR, Op.blocks] at hb

include S in
theorem halt (hb : G.WaitsAt D b) : ∃ t i x j a, W.Halt G t i x j a b := by
  obtain ⟨t, i, x, r, j, n, a, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := S.wait hb
  exact ⟨t, i, x, j, a, hb, h1, h4.imp_left fun h => ⟨r, n, h, h5⟩, h2, h6, h7, fun hr hj hy => by rw [h3] at hr; cases hr; exact h8 hj hy, fun x' hx' hd hl => (h9 x' hx' hd hl).imp fun _ => .imp fun _ => And.right⟩

/-- Something of its record is done. -/
theorem Halt.do_ (h : W.Halt G t i x j a b) : ∃ j' y e, W.Do t i x j' y e := by
  rcases h.what with ⟨r, n, hr, hn⟩ | ⟨-, -, e, j', s, v, he⟩
  · obtain ⟨m, hd⟩ := hr.did
    obtain ⟨h0, y, hy⟩ := hd.late hr.ptr hn (blocks_own h.ev h.waits.2.1)
    obtain ⟨e, he⟩ := h.done hr.rec_ h0 hy
    exact ⟨_, _, e, h.tag, he⟩
  · exact ⟨_, _, e, h.tag, he⟩

theorem tri (hx : x ∈ W.prog t) (hy : y ∈ W.prog t) : x.lt y ∨ x = y ∨ y.lt x := by
  obtain ⟨n1, g1, rfl⟩ := List.mem_iff_getElem.1 hx
  obtain ⟨n2, g2, rfl⟩ := List.mem_iff_getElem.1 hy
  have hp := acts_lt (k := k) (c := t.1) (w := wp t) (l := ln t) (W := el t) (a := W.ans (clu t)) (V := W.sq (clu t)) W.set.host.depth.1
  rcases Nat.lt_trichotomy n1 n2 with h | h | h
  · exact .inl (List.pairwise_iff_getElem.1 hp _ _ g1 g2 h)
  · subst h; exact .inr (.inl rfl)
  · exact .inr (.inr (List.pairwise_iff_getElem.1 hp _ _ g2 g1 h))

/-- The first wait of all. -/
structure Least (W : World k d {e // D e}) (G : Exec (ids (Thread k) Nat Nat Loc) E) (t : Thread k) (i : Nat) (x : Entry) (j : Nat) (a : Access Loc Empty .thread) (b : E) : Prop extends W.Halt G t i x j a b where
  least : ∀ {t' i' x' j' a' b'}, W.Halt G t' i' x' j' a' b' → rank t x j a ≤ rank t' x' j' a'

include S in
theorem least : ∃ t i x j a b, W.Least G t i x j a b := by
  classical
  have hex : ∃ n t i x j a b, W.Halt G t i x j a b ∧ rank t x j a = n := by
    obtain ⟨b, hb⟩ := S.some_
    obtain ⟨t, i, x, j, a, h⟩ := halt S hb
    exact ⟨_, t, i, x, j, a, b, h, rfl⟩
  obtain ⟨t, i, x, j, a, b, h, hn⟩ := Nat.find_spec hex
  exact ⟨t, i, x, j, a, b, h, fun h' => hn ▸ Nat.find_min' hex ⟨_, _, _, _, _, _, h', rfl⟩⟩

include S in
/-- **Who waits no sooner has come as far**: a thread is past an entry whose time is not after the first wait's, or waits there no sooner. -/
theorem Least.reach (h : W.Least G t i x j a b) (hu : clu u = clu t) (hy : y ∈ W.prog u) (hd : Does u y) (ht : 8 * tau k (rk k u.1) (wp u) y ≤ rank t x j a) :
    (∃ i r, W.Over u i y r) ∨ ∃ i' j' a' b', W.Halt G u i' y j' a' b' ∧ rank t x j a ≤ rank u y j' a' := by
  obtain ⟨j0, y0, e0, D0⟩ := h.do_
  rcases S.rest u ⟨t, e0, _, _, _, hu.symm, D0.ev⟩ with ⟨b', r, j', a', hb', he⟩ | hall
  · obtain ⟨t', i', x', j', a', h'⟩ := halt S hb'
    obtain rfl : u = t' := by have := he.symm.trans h'.ev; cases this; rfl
    rcases tri hy h'.mem with hl | rfl | hl
    · exact .inl (h'.past y hy hd hl)
    · exact .inr ⟨i', j', a', b', h', h.least h'⟩
    · exfalso
      have := tau_lt W.set.steps_pos h'.mem hy hl
      have := h.least h'
      have := sub_le j' a'.op
      unfold rank at *; omega
  · exact .inl (hall y hy hd)

include S in
theorem Least.over (h : W.Least G t i x j a b) (hu : clu u = clu t) (hy : y ∈ W.prog u) (hd : Does u y) (ht : tau k (rk k u.1) (wp u) y < tau k (rk k t.1) (wp t) x) : ∃ i r, W.Over u i y r := by
  rcases h.reach S hu hy hd (by unfold rank; omega) with h' | ⟨i', j', a', b', -, h'⟩
  · exact h'
  · have := sub_le j' a'.op; unfold rank at h'; omega

include R S in
/-- Who waits has done nothing behind it. -/
theorem Halt.stays (h : W.Halt G t i x j a b) {i' j' : Nat} {y' : Ev Loc} {e : {e // D e}} (D' : W.Do t i' y j' y' e) (hl : x.lt y) : False := by
  obtain ⟨j0, y0, e0, D0⟩ := h.do_
  have hlt := (R.order D0 D').2 hl
  exact h.waits.1 (S.whole.before S.hang _ _ e.2 (Prog.ExecutesUpTo.order S.whole.upTo h.ev (S.part.own_iff.1 D'.ev) (.inl hlt)))
end World
end Lachesis.GemmListener
