import Kernels.GatedDelta.HangStall
import Proofs.Kit.Warp.Answer

/-! # The meetings of a warp do not stop it

All lanes of a warp have the same ahead at the start. Of two lanes the
one with more ahead comes later to every meeting. So the lane with most
ahead waits at no meeting for the others to come. -/

namespace Lachesis.GatedDelta
open Front Flow Exec

variable {k : KLaunch} {d : KDecoded} {P : Paths k d} {bs : Nat → Nat → List Beat}

/-- What stands in a stage of a list of stages is in the list. -/
theorem staged {xs : List (List (Ev Loc))} {p j : Nat} {e : Ev Loc} (h : (xs[p]?).bind (·[j]?) = some e) : e ∈ xs.flatten := by
  obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  exact List.mem_flatten.2 ⟨st, List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩

namespace Paths.Ledger
variable {H : History k d} {h : ∀ t, P.Halt H t} (L : Paths.Ledger h bs) {t : Thread k} {i : Nat} {x : Tree.Item} {b : Beat} {r : List Beat}

variable {L} in
/-- An action takes at most one beat. -/
theorem At.fall (hx : L.At t i x) : (L.due t (i+1)).beats = (L.due t i).beats ∨ ∃ b, (L.due t i).beats = b :: (L.due t (i+1)).beats := by
  have K := hx.keeps
  generalize x.act = a at K
  generalize L.due t i = s, L.due t (i+1) = s' at K
  cases K with
  | arrive _ _ _ last => rcases last with rfl | ⟨-, rfl⟩; exacts [.inl rfl, .inr ⟨_, rfl⟩]
  | meet | start | wait => exact .inr ⟨_, rfl⟩
  | _ => exact .inl rfl

/-- What is no longer due has a record. -/
theorem passed (sub : b :: r <:+ (L.due t 0).beats) : ∀ {i : Nat}, i ≤ (h t).pre.length → (L.due t i).beats.length ≤ r.length →
    ∃ j < i, ∃ x, L.At t j x ∧ x.Good ∧ (L.due t j).beats = b :: r ∧ (L.due t (j+1)).beats = r := by
  intro i
  induction i with
  | zero => intro _ le; have := sub.length_le; simp at this; omega
  | succ i ih =>
    intro le less
    by_cases h3 : (L.due t i).beats.length ≤ r.length
    · obtain ⟨j, lt, r⟩ := ih (by omega) h3; exact ⟨j, by omega, r⟩
    rcases L.whole (t := t) (i := i) (by omega) with ⟨-, e⟩ | ⟨x, hx, -, good⟩
    · rw [e] at less; exact (h3 less).elim
    rcases hx.fall with e | ⟨b', e⟩
    · rw [e] at less; exact (h3 less).elim
    have hl := congrArg List.length e
    simp only [List.length_cons] at hl
    have e1 : (L.due t i).beats = b :: r := (List.suffix_of_suffix_length_le (L.suffix (Nat.zero_le _) (by omega)) sub (by simp only [List.length_cons]; omega)).eq_of_length
      (by simp only [List.length_cons]; omega)
    exact ⟨i, by omega, x, hx, good, e1, (List.cons.inj (e.symm.trans e1)).2⟩

variable {L} in
theorem At.one (hx : L.At t i x) (e : (L.due t i).beats = b :: (L.due t (i+1)).beats) (m : b.meets = true) : x.act.meets = 1 := by
  have := hx.keeps.meets
  unfold Due.meets at this
  rw [e, List.countP_cons_of_pos m] at this
  omega

variable {L} in
/-- A lane comes to the meeting before it waits for anything there, and waits for the others first. -/
theorem At.comes (hx : L.At t i x) (one : x.act.meets = 1) : ∃ q ≤ 1,
    (∃ s v, (x.recd.own[q]?).bind (·[1]?) = some (Ev.acc ⟨[Loc.meet t.1 (wp t) full x.m], .rmw s .rendezvousArrive none v⟩)) ∧
    ∀ {n j : Nat} {y : Access Loc Empty .thread}, (x.recd.own[n]?).bind (·[j]?) = some (Ev.acc y) → y.op.blocks = true →
      n = q+1 ∧ (∃ s v, y = ⟨[Loc.meet t.1 (wp t) full x.m], .read s (.wait (.reached 32)) v⟩) ∨ q+1 < n ∧ ∃ b, L.Special t i x b := by
  rcases hx.special L one with ⟨b, sp⟩ | ⟨bs', -, -, g⟩
  · obtain ⟨pc, arg, v, -, e⟩ := sp.recd
    refine ⟨0, by omega, ⟨_, _, by rw [e]; rfl⟩, fun {n j y} hy b => ?_⟩
    rw [e] at hy
    rcases n with _ | _ | n
    · rcases j with _ | _ | j <;> simp [Tree.met] at hy
      subst hy; simp [_root_.Lachesis.Op.blocks] at b
    · rcases j with _ | j <;> simp [Tree.met] at hy
      exact .inl ⟨rfl, _, _, hy.symm⟩
    · exact .inr ⟨by omega, _, sp⟩
  · obtain ⟨q, le, a, ⟨s, v, w⟩, all⟩ := g.comes hx.does (by obtain ⟨_, -, h⟩ := hx.does; exact h.imp_left (·.1))
    refine ⟨q, le, a, fun hy b => .inl ?_⟩
    obtain ⟨rfl, rfl⟩ := (all hy b).resolve_right fun c => c.2 rfl
    rw [w] at hy
    exact ⟨rfl, _, _, by simpa using hy.symm⟩

end Paths.Ledger

namespace Stall
variable {S : Stall k d} {h : ∀ t, P.Halt S.H t} {L : Paths.Ledger h bs} {t u : Thread k} {x : Tree.Item} {p j : Nat} {y : Access Loc Empty .thread} {b : S.E}

/-- What the thread did before it waited is done. -/
theorem Stuck.before (s : Stuck L t x p j y b) {i q n : Nat} {z : Ev Loc} (lt : i < (h t).pre.length ∨ i = (h t).pre.length ∧ q < p)
    (hz : ownAt S.runs t i q n = some z) : ∃ a : S.H.E, S.H.X.ev a = .own t (t, i) q z := by
  obtain ⟨e, he⟩ := S.ex.own_event hz
  exact ⟨⟨e, s.waits.2.2 e (S.ex.upTo.order he s.ev lt)⟩, S.ev_iff.2 he⟩

/-- A lane waits at a meeting, or at a word of the protocol. -/
theorem Stuck.where (s : Stuck L t x p j y b) : x.act.meets = 1 ∨ ∃ w m, x.act.tick = some (.wait w m) ∧ p = 1 ∧
    (L.due t (h t).pre.length).beats = .op (.wait w m) :: (L.due t ((h t).pre.length+1)).beats ∧
    y = ⟨mb t.1 w.off, .read (.strong .acquire .cta) (.wait (.parity (m % 2 == 0))) (x.told.own 1)⟩ := by
  by_cases one : x.act.meets = 1
  · exact .inl one
  have mem := staged s.own
  have own := s.own
  have bl := s.blocks
  have D := s.at_.does
  have K := s.at_.keeps
  generalize x.act = a at D K one
  generalize L.due t (h t).pre.length = s, L.due t ((h t).pre.length+1) = s' at K
  cases K with
  | quiet q => rw [((q.2.2 D).1 _ mem).quick] at bl; cases bl
  | meet g => exact (one g.one).elim
  | start => exact (one rfl).elim
  | fence | init | handle =>
    obtain ⟨_, e, -⟩ := D; rw [show x.recd = _ from e] at mem; simp at mem
    try (subst mem; simp [_root_.Lachesis.Op.blocks] at bl)
  | arrive g _ _ _ =>
    have G := g.2.2 D
    split at G
    · obtain ⟨_, e⟩ := G; rw [e] at mem; simp at mem; subst mem; simp [_root_.Lachesis.Op.blocks] at bl
    · obtain ⟨_, _, e, -⟩ := G; rw [e] at mem; simp at mem
  | wait =>
    obtain ⟨_, e, -⟩ := D; rw [show x.recd = _ from e] at own
    rcases p with _ | _ | p <;> rcases j with _ | j <;> simp at own
    · subst own; simp [_root_.Lachesis.Op.blocks] at bl
    · exact .inr ⟨_, _, rfl, rfl, rfl, own.symm⟩

/-- A stuck lane stands at a beat. -/
theorem Stuck.beat (s : Stuck L t x p j y b) : ∃ b', (L.due t (h t).pre.length).beats = b' :: (L.due t ((h t).pre.length+1)).beats ∧ (b'.meets = true ↔ x.act.meets = 1) := by
  rcases s.where with one | ⟨w, m, -, -, e, -⟩
  · rcases s.at_.special L one with ⟨b, sp⟩ | ⟨bs', e1, e2, -⟩
    · refine ⟨b, sp.now, by simp only [one, iff_true]; have := s.at_.keeps.meets; unfold Due.meets at this; rw [sp.now, List.countP_cons] at this; by_contra no; simp [no] at this; omega⟩
    · exact ⟨.meet, by rw [e1, e2], by simp [Beat.meets, one]⟩
  · refine ⟨_, e, ?_⟩
    have := s.at_.keeps.meets; unfold Due.meets at this; rw [e, List.countP_cons_of_neg (by simp [Beat.meets])] at this
    simp [Beat.meets]; omega

/-- What is still due to a thread. -/
def rem (L : Paths.Ledger h bs) (t : Thread k) : List Beat := (L.due t (h t).pre.length).beats

theorem rem_suffix (L : Paths.Ledger h bs) (t : Thread k) : rem L t <:+ bs t.1 (wp t) := by
  have := L.suffix (t := t) (Nat.zero_le _) le_rfl
  rwa [L.first] at this

/-- A lane with no more ahead than a meeting has come to it. -/
theorem came (fin : ∀ t, (h t).last = .done ∨ (h t).post ≠ []) {b : Beat} {r : List Beat} (m : b.meets = true) (sub : b :: r <:+ bs t.1 (wp t))
    (le : (rem L t).length ≤ r.length + 1) : ∃ (i : Nat) (x : Tree.Item) (a : S.H.E) (q : Nat) (s : Strength _) (v : Val), L.At t i x ∧ (L.due t i).beats = b :: r ∧ q ≤ 1 ∧
      S.H.X.ev a = .own t (t, i) q (.acc ⟨[Loc.meet t.1 (wp t) full x.m], .rmw s .rendezvousArrive none v⟩) := by
  have sub' : b :: r <:+ (L.due t 0).beats := by rw [L.first]; exact sub
  rcases Nat.lt_or_eq_of_le le with lt | eq
  · obtain ⟨i, lt, x, hx, good, e1, e2⟩ := L.passed sub' le_rfl (Nat.le_of_lt_succ lt)
    obtain ⟨q, hq, ⟨s, v, ha⟩, -⟩ := hx.comes (hx.one (by rw [e1, e2]) m)
    obtain ⟨a, ha⟩ := (h t).here i lt i le_rfl (p := q) (q := 1) (z := _) (by rw [ownAt, hx.runs]; exact ha)
    exact ⟨i, x, a, q, s, v, hx, e1, hq, ha⟩
  · have e1 : rem L t = b :: r := (List.suffix_of_suffix_length_le (rem_suffix L t) sub eq.le).eq_of_length eq
    rcases stop L t (fin t) with done | ⟨x, p, j, y, b', s⟩
    · rw [rem, L.over t done] at e1; cases e1
    obtain ⟨b'', e, one⟩ := s.beat
    obtain ⟨rfl, -⟩ := List.cons.inj (e.symm.trans e1)
    obtain ⟨q, hq, ⟨s', v, ha⟩, all⟩ := s.at_.comes (one.1 m)
    obtain ⟨a, ha⟩ := s.before (q := q) (.inr ⟨rfl, by rcases all s.own s.blocks with ⟨c, -⟩ | ⟨c, -⟩ <;> omega⟩) (n := 1) (by rw [ownAt, show S.runs t = S.H.runs t from rfl, s.at_.runs]; exact ha)
    exact ⟨_, x, a, q, s', v, s.at_, e1, hq, ha⟩

/-- The lane with most ahead does not wait for the others of its warp to come to a meeting. -/
theorem Stuck.front (fin : ∀ t, (h t).last = .done ∨ (h t).post ≠ []) (s : Stuck L t x p j y b)
    (most : ∀ u : Thread k, u.1 = t.1 → wp u = wp t → (rem L u).length ≤ (rem L t).length) :
    (∃ w m, x.act.tick = some (.wait w m) ∧ p = 1 ∧ rem L t = .op (.wait w m) :: (L.due t ((h t).pre.length+1)).beats ∧
      y = ⟨mb t.1 w.off, .read (.strong .acquire .cta) (.wait (.parity (m % 2 == 0))) (x.told.own 1)⟩) ∨
    2 ≤ p ∧ ∃ b, L.Special t (h t).pre.length x b := by
  refine s.where.symm.imp_right fun one => ?_
  obtain ⟨b', e, hb⟩ := s.beat
  obtain ⟨q, hq, -, all⟩ := s.at_.comes one
  rcases all s.own s.blocks with ⟨rfl, s', v, rfl⟩ | ⟨lt, sp⟩
  swap
  · exact ⟨by omega, sp⟩
  exfalso
  have single : d.paired = false := by rw [S.setup.program]; rfl
  refine (Warp.answer (t := t) (m := x.m) (n := 32) (.unpaired single) S.issued S.ex S.hang S.sub S.ok s.ev (fun u hc hw _ => ?_) (.inl (S.setup.peers t).symm)).not_blocked (S.blocked _ s.waits)
  have hw : wp u = wp t := hw
  have := most u hc hw
  rw [rem, rem, e, List.length_cons] at this
  obtain ⟨i, x', a, q, s', v', hx, e', hq, ha⟩ := came fin (L := L) (t := u) (hb.2 one) (by rw [hc, hw, ← e]; exact rem_suffix L t) this
  have em : x'.m = x.m := by
    have h1 := hx.count; have h2 := s.at_.count
    unfold Due.meets at h1 h2
    rw [e', L.first] at h1; rw [e, L.first] at h2
    simp only [hc, hw] at h1; simp only at h2; omega
  rw [em, hc, hw] at ha
  exact ⟨a.1, _, _, _, _, a.2, hq, S.ev_iff.1 ha⟩

end Stall
end Lachesis.GatedDelta
