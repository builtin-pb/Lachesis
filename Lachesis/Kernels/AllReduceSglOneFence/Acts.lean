import Kernels.TopkMask.Script

/-! # A thread's actions, each with a label

What a thread does is a list that depends on what it is told: `s o`, where `o a` is the answer to the action labelled `a`. Labels grow along the list, so "before" is `<` and no position is ever counted. A thread of a run has done a prefix of the list (`trace`); where a warp's meeting failed, its last action is that. -/

namespace Lachesis.AllReduceSglOneFence
open Flow TopkMask

abbrev Script (L : Type) := (Nat → Told × Pick) → List (Nat × StepOut L)

namespace Script
variable {L : Type} {e : Env Nat L} {good : Nat → Told × Pick → Prop} {bad fails : StepOut L → Prop}

/-- The plan that follows a script: at a label no less than `lo`. After a failed meeting nothing is planned. -/
def plan (e : Env Nat L) (good : Nat → Told × Pick → Prop) (bad fails : StepOut L → Prop) : Plan L (Option (Nat × Script L)) (Option Nat) where
  does m q r tag n u := match tag with
    | none => r = ⟨[], []⟩ ∧ m = n ∧ q = u
    | some a => ∃ lo s w, q = some (lo, s) ∧ lo ≤ a ∧ good a w ∧
        ((¬fails r ∧ ∃ s', u = some (a + 1, s') ∧ ∀ o, o a = w → s o = (a, r) :: s' o) ∨ (fails r ∧ u = none ∧ ∀ o, o a = w → ∃ l, s o = (a, r) :: l))
  ends q z := Exited e z ∧ ∀ lo s, q = some (lo, s) → ∀ o, s o = []
  stops _ _ r _ := bad r
  idle := none
  idles _ _ := ⟨rfl, rfl, rfl⟩

/-- An action whose record hangs on its answer. -/
theorem did {m n lo a : Nat} {s s' : Script L} {r : StepOut L} (w : Told × Pick) (hl : lo ≤ a) (hg : good a w) (h : ∀ o, o a = w → s o = (a, r) :: s' o) (nf : ¬fails r := by exact nofun) :
    (plan e good bad fails).does m (some (lo, s)) r (some a) n (some (a + 1, s')) := ⟨lo, s, w, rfl, hl, hg, .inl ⟨nf, s', rfl, h⟩⟩

variable {rs : List (StepOut L)} {ts : List (Option Nat)} {m m' lo : Nat} {s : Script L} {q' : Option (Nat × Script L)}

private theorem path_none {q : Option (Nat × Script L)} (eq : q = none) (p : (plan e good bad fails).Path m q rs ts m' q') : q' = none ∧ TopkMask.Script.Align (A := Nat) rs [] := by
  induction p with
  | nil => exact ⟨eq, .nil⟩
  | skip h => exact False.elim h
  | @does m q r tg n u rs ts m' q' hd _ ih =>
    cases tg with
    | none => obtain ⟨rfl, rfl, rfl⟩ := hd; obtain ⟨a, b⟩ := ih eq; exact ⟨a, .silent b⟩
    | some => obtain ⟨_, _, _, h, _⟩ := hd; cases eq.symm.trans h

theorem path (p : (plan e good bad fails).Path m (some (lo, s)) rs ts m' q') : ∃ (acts : List (Nat × StepOut L)) (w : Nat → Told × Pick), TopkMask.Script.Align rs acts ∧ (∀ p ∈ acts, lo ≤ p.1) ∧ (∀ p ∈ acts, good p.1 (w p.1)) ∧ (∀ p ∈ acts, fails p.2 → ∀ q ∈ acts, q.1 ≤ p.1) ∧
    ((∃ lo' s', q' = some (lo', s') ∧ ∀ o, (∀ p ∈ acts, o p.1 = w p.1) → s o = acts ++ s' o) ∨
      q' = none ∧ (∃ p ∈ acts, fails p.2) ∧ ∀ o, (∀ p ∈ acts, o p.1 = w p.1) → ∃ l, s o = acts ++ l) := by
  generalize eq : some (lo, s) = q at p
  induction p generalizing lo s with
  | nil => subst eq; exact ⟨[], fun _ => (.all, .all), .nil, by simp, by simp, by simp, .inl ⟨lo, s, rfl, fun _ _ => rfl⟩⟩
  | skip h => exact False.elim h
  | @does m q r tg n u rs ts m' q' hd p ih =>
    subst eq
    cases tg with
    | none =>
      obtain ⟨rfl, rfl, hu⟩ := hd
      obtain ⟨acts, w, al, h⟩ := ih hu
      exact ⟨acts, w, .silent al, h⟩
    | some a =>
      obtain ⟨_, _, v, h, hl, hg, hd⟩ := hd
      cases h
      rcases hd with ⟨nf, s', rfl, hs⟩ | ⟨hf, rfl, hs⟩
      · obtain ⟨acts, w, al, low, gd, lst, h⟩ := ih rfl
        have ne : ∀ p ∈ acts, p.1 ≠ a := fun p hp => by have := low p hp; omega
        refine ⟨(a, r) :: acts, fun x => if x = a then v else w x, .issue a r al, ?_, ?_, ?_, ?_⟩
        · intro p hp; rcases List.mem_cons.1 hp with rfl | hp
          · exact hl
          · have := low p hp; omega
        · intro p hp; rcases List.mem_cons.1 hp with rfl | hp
          · simpa using hg
          · simpa [ne p hp] using gd p hp
        · intro p hp hf q hq
          rcases List.mem_cons.1 hp with rfl | hp
          · exact (nf hf).elim
          · rcases List.mem_cons.1 hq with rfl | hq
            · have := low p hp; simp only; omega
            · exact lst p hp hf q hq
        · have split : ∀ o : Nat → Told × Pick, (∀ p ∈ (a, r) :: acts, o p.1 = if p.1 = a then v else w p.1) → o a = v ∧ ∀ p ∈ acts, o p.1 = w p.1 := fun o ho =>
            ⟨by simpa using ho (a, r) List.mem_cons_self, fun p hp => by simpa [ne p hp] using ho p (List.mem_cons_of_mem _ hp)⟩
          rcases h with ⟨lo', u, rfl, h⟩ | ⟨rfl, ⟨p, hp, hf⟩, h⟩
          · exact .inl ⟨lo', u, rfl, fun o ho => by obtain ⟨h1, h2⟩ := split o ho; rw [hs o h1, h o h2]; rfl⟩
          · exact .inr ⟨rfl, ⟨p, List.mem_cons_of_mem _ hp, hf⟩, fun o ho => by
              obtain ⟨h1, h2⟩ := split o ho; obtain ⟨l, hl⟩ := h o h2; exact ⟨l, by rw [hs o h1, hl]; rfl⟩⟩
      · obtain ⟨rfl, al⟩ := path_none rfl p
        exact ⟨[(a, r)], fun _ => v, .issue a r al, by simpa using hl, by simpa using hg, by simp,
          .inr ⟨rfl, ⟨_, List.mem_singleton_self _, hf⟩, fun o ho => hs o (ho (a, r) (List.mem_singleton_self _))⟩⟩

/-- Where each action's record is in the run. -/
theorem places {acts : List (Nat × StepOut L)} (al : TopkMask.Script.Align rs acts) (inc : acts.Pairwise (·.1 < ·.1)) :
    ∃ pos : Nat → Nat, (∀ p ∈ acts, rs[pos p.1]? = some p.2) ∧ (∀ p ∈ acts, ∀ q ∈ acts, p.1 < q.1 → pos p.1 < pos q.1) ∧
      ∀ i r, rs[i]? = some r → r ≠ ⟨[], []⟩ → ∃ p ∈ acts, p.2 = r ∧ pos p.1 = i := by
  induction al with
  | nil => exact ⟨id, by simp, by simp, by simp⟩
  | silent _ ih =>
    obtain ⟨pos, h1, h2, h3⟩ := ih inc
    refine ⟨fun a => pos a + 1, fun p hp => h1 p hp, fun p hp q hq h => Nat.succ_lt_succ (h2 p hp q hq h), ?_⟩
    rintro (_ | i) r hr ne
    · exact (ne (Option.some.inj hr).symm).elim
    · obtain ⟨p, hp, e1, e2⟩ := h3 i r hr ne
      exact ⟨p, hp, e1, congrArg (· + 1) e2⟩
  | @issue rs acts a r _ ih =>
    obtain ⟨after, inc⟩ := List.pairwise_cons.1 inc
    obtain ⟨pos, h1, h2, h3⟩ := ih inc
    have ne : ∀ p ∈ acts, p.1 ≠ a := fun p hp => (after p hp).ne'
    refine ⟨fun x => if x = a then 0 else pos x + 1, ?_, ?_, ?_⟩
    · intro p hp; rcases List.mem_cons.1 hp with rfl | hp
      · simp
      · simpa [ne p hp] using h1 p hp
    · intro p hp q hq h
      rcases List.mem_cons.1 hp with rfl | hp <;> rcases List.mem_cons.1 hq with rfl | hq
      · exact (lt_irrefl _ h).elim
      · simp [ne q hq]
      · have := after p hp; simp only at h; omega
      · simpa [ne p hp, ne q hq] using h2 p hp q hq h
    · rintro (_ | i) x hx nx
      · cases hx; exact ⟨(a, _), List.mem_cons_self, rfl, by simp⟩
      · obtain ⟨p, hp, e1, e2⟩ := h3 i x hx nx
        exact ⟨p, List.mem_cons_of_mem _ hp, e1, by simp [ne p hp, e2]⟩

/-- **What a run has done of its script**: the actions `acts`, up to a record `r` that the plan does not foresee; else the thread has a next step, or it is at its end and has done all, unless a meeting failed. -/
structure Done (e : Env Nat L) (good : Nat → Told × Pick → Prop) (bad fails : StepOut L → Prop) (s : Script L) (rs : List (StepOut L)) (z : State) where
  o : Nat → Told × Pick
  acts : List (Nat × StepOut L)
  pos : Nat → Nat
  whole : acts <+: s o
  good : ∀ p ∈ acts, good p.1 (o p.1)
  record : ∀ p ∈ acts, rs[pos p.1]? = some p.2
  inc : ∀ p ∈ acts, ∀ q ∈ acts, p.1 < q.1 → pos p.1 < pos q.1
  cover : ∀ i r, rs[i]? = some r → r ≠ ⟨[], []⟩ → (∃ p ∈ acts, p.2 = r ∧ pos p.1 = i) ∨ ∃ (j : Nat) (x : StepOut L), j ≤ i ∧ rs[j]? = some x ∧ bad x
  /-- A failed meeting is the last action. -/
  last : ∀ p ∈ acts, fails p.2 → ∀ q ∈ acts, q.1 ≤ p.1
  stop : (∃ (j : Nat) (x : StepOut L), rs[j]? = some x ∧ bad x) ∨ (∃ r y, Valid e z r y) ∨ Exited e z ∧ (acts = s o ∨ ∃ p ∈ acts, fails p.2)

theorem trace {n : Nat} {z y : State} (sim : Sim e (fun _ _ => True) (plan e good bad fails) n z (some (0, s))) (inc : ∀ o, (s o).Pairwise (·.1 < ·.1)) (h : Issues e z rs y) :
    (rs.length ≤ n ∨ ∃ (j : Nat) (x : StepOut L), rs[j]? = some x ∧ bad x) ∧ Nonempty (Done e good bad fails s rs y) := by
  obtain ⟨pre, post, ts, m, q', rfl, hn, p, stop⟩ := walk sim (fun _ _ h => h.1) h
  obtain ⟨acts, o, al, -, gd, lst, more⟩ := path p
  have whole : acts <+: s o := by
    rcases more with ⟨_, s', -, h⟩ | ⟨-, -, h⟩
    · exact ⟨_, (h o fun _ _ => rfl).symm⟩
    · obtain ⟨l, h⟩ := h o fun _ _ => rfl; exact ⟨l, h.symm⟩
  obtain ⟨pos, h1, h2, h3⟩ := places al ((inc o).sublist whole.sublist)
  have rec1 : ∀ p ∈ acts, (pre ++ post)[pos p.1]? = some p.2 := fun p hp => by
    have := h1 p hp
    rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 this).1]
  refine ⟨?_, ⟨o, acts, pos, whole, gd, rec1, h2, ?_, lst, ?_⟩⟩
  · rcases stop with ⟨rfl, -⟩ | ⟨-, r, l, _, rfl, hb⟩
    · exact .inl (by simpa using hn)
    · exact .inr ⟨pre.length, r, by simp, hb⟩
  · intro i r hr ne
    by_cases hi : i < pre.length
    · rw [List.getElem?_append_left hi] at hr; exact .inl (h3 i r hr ne)
    · rcases stop with ⟨rfl, -⟩ | ⟨-, r, l, _, rfl, hb⟩
      · rw [List.append_nil] at hr; exact (hi (List.getElem?_eq_some_iff.1 hr).1).elim
      · exact .inr ⟨pre.length, r, by omega, by simp, hb⟩
  · rcases stop with ⟨rfl, -, v | ⟨hx, he⟩⟩ | ⟨-, r, l, _, rfl, hb⟩
    · exact .inr (.inl v)
    · refine .inr (.inr ⟨hx, ?_⟩)
      rcases more with ⟨lo', s', rfl, h⟩ | ⟨-, hf, -⟩
      · exact .inl (by rw [h o fun _ _ => rfl, he lo' s' rfl o, List.append_nil])
      · exact .inr hf
    · exact .inl ⟨pre.length, r, by simp, hb⟩

end Script
end Lachesis.AllReduceSglOneFence
#print axioms Lachesis.AllReduceSglOneFence.Script.trace
