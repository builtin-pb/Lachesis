import Kernels.MegaMhc.Course
import Kernels.MegaMhc.Acts
import Kernels.MegaMhc.Run
import Proofs.Kit.Shape

/-!
# The way of every thread of a run

`Ways X` says of each thread of a run which route it keeps to, as far as the run's execution has what it issued: `Here u i` says that the execution has all that thread `u` did before its step `i`. What a leg finds is then read off its log (`Ways.leg`), and what an event is off the item of its step (`Ways.of_event`). -/

namespace Lachesis.MegaMhc
open Front Flow Exec

/-- Where the parameter word of a number is, and its bytes. -/
def parAt (v : Nat) : Nat := 262144 * ((v - 200) / 64 + 9) + (v - 200) % 64 * 4
def parSize (v : Nat) : Nat := if v ∈ [200, 202, 204, 206, 208, 266, 270, 272, 328, 392] then 8 else 4

variable {S : Launches}

theorem walk_owes {cfg : Cfg} {code : Nat → Line} : ∀ {f o pc : Nat} {b : Bank} {P : Log}, walk cfg code f o pc b = some P → ∀ w ∈ P.owes, w.1 < P.len
  | 0, _, _, _, _, h => by cases h
  | f + 1, o, pc, b, P, h => by
    simp only [walk, Option.bind_eq_some_iff] at h
    obtain ⟨⟨q, b', is, ws⟩, hm, h⟩ := h
    have h0 := (move_o hm).2
    simp only at h
    cases hs : cfg.stop q with
    | true => rw [hs] at h; cases h; exact fun w hw => (h0 w hw).symm ▸ Nat.lt_succ_self _
    | false =>
      rw [hs] at h
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
      have h1 := (walk_o hr).1
      intro w hw
      rcases List.mem_append.1 hw with hw | hw
      · have := h0 w hw; change w.1 < r.len; omega
      · exact walk_owes hr w hw

/-- The execution has all that the thread did before its step `i`. -/
def Run.Here (X : Run S) (u : Threads S) (i : Nat) : Prop := ∀ i' < i, ∀ (k j : Nat) (z : Ev Loc), ownAt X.all u i' k j = some z → ∃ e, X.H.ev e = .own u (u, i') k z

theorem Run.Here.mono {X : Run S} {u : Threads S} {i i' : Nat} (h : X.Here u i) (hi : i' ≤ i) : X.Here u i' := fun n hn => h n (Nat.lt_of_lt_of_le hn hi)

/-- With an event of a step it has all of the steps before. -/
theorem Run.here {X : Run S} {u : Threads S} {i k : Nat} {e : X.E} {z : Ev Loc} (h : X.H.ev e = .own u (u, i) k z) : X.Here u i := fun _ hi _ _ _ hz => X.back h (.inl hi) hz

/-- **Which route each thread is to keep to**, by its place, its launch and what it hears. -/
structure Guide (X : Run S) where
  who : Threads S → Who
  st : Threads S → Nat → State
  tape : ∀ u, Tape (S.prog.env u) (X.all u) (st u)
  fits : ∀ u, (who u).Fits
  isLate : ∀ u, (who u).late = decide (u.1.val ≠ 0)
  isB : ∀ u, (who u).b = u.2.1
  isW : ∀ u, (who u).w = u.2.2 / 32
  isL : ∀ u, (who u).l = u.2.2 % 32
  isEl : ∀ u, (who u).el = decide ((Job.ℓ ⟨S, u.1⟩).leader u.2.1 (u.2.2 / 32) full % 32 = u.2.2 % 32)
  isPrm : ∀ u v, (who u).prm v = MegaMhc.given ⟨S, u.1⟩ (parAt v) (parSize v)
  /-- A block's threads hear one first column, with room for what the block takes. -/
  based : ∀ u, (who u).base ≤ 256
  bases : ∀ (κ : Fin S.launches.length) (t t' : Thread ⟨S, κ⟩), t.1 = t'.1 → (who ⟨κ, t⟩).base = (who ⟨κ, t'⟩).base
  /-- The lanes of a warp hear the same tickets. -/
  tks : ∀ (κ : Fin S.launches.length) (t t' : Thread ⟨S, κ⟩), t.1 = t'.1 → t.2.val / 32 = t'.2.val / 32 → (who ⟨κ, t⟩).tk = (who ⟨κ, t'⟩).tk

/-- What a thread's route owes before its step `i` is so. -/
def Guide.Paid {X : Run S} (W : Guide X) (u : Threads S) (i : Nat) : Prop := ∀ j m, (W.who u).route.base j + m ≤ i → (W.who u).route.Paid lines (W.st u) j m

/-- Each thread keeps to its route, as far as the execution has what it did. -/
structure Ways (X : Run S) extends Guide X where
  paid : ∀ u i, i ≤ (X.all u).length → X.Here u i → toGuide.Paid u i

theorem Guide.Paid.mono {X : Run S} {W : Guide X} {u : Threads S} {i i' : Nat} (h : W.Paid u i) (hi : i' ≤ i) : W.Paid u i' := fun j m hm => h j m (hm.trans hi)

theorem line_lines {p : Nat} (h : p < tlen + 2) : line p = lines p := by
  unfold line lines
  simp only [Bool.cond_eq_ite, Nat.blt_eq, Nat.beq_eq]
  change (if p < 4186 then _ else if p = 4186 then _ else _) = _
  rcases (by change p < 4188 at h; omega : p < 4186 ∨ p = 4186 ∨ p = 4187) with h | rfl | rfl
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]
  · rfl
  · rfl

namespace Who
theorem sched_next {u : Who} {j : Nat} {x : Tag × Spot} (hx : u.sched j = some x) (he : x.1 ≠ .exit) : ∃ y, u.sched (j + 1) = some y := by
  have hg : ∀ {n x}, u.gate n = some x → x.1 ≠ .exit → ∃ y, u.gate (n + 1) = some y := by
    intro n x hx he
    cases n with
    | zero =>
      simp only [gate] at hx ⊢
      split
      · exact ⟨_, rfl⟩
      · exact ⟨_, ite_eq_left rfl⟩
    | succ n =>
      simp only [gate] at hx ⊢
      split at hx
      · split at hx <;> cases hx; exact (he rfl).elim
      · next h =>
        rw [ite_eq_right h]
        unfold round at hx ⊢
        by_cases h1 : u.fine (n + 1) = true
        · exact ⟨_, ite_eq_left h1⟩
        rw [ite_eq_right h1]
        split at hx
        · next h2 => exact ⟨_, ite_eq_left h2⟩
        split at hx
        · next h2 h3 => exact ⟨_, (ite_eq_right h2).trans (ite_eq_left h3)⟩
        · split at hx <;> cases hx; exact (he rfl).elim
  have ht : ∀ {n x}, u.tail n = some x → x.1 ≠ .exit → ∃ y, u.tail (n + 1) = some y := by
    intro n x hx he
    unfold tail at hx ⊢
    split at hx
    · next h =>
      rw [ite_eq_left h]
      split at hx
      · next h0 => subst h0; exact ⟨_, rfl⟩
      · split at hx <;> cases hx; exact (he rfl).elim
    · next h =>
      rw [ite_eq_right h]
      split at hx
      · next h' =>
        rw [ite_eq_left h', ite_eq_right (Nat.succ_ne_zero _)]
        split at hx
        · next h0 => subst h0; exact ⟨_, rfl⟩
        · next h0 =>
          obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
          exact hg hx he
      · next h' => rw [ite_eq_right h']; exact hg hx he
  unfold sched at hx
  split at hx
  · by_cases h6 : j < 6
    · exact ⟨_, ite_eq_left (by omega)⟩
    · have : j = 6 := by omega
      subst this
      by_cases h0 : 0 < u.turns
      · exact ⟨_, sched_turn h0⟩
      · obtain ⟨t, h, -⟩ := u.tail_zero
        have := u.sched_tail 0
        rw [show u.turns = 0 by omega] at this
        exact ⟨_, this.trans h⟩
  split at hx
  · next h1 h2 =>
    obtain ⟨i, rfl⟩ : ∃ i, j = 7 + i := ⟨j - 7, by omega⟩
    by_cases h3 : i + 1 < u.turns
    · exact ⟨_, sched_turn h3⟩
    · obtain ⟨t, h, -⟩ := u.tail_zero
      have := u.sched_tail 0
      rw [show 7 + u.turns + 0 = 7 + i + 1 by omega] at this
      exact ⟨_, this.trans h⟩
  · next h1 h2 =>
    obtain ⟨y, hy⟩ := ht hx he
    refine ⟨y, ?_⟩
    rw [← hy, ← sched_tail]; congr 1; omega
end Who

private theorem exit_items : Tag.exit.log.items = [⟨0, 4184, none, []⟩] ∧ Tag.exit.log.len = 1 ∧ lines 4184 = (none, .exit) := by decide +kernel
theorem exit_item : (⟨0, 4184, none, []⟩ : Item) ∈ Tag.exit.log.items := exit_items.1 ▸ List.mem_singleton_self _
theorem exit_len : Tag.exit.log.len = 1 := exit_items.2.1

/-- An item is its thread's step. -/
theorem Item.Is.at_ {L : Type} {e : Env Nat L} {ρ : Valuation} {it : Item} {s s' : State} {r : StepOut L} (h : it.Is e ρ (lines it.pc) s) (hc : Coded e lines) (hn : Next e s r s') (ho : it.on = none) :
    At e s (lines it.pc).2 (it.args.map (Term.eval ρ)) r s' := by
  obtain ⟨l, hl⟩ := next_line hn
  obtain ⟨rfl, -⟩ := hc _ _ hl
  rw [h.pc] at hl
  refine ⟨⟨(lines it.pc).1, by rw [h.pc]; exact hl, ?_⟩, h.args, hn⟩
  rw [h.guard, ho]; rfl

namespace Guide
variable {X : Run S} (W : Guide X) (u : Threads S)

/-- The step at which the `j`-th leg of a thread begins, and the leg's numbers. -/
noncomputable def base (j : Nat) : Nat := (W.who u).route.base j
noncomputable def val (j : Nat) : Valuation := (W.who u).route.val lines (W.st u) j
/-- The `j`-th leg by its name and its spot. -/
def tag (j : Nat) : Option (Tag × Spot) := (W.who u).sched (j + (W.who u).skip)

include W in
theorem coded : Coded (S.prog.env u) lines := by
  intro p l hp
  obtain ⟨h1, h2⟩ := (X.setup u.1).coded u.2 p l hp
  have h := (X.setup u.1).length u.2
  have hlt : p < (S.prog.env u).code.length := (List.getElem?_eq_some_iff.1 hp).1
  have : (env ⟨S, u.1⟩ u.2).code.length ≤ tlen + 2 := by rw [h]; split <;> omega
  exact ⟨h1.trans (line_lines (Nat.lt_of_lt_of_le hlt this)), h2⟩
include W in
theorem window : (S.prog.env u).window = 0 := (X.setup u.1).window u.2
theorem route_ok : (W.who u).route.Ok (S.prog.env u) lines := by
  have H := X.setup u.1
  have h1 := H.entry u.2
  have h2 := H.initial u.2
  refine Who.route_ok (W.fits u) (h1.trans ?_) ?_
  · rw [W.isLate]
    by_cases h : u.1.val = 0
    · rw [ite_eq_left h]; simp [h]
    · rw [ite_eq_right h]; simp [h]
  · have ht := u.2.2.isLt
    refine ⟨(congrFun h2 0).trans ?_, (congrFun h2 1).trans ?_, (congrFun h2 2).trans ?_⟩
    · simp only [Who.tid, W.isW, W.isL]; exact congrArg some (Nat.div_add_mod ..).symm
    · exact congrArg some (W.isL u).symm
    · exact congrArg some (W.isB u).symm

theorem route_some {j : Nat} {x : Tag × Spot} (h : W.tag u j = some x) : (W.who u).route j = some ((W.who u).leg x) := congrArg (Option.map _) h

/-- **What a thread does in a leg of its route**, up to a step before which nothing is owed. -/
theorem leg {j : Nat} {x : Tag × Spot} (h : W.tag u j = some x) {m : Nat} (hl : W.base u j ≤ (X.all u).length) (hp : W.Paid u (W.base u j + m)) :
    Kept (S.prog.env u) (X.all u) (W.st u) lines (W.val u j) (W.base u j) 0 m x.1.log := by
  refine (Route.kept (W.tape u) (W.window u) (W.coded u) (W.route_ok u) (W.route_some u h) (fun i hi m' l hl' w hw hm => ?_) (hp j m (Nat.le_refl _)) hl).2
  obtain ⟨cfg, f, hf⟩ := (W.route_ok u).checked hl'
  have h1 : (W.who u).route.base (i + 1) = (W.who u).route.base i + l.log.len := by simp [Route.base, hl']
  have h2 := (W.who u).route.base_mono (show i + 1 ≤ j from hi)
  exact hp i l.log.len (h1 ▸ h2.trans (Nat.le_add_right _ _)) l hl' w hw (walk_owes hf w hw)

theorem kept_len {j : Nat} {x : Tag × Spot} (h : W.tag u j = some x) : 0 < x.1.log.len := by
  obtain ⟨cfg, f, hf⟩ := (W.route_ok u).checked (W.route_some u h)
  exact (walk_o hf).1

/-- The numbers of a leg that are its own. -/
theorem val_low {j : Nat} {x : Tag × Spot} (h : W.tag u j = some x) {v : Nat} (hv : sure v = true) : W.val u j v = (W.who u).low x.2 v := Route.val_sure (W.route_some u h) hv

theorem base_next {j : Nat} {x : Tag × Spot} (h : W.tag u j = some x) : W.base u (j + 1) = W.base u j + x.1.log.len := by
  change (W.who u).route.base (j + 1) = _; simp [Route.base, W.route_some u h]; rfl

/-- Every line that a thread comes to is one of a leg. -/
theorem find_at {i : Nat} (hi : i ≤ (X.all u).length) (hl : (W.st u i).pc < (S.prog.env u).code.length) (hh : W.Paid u i) : ∃ j x o, W.tag u j = some x ∧ o < x.1.log.len ∧ i = W.base u j + o := by
  have go : ∀ n j x, W.tag u j = some x → W.base u j ≤ i → i - W.base u j ≤ n → ∃ j x o, W.tag u j = some x ∧ o < x.1.log.len ∧ i = W.base u j + o := by
    intro n
    induction n with
    | zero => 
      intro j x hx h1 h2
      have := (W.kept_len u hx)
      exact ⟨j, x, 0, hx, this, by omega⟩
    | succ n ih =>
      intro j x hx h1 h2
      have h3 := W.kept_len u hx
      by_cases h4 : i < W.base u j + x.1.log.len
      · exact ⟨j, x, i - W.base u j, hx, by omega, by omega⟩
      · have hb := W.base_next u hx
        have K := W.leg u hx (m := x.1.log.len) (by omega) (hh.mono (by omega))
        have hs : ∃ l, (S.prog.env u).code[(W.st u (W.base u j + x.1.log.len)).pc]? = some l := by
          rcases Nat.lt_or_ge (W.base u j + x.1.log.len) i with h | h
          · exact next_line ((W.tape u).next (List.getElem?_eq_getElem (show W.base u j + x.1.log.len < (X.all u).length by omega)))
          · rw [show W.base u j + x.1.log.len = i by omega]; exact ⟨_, List.getElem?_eq_getElem hl⟩
        have hlast := K.last (Nat.le_refl _) (by omega)
        by_cases he : x.1 = .exit
        · obtain ⟨⟨t, s⟩, rfl⟩ : ∃ y : Tag × Spot, x = y := ⟨x, rfl⟩
          cases he
          have hi := K.item _ exit_item (Nat.zero_le _) (by change W.base u j + 0 < _; omega)
          have hn := (W.tape u).next (List.getElem?_eq_getElem (show W.base u j + 0 < (X.all u).length by omega))
          have hc := ((exit_items.2.2 ▸ hi.at_ (W.coded u) hn rfl : At _ _ .exit _ _ _)).exit.2
          change (W.st u (W.base u j + 1)).pc = _ at hc
          obtain ⟨_, hs⟩ : ∃ l, (S.prog.env u).code[(W.st u (W.base u j + 1)).pc]? = some l := exit_len ▸ hs
          rw [hc] at hs; simp at hs
        · obtain ⟨y, hy⟩ := Who.sched_next (u := W.who u) (j := j + (W.who u).skip) hx he
          rw [Nat.add_right_comm] at hy
          exact ih (j + 1) y hy (by omega) (by omega)
  obtain ⟨x, hx⟩ : ∃ x, W.tag u 0 = some x := by
    unfold tag Who.skip; split <;> exact ⟨_, rfl⟩
  exact go i 0 x hx (Nat.zero_le _) (Nat.sub_le ..)
/-- Every step that a run has is one of a leg. -/
theorem find {i : Nat} (hi : i < (X.all u).length) (hh : W.Paid u i) : ∃ j x o, W.tag u j = some x ∧ o < x.1.log.len ∧ i = W.base u j + o := by
  obtain ⟨l, hl⟩ := next_line ((W.tape u).next (List.getElem?_eq_getElem hi))
  exact W.find_at u hi.le (List.getElem?_eq_some_iff.1 hl).1 hh

end Guide

namespace Ways
variable {X : Run S} (W : Ways X) (u : Threads S)

/-- **What an event is**: of an item of a leg. -/
theorem of_event {i k : Nat} {e : X.E} {z : Ev Loc} (h : X.H.ev e = .own u (u, i) k z) :
    ∃ j x, W.tag u j = some x ∧ ∃ it ∈ x.1.log.items, i = W.base u j + it.o ∧ it.Is (S.prog.env u) (W.val u j) (lines it.pc) (W.st u i) := by
  obtain ⟨r, hr, n, hz⟩ : ∃ r, (X.all u)[i]? = some r ∧ ∃ n : Nat, (r.own[k]?).bind (fun st => st[n]?) = some z := by
    obtain ⟨name, -, -, hn, -⟩ := X.he
    obtain ⟨n, j', h1, -, h4⟩ := Prog.own_name hn h
    cases h1
    obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.1 h4
    exact ⟨r, h1, _, h2⟩
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  obtain ⟨j, x, o, hx, ho, rfl⟩ := W.find u hi (W.paid u i hi.le (Run.here h))
  have K := W.leg u hx (m := o) (by omega) (W.paid u _ hi.le (Run.here h))
  by_cases hit : ∃ it ∈ x.1.log.items, it.o = o
  · obtain ⟨it, h1, rfl⟩ := hit
    exact ⟨j, x, hx, it, h1, rfl, K.item it h1 (Nat.le_refl _) hi⟩
  · have := K.quiet o (Nat.zero_le _) ho (Nat.le_refl _) hi fun it h1 h2 => hit ⟨it, h1, h2⟩
    rw [hr] at this; cases this; simp at hz
end Ways
end Lachesis.MegaMhc
