import Kernels.GemmListener.PutList

/-! # What a thread was told stays until it is told anew -/

namespace Lachesis.GemmListener.Put
open Front Exec Quarter

variable {k : KLaunch} {d : KDecoded} {E : Type} {W : World k d E} {t : Thread k} {i i' j : Nat} {x x' : Entry} {y : Ev Loc} {e : E} {r : Rec} {α : Type}

/-- The actions that tell a thread one of the numbers that it stores. -/
def telling : Act → Bool | .tcld _ | .row _ | .colOne _ | .cols _ => true | _ => false

/-- Action `A` leaves the numbers as they are that it does not tell. -/
def Stays (A : Act) (q q' : St) : Prop :=
  ((∀ a, A ≠ .tcld a) → q'.sums = q.sums) ∧ ((∀ n, A ≠ .row n) → q'.row = q.row) ∧ ((∀ n, A ≠ .colOne n) → q'.scale = q.scale ∧ ∀ j, (∀ i, A = .cols i → j / 4 ≠ i % 8) → q'.col j = q.col j)

theorem stays {c w l p m m' : Nat} {A : Act} {q q' : St} (h : Did k d c w l p m A q r m' q') (h0 : q.ptr = 0) (hf : r.fails = false) : Stays A q q' := by
  cases h with
  | loose hp => exact (hp h0).elim
  | bad => simp [StepOut.fails] at hf
  | badLd => simp [StepOut.fails] at hf
  | tcld => exact ⟨fun h => (h _ rfl).elim, fun _ => rfl, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩
  | row _ hq => rw [hq]; exact ⟨fun _ => rfl, fun h => (h _ rfl).elim, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩
  | colOne _ hq => rw [hq]; exact ⟨fun _ => rfl, fun _ => rfl, fun h => (h _ rfl).elim⟩
  | ptr hq => rw [hq]; exact ⟨fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩
  | cols _ hq ho => exact ⟨fun _ => by rw [hq], fun _ => by rw [hq], fun _ => ⟨by rw [hq], fun j h => ho j (h _ rfl)⟩⟩
  | _ => exact ⟨fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩

/-- A record that tells a number has an event. -/
theorem event (o : W.Over t i x r) (hx : telling x.act = true) : ∃ (j : Nat) (y : Ev Loc) (e : E), W.Do t i x j y e := by
  obtain ⟨_, hd⟩ := o.did
  have key {j n : Nat} {y : Ev Loc} (h : (r.own[j]?).bind (·[n]?) = some y) : ∃ (j : Nat) (y : Ev Loc) (e : E), W.Do t i x j y e := by obtain ⟨e, he⟩ := o.all h; exact ⟨_, _, e, o.tag, he⟩
  have h0 := o.ptr
  generalize x.act = A at hd hx; generalize W.told t i = q at hd h0; generalize W.told t (i + 1) = q' at hd
  cases hd with
  | loose hp => exact (hp h0).elim
  | @cols _ _ _ vs hl => obtain ⟨v, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hl; exact key (j := 0) (n := 0) rfl
  | _ => first | (cases hx; done) | exact key (j := 0) (n := 0) rfl

/-- **A number told at entry `x0` is still the thread's at a later one, if nothing between them tells it anew.** -/
theorem told_from (R : W.Right) (D : W.Do t i x j y e) {v n : Nat} {A : Act} {x0 : Entry} (hx : x0 ∈ W.prog t) (hs : Sits v n A x0) (hl : x0.lt x) (f : St → α)
    (hf : ∀ {x' : Entry} {q q' : St}, (telling x'.act = true → x' ∈ W.prog t ∧ x0.lt x' ∧ x'.lt x) → Stays x'.act q q' → f q' = f q) (hA : telling A = true := by rfl) :
    ∃ i0 r, W.Over t i0 x0 r ∧ f (W.told t i) = f (W.told t (i0 + 1)) := by
  obtain ⟨i0, r, h0, o⟩ := Quarter.before R D hx hs.2.2.2.2 hl
  obtain ⟨_, _, _, D0⟩ := event o (by rw [hs.2.2.2.1]; exact hA)
  have step {i1 : Nat} (h1 : i0 < i1) (h2 : i1 < i) : f (W.told t (i1 + 1)) = f (W.told t i1) := by
    cases ht : W.tag t i1 with
    | none => rw [R.stay ht]
    | some x' =>
      obtain ⟨r', o'⟩ := R.done D h2 ht
      obtain ⟨_, hd⟩ := o'.did
      refine hf (x' := x') (fun h => ?_) (stays hd o'.ptr o'.fine)
      obtain ⟨_, _, _, D'⟩ := event o' h; exact ⟨(R.mem D').1, (R.order D0 D').1 h1, (R.order D' D).1 h2⟩
  refine ⟨i0, r, o, ?_⟩
  have key : ∀ n, i0 + 1 ≤ n → n ≤ i → f (W.told t n) = f (W.told t (i0 + 1)) := fun n h1 => by
    induction n, h1 using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ n h ih => exact fun h2 => (step h h2).trans (ih (by omega))
  exact key i h0 le_rfl

end Lachesis.GemmListener.Put
