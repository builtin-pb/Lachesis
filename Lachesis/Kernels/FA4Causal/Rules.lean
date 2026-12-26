import Kernels.FA4Causal.Sim

/-! # Following the text: the frame of a walk

`Go … n pc m b F`: from line `pc`, after `m` meetings, with the numbers `b` in its registers, the thread makes the records of the entries `F`, in at most `n` steps.
-/

namespace Lachesis.FA4Causal
open Front Flow

variable {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k}

theorem Setup.text (h : Setup k d q) (t : Thread k) : OfText (env k d t) line 5840 0 := ⟨h.code t, h.window t⟩

/-- A walk keeps nothing of the state beside the registers. -/
abbrev Rest : State → Prop := fun _ => True

abbrev At (s : State) (pc m : Nat) (b : Regs) : Prop := Flow.At Rest s pc m b

abbrev Go (k : KLaunch) (d : KDecoded) (q : Call) (t : Thread k) (n pc m : Nat) (b : Regs) (F : List Entry) : Prop := Flow.Go (env k d t) (fun _ _ => True) (script k d q t) Rest n pc m b F

section
variable {n pc m : Nat} {b b' : Regs} {F F' : List Entry} {g : Guard Reg} {i : Instr Reg}

/-- A line that makes the next entry's record. -/
theorem Go.act (h : Setup k d q) {i : Instr Reg} {x : Entry} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, i))
    (can : ∀ s, At s pc m b → Can (env k d t) s i)
    (did : ∀ s r z, At s pc m b → Took (env k d t) s i r z → Shape k q t.1 (wp t) (ln t) m x.act r ∧ (Bad x.act r → r.fails = true) ∧
      (Right t.1 (wp t) m x.act r → Heeds x.act r → Did k q t.1 (wp t) (ln t) m x.act r ∧ ∃ pc' b', At z pc' (m + x.act.meets) b' ∧ Go k d q t n pc' (m + x.act.meets) b' F)) :
    Go k d q t (n + 1) pc m b (x :: F) := by
  refine .step (h.text t) hp hc can fun s r z hs ht _ => ?_
  obtain ⟨h1, hb, h2⟩ := did s r z hs ht
  by_cases ho : Right t.1 (wp t) m x.act r ∧ Heeds x.act r
  · obtain ⟨hd, pc', b', hz, cont⟩ := h2 ho.1 ho.2
    rw [hz.mt]
    exact .inl ⟨some ⟨x, m⟩, F, pc', b', Rest, ⟨rfl, rfl, hd, ho, rfl⟩, hz, cont⟩
  · exact .inr ⟨some ⟨x, m⟩, ⟨F, rfl⟩, rfl, h1, ho, hb⟩

/-- A line that is no meeting. -/
theorem Go.one (h : Setup k d q) {i : Instr Reg} {x : Entry} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, i)) (hsite : x.act.site = none)
    (can : ∀ s, At s pc m b → Can (env k d t) s i)
    (did : ∀ s r z, At s pc m b → Took (env k d t) s i r z → Did k q t.1 (wp t) (ln t) m x.act r ∧ (Heeds x.act r → ∃ b', At z (pc + 1) m b' ∧ Go k d q t n (pc + 1) m b' F)) :
    Go k d q t (n + 1) pc m b (x :: F) := by
  have hz : x.act.meets = 0 := by rw [Act.meets, hsite]; rfl
  refine .act h hp hc can fun s r z hs ht => ?_
  obtain ⟨hd, hk⟩ := did s r z hs ht
  rw [hz]
  exact ⟨.plain hsite hd, fun hb => (by rw [Bad, hsite] at hb; cases hb.1), fun _ hh => ⟨hd, let ⟨b', hz', cont⟩ := hk hh; ⟨_, b', hz', cont⟩⟩⟩

/-- A line under a guard that holds is as one without; under one that fails nothing happens. -/
theorem Go.no {r : Reg} (h : Setup k d q) (hp : Nat.blt pc 5840 = true) (hc : line pc = (some (r, true), i)) (hr : b.lookup r = some 0)
    (cont : Go k d q t n (pc + 1) m b F) : Go k d q t (n + 1) pc m b F := .skip (h.text t) hp hc (fun s hs => by rw [hs.guard hr]; rfl) cont

/-- Keep some registers, each by `rfl`. -/
theorem Go.keep (hb : Keeps b b') (h : Go k d q t n pc m b' F) : Go k d q t n pc m b F := .sel hb h
end

/-- A register that waits for the phase `m` holds the parity of `m + 1`. -/
theorem par_odd {m v : Nat} (h : v = (m + 1) % 2) : Phase.odd .parity v = odd m := by
  subst h
  have : (m + 1) % 2 < 2 := Nat.mod_lt _ Nat.two_pos
  unfold odd
  rcases Nat.mod_two_eq_zero_or_one m with e | e
  · have e' : (m + 1) % 2 = 1 := by omega
    rw [e, e']; rfl
  · have e' : (m + 1) % 2 = 0 := by omega
    rw [e, e']; rfl
end Lachesis.FA4Causal
