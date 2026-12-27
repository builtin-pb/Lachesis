import Kernels.SparseAttention.ShieldRows

/-! # Edges reachable by an arbitrary step

The verification of an edge can use a branch's guard. Elsewhere there
is one successor for both guard values, apart from stopping the thread. -/

namespace Lachesis.SparseAttention.Shield
open Front Flow

abbrev Test := Nat → Nat → Flow.Line → Guard Reg → Bool → Bool

def edges (f : Test) (p : Nat) (l : Flow.Line) : Bool :=
  match l.2 with
  | .exit => true
  | .bra q => f p q l l.1 true && (l.1.isNone || f p (p+1) l l.1 false)
  | _ => f p (p+1) l none false

noncomputable def thousand (f : Test) (a : Nat) : Bool :=
  (List.range 1000).all fun i =>
    Nat.blt (a+i) 126 || !Nat.blt (a+i) 3212 || edges f (a+i) (line (a+i))

theorem tested {f : Test} (h0 : thousand f 0 = true) (h1 : thousand f 1000 = true)
    (h2 : thousand f 2000 = true) (h3 : thousand f 3000 = true)
    {p : Nat} (hp : 126 ≤ p) (hp' : p < 3212) : edges f p (line p) = true := by
  have key : ∀ a, thousand f a = true → a ≤ p → p < a + 1000 → edges f p (line p) = true :=
    fun a h h1 h2 => by
      have := List.all_eq_true.1 h (p - a) (List.mem_range.2 (by omega))
      rw [show a + (p - a) = p by omega] at this
      simp only [Bool.or_eq_true, Nat.blt_eq, Bool.not_eq_true', ← Bool.not_eq_true] at this
      exact this.resolve_left (by omega)
  rcases show p < 1000 ∨ (1000 ≤ p ∧ p < 2000) ∨ (2000 ≤ p ∧ p < 3000) ∨
      3000 ≤ p by omega with h | h | h | h
  exacts [key _ h0 (by omega) h, key _ h1 h.1 h.2, key _ h2 h.1 h.2, key _ h3 h (by omega)]

structure Route (s z : State) (g : Guard Reg) (tk : Bool) : Prop where
  ok : ∀ f, edges f s.pc (line s.pc) = true → f s.pc z.pc (line s.pc) g tk = true
  guard : ∀ a b, g = some (a,b) → ∀ y, s.regs a = some y → (y ≠ 0 ↔ tk = true)
  fall : tk = false → z.pc = s.pc+1

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {s z : State} {r : Rec}
  {g : Guard Reg} {tk : Bool}

theorem along (hg : Goes s.regs s.pc z.pc) (hz : z.pc ≠ 3212) : ∃ g tk, Route s z g tk := by
  rcases hg with hg | ⟨hf,he,hb⟩ | ⟨j,g,hl,hj,ha⟩
  · exact (hz hg).elim
  · by_cases h : ∃ j g, line s.pc = (g,.bra j)
    · obtain ⟨j,g,hl⟩ := h
      obtain ⟨a,b,rfl,ha⟩ := hb _ _ hl
      refine ⟨some (a,b), false, fun f h => ?_, ?_, fun _ => hf⟩
      · rw [hl, edges] at h
        rw [hf,hl]
        exact (Bool.and_eq_true_iff.1 h).2
      · rintro _ _ h y hy
        cases h
        simp [ha _ hy]
    · refine ⟨none,false, fun f h' => ?_, by intros; contradiction,fun _ => hf⟩
      rw [hf]
      unfold edges at h'
      split at h'
      · contradiction
      · rename_i j hj
        exact (h ⟨j,(line s.pc).1, Prod.ext rfl hj⟩).elim
      · exact h'
  · refine ⟨g,true, fun f h => ?_, fun a b h y hy => iff_of_true (ha a b h y hy) rfl, by simp⟩
    rw [hl, edges] at h
    rw [hj, hl]
    exact (Bool.and_eq_true_iff.1 h).1

def zoneTo (p q : Nat) (g : Guard Reg) (tk : Bool) : Bool :=
  decide (zone p = zone q) || (List.range 384).all fun x =>
    !(zone p).has x || (zone q).has x || match g with
      | some (a,_) => (valAt p 0 true x 0 a).any fun y => (y != 0) != tk
      | none => false

theorem Route.zone (h : Setup k d) (he : Route s z g tk)
    (hk : Known s.pc t.2.val s.regs) (hz : (Shield.zone s.pc).has t.2.val = true)
    (hc : zoneTo s.pc z.pc g tk = true) : (Shield.zone z.pc).has t.2.val = true := by
  rw [zoneTo, Bool.or_eq_true] at hc
  rcases hc with hc | hc
  · rw [← of_decide_eq_true hc]; exact hz
  have ha := List.all_eq_true.1 hc _ (List.mem_range.2 (h.thread t))
  rw [hz, Bool.not_true, Bool.false_or, Bool.or_eq_true] at ha
  rcases ha with ha | ha
  · exact ha
  cases g with
  | none => cases ha
  | some g =>
    obtain ⟨a,b⟩ := g
    obtain ⟨y,hy,hn⟩ := opt_any ha
    have hv := he.guard a b rfl y (hk.valAt (lane := true) (key := 0) hy)
    cases tk <;> simp_all

end Lachesis.SparseAttention.Shield
