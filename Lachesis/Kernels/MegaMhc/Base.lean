import Kernels.MegaMhc.Aim
import Kernels.MegaMhc.Hold
import Kernels.MegaMhc.Follow

/-! # Only the allocation says where a block's columns begin

A thread's registers hold what the rows say at every line that it comes to (`held`), and what they hold keeps every write but line 53's off the word at 226584, where the allocation leaves its first column (`base_kept`). -/

namespace Lachesis.MegaMhc
open Front Flow

set_option maxRecDepth 100000

/-- `n` bytes from such an address on lie off the word at 1024 + 226584. -/
def Form.clears (n : Nat) : Form → Bool
  | .num c X => Nat.ble (c + X + n) 227608 || Nat.ble 227612 c
  | .lin _ b m c X => (List.range (b + 1)).all fun y => let a := (m * y + c) % 2 ^ 32; Nat.blt (a + X) (2 ^ 32) && (Nat.ble (a + X + n) 227608 || Nat.ble 227612 a)
  | .any => false

theorem Form.clears_ok {f : Form} {n x o : Nat} {R : Nat → Option Nat} (h : f.clears n = true) (hf : f.Of R x) (h1 : x ≤ 1024 + o) (h2 : 1024 + o < x + n) : ¬(226584 ≤ o ∧ o < 226588) := by
  cases f with
  | any => cases h
  | num c X =>
    simp only [clears, Bool.or_eq_true, Nat.ble_eq] at h
    obtain ⟨h3, h4⟩ := hf; omega
  | lin v b m c X =>
    obtain ⟨y, h3, z, h4, -, rfl⟩ := hf
    have h5 := List.all_eq_true.1 h y (List.mem_range.2 (by omega))
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at h5
    obtain ⟨h5, h6⟩ := h5
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show z < 2 ^ 32 by omega), Nat.mod_eq_of_lt (by omega)] at h1 h2
    omega

def mapOk (A : List Held) : Instr Nat → Bool
  | .cpBulk .cluster (.sp .global) _ a .. => ((srcForm A a).bind Form.fixed).elim false fun n => (List.range 8).any fun j => Nat.beq n (paramGeneric + (j + 1) * slotSize)
  | _ => true

noncomputable def aimOk (p : Nat) : Bool :=
  let A := alive p
  let i := (line p).2
  Nat.beq p 53 || (aimed i && mapOk A i && (aims (fun a => (srcForm A a).bind Form.fixed) i).all fun (a, n) => (srcForm A a).elim false (·.clears n))

theorem aim0 : ((List.range 600).all aimOk) = true := by decide +kernel
theorem aim1 : ((List.range 900).all fun j => aimOk (600 + j)) = true := by decide +kernel
theorem aim2 : ((List.range 900).all fun j => aimOk (1500 + j)) = true := by decide +kernel
theorem aim3 : ((List.range 900).all fun j => aimOk (2400 + j)) = true := by decide +kernel
theorem aim4 : ((List.range 888).all fun j => aimOk (3300 + j)) = true := by decide +kernel

theorem all_aim {p : Nat} (hp : p < 4188) : aimOk p = true := by
  have key : ∀ {a n : Nat}, ((List.range n).all fun j => aimOk (a + j)) = true → a ≤ p → p < a + n → aimOk p = true := fun {a n} h h1 h2 => by
    have := List.all_eq_true.1 h (p - a) (List.mem_range.2 (by omega))
    rwa [Nat.add_sub_cancel' h1] at this
  by_cases h0 : p < 600
  · exact List.all_eq_true.1 aim0 p (List.mem_range.2 h0)
  by_cases h1 : p < 1500
  · exact key aim1 (by omega) h1
  by_cases h2 : p < 2400
  · exact key aim2 (by omega) h2
  by_cases h3 : p < 3300
  · exact key aim3 (by omega) h3
  · exact key aim4 (by omega) (by omega)

theorem all_hold {p : Nat} (hp : p < 4188) : holdOk p = true := by
  have key : ∀ {a n : Nat}, ((List.range n).all fun j => holdOk (a + j)) = true → a ≤ p → p < a + n → holdOk p = true := fun {a n} h h1 h2 => by
    have := List.all_eq_true.1 h (p - a) (List.mem_range.2 (by omega))
    rwa [Nat.add_sub_cancel' h1] at this
  have hq := Nat.div_add_mod p 300
  have hm := Nat.mod_lt p (show 0 < 300 by decide)
  have hd : p / 300 < 14 := by omega
  interval_cases hc : p / 300
  · exact key hold0 (by omega) (by omega)
  · exact key hold1 (by omega) (by omega)
  · exact key hold2 (by omega) (by omega)
  · exact key hold3 (by omega) (by omega)
  · exact key hold4 (by omega) (by omega)
  · exact key hold5 (by omega) (by omega)
  · exact key hold6 (by omega) (by omega)
  · exact key hold7 (by omega) (by omega)
  · exact key hold8 (by omega) (by omega)
  · exact key hold9 (by omega) (by omega)
  · exact key hold10 (by omega) (by omega)
  · exact key hold11 (by omega) (by omega)
  · exact key hold12 (by omega) (by omega)
  · exact key hold13 (by omega) (by omega)

variable {k : Job} {t : Thread k} (h : Setup k)
include h

/-- **At every line that a thread comes to its registers hold what the rows say.** -/
theorem held {rs : List (StepOut Loc)} {st : Nat → State} (T : Tape (env k t) rs st) : ∀ {i : Nat}, i ≤ rs.length → (st i).pc < (env k t).code.length → Holds (alive (st i).pc) (st i).regs
  | 0, _, _ => by
    rw [T.start, h.entry, h.initial]
    have hl : t.2.val % 32 ≤ 127 := by omega
    have r0 : ∀ w ∈ alive 0 ++ alive tlen, w.r < 2 ∧ (w.r = 1 → Form.le (.num 0 127) w.f = true) ∧ (w.r = 0 → Form.any.le w.f = true) := by decide +kernel
    intro w hw
    have hw : w ∈ alive 0 ++ alive tlen := by split at hw <;> simp [hw]
    obtain ⟨h1, h2, h3⟩ := r0 w hw
    obtain h4 | h4 : w.r = 0 ∨ w.r = 1 := by omega
    · exact ⟨t.2.val, by rw [h4]; rfl, Form.le_ok (h3 h4) trivial⟩
    · exact ⟨t.2.val % 32, by rw [h4]; rfl, Form.le_ok (h2 h4) ⟨Nat.zero_le _, by omega⟩⟩
  | i + 1, hi, hp => by
    have hr : rs[i]? = some rs[i] := List.getElem?_eq_getElem (by omega)
    have hn := T.next hr
    obtain ⟨g, i0, hc⟩ : ∃ g i0, (env k t).code[(st i).pc]? = some (g, i0) := by
      generalize rs[i] = r, st (i + 1) = z at hn
      rcases hn with hv | hv
      · unfold Valid at hv; split at hv
        · exact ⟨_, _, by assumption⟩
        · cases hv
      · cases hv with
        | error _ l | unset l => exact ⟨_, _, l⟩
    obtain ⟨hl, hf⟩ := h.coded t _ _ hc
    have hlt := (List.getElem?_eq_some_iff.1 hc).1
    have H := held T (i := i) (by omega) hlt
    have hlt' : (st i).pc < 4188 := by rw [h.length] at hlt; unfold tlen at hlt; split at hlt <;> omega
    have hk := all_hold hlt'
    unfold holdOk at hk
    rw [Bool.and_eq_true, ← hl] at hk
    have hf' : formed i0 = true := by simp only [lineOk, Bool.and_eq_true] at hf; exact hf.1.1.1
    rcases (went hc hf' hn).1 with hs | hs
    · intro w hw
      exact row_ok (h.window t) hc hf H hn (List.all_eq_true.1 (List.all_eq_true.1 hk.2 _ hs) w hw)
    · omega

/-- **No line but 53 writes the word at 226584.** -/
theorem base_kept {rs : List (StepOut Loc)} {st : Nat → State} (T : Tape (env k t) rs st) {i : Nat} {r : StepOut Loc} (hr : rs[i]? = some r) (hp : (st i).pc ≠ 53) {c o : Nat} (ho : 226584 ≤ o ∧ o < 226588) : ¬Marks k r (sm k c o) := by
  intro hm
  have hn := T.next hr
  have hi : i < rs.length := (List.getElem?_eq_some_iff.1 hr).1
  have key : ∀ {R : Nat → Option Nat} {q : StepOut Loc} {z : State}, (∀ d n, (st i).regs d = some n → R d = some n) → Valid (env k t) { st i with regs := R } q z → ¬Marks k q (sm k c o) := by
    intro R q z hR hv hm
    unfold Valid at hv; dsimp only at hv
    split at hv
    swap
    · cases hv
    rename_i g i0 hc
    obtain ⟨told, pick, hst⟩ := hv
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
    obtain ⟨g0, -, hst⟩ := hst
    cases g0 with
    | false => cases hst; simp [Marks] at hm
    | true =>
      have ht : Took (env k t) { st i with regs := R } i0 q z := ⟨told, pick, by simpa using hst⟩
      obtain ⟨hl, hf⟩ := h.coded t _ _ hc
      have hlt := (List.getElem?_eq_some_iff.1 hc).1
      have H : Holds (alive (st i).pc) R := by
        intro w hw
        obtain ⟨n, h1, h2⟩ := held h T hi.le hlt w hw
        refine ⟨n, hR _ _ h1, ?_⟩
        cases hf : w.f with
        | lin v b m c X => rw [hf] at h2; obtain ⟨y, h3, x, h4, h5, h6⟩ := h2; exact ⟨y, h3, x, h4, hR _ _ h5, h6⟩
        | _ => rw [hf] at h2; exact h2
      have ha := all_aim (p := (st i).pc) (by rw [h.length] at hlt; unfold tlen at hlt; split at hlt <;> omega)
      unfold aimOk at ha
      rw [Bool.or_eq_true, Nat.beq_eq, or_iff_right hp, ← hl, Bool.and_eq_true, Bool.and_eq_true] at ha
      obtain ⟨⟨h1, h2⟩, h3⟩ := ha
      have fx : ∀ {a : Src Nat} {n : Nat}, (srcForm (alive (st i).pc) a).bind Form.fixed = some n → TState.val (env k t) { st i with regs := R } a = some n := fun {a n} hf => by
        obtain ⟨f, h4, h5⟩ := Option.bind_eq_some_iff.1 hf
        obtain ⟨x, h6, h7⟩ := src_ok (e := env k t) (s := { st i with regs := R }) (h.window t) H h4
        rw [h6, Form.fixed_ok h5 h7]
      have hM : Mapped (TState.val (env k t) { st i with regs := R }) i0 := by
        unfold Mapped; split
        · simp only [mapOk] at h2
          cases hx : (srcForm (alive (st i).pc) _).bind Form.fixed with
          | none => rw [hx] at h2; cases h2
          | some n =>
            rw [hx] at h2
            obtain ⟨j, h4, h5⟩ := List.any_eq_true.1 h2
            rw [Nat.beq_eq] at h5
            exact ⟨j, List.mem_range.1 h4, h5 ▸ fx hx⟩
        · trivial
      obtain ⟨a, n, x, h4, h5, h6, h7⟩ := marks_aim h hM h1 ht hm
      have e : aims (TState.val (env k t) { st i with regs := R }) i0 = aims (fun a => (srcForm (alive (st i).pc) a).bind Form.fixed) i0 := by
        unfold aims; split <;> try rfl
        simp only [mapOk] at h2
        rename_i a _ _
        cases hx : (srcForm (alive (st i).pc) a).bind Form.fixed with
        | none => rw [hx] at h2; cases h2
        | some n => rw [fx hx]
      rw [e] at h4
      have h8 := List.all_eq_true.1 h3 _ h4
      dsimp only at h8
      cases hx : srcForm (alive (st i).pc) a with
      | none => rw [hx] at h8; cases h8
      | some f =>
        rw [hx] at h8
        obtain ⟨x', h9, h10⟩ := src_ok (e := env k t) (s := { st i with regs := R }) (h.window t) H hx
        cases h5.symm.trans h9
        exact Form.clears_ok h8 h10 h6 h7 ho
  generalize st (i + 1) = z at hn
  rcases hn with hv | hv
  · exact key (R := (st i).regs) (fun _ _ h => h) hv hm
  · cases hv with
    | error => simp [Marks, StepOut.fail] at hm
    | unset _ _ fill does _ =>
      refine key fill does ?_
      rcases hm with h1 | ⟨st', h1, b, hb, h2⟩
      · exact .inl h1
      · rcases List.mem_append.1 h1 with h1 | h1
        · exact .inr ⟨st', h1, b, hb, h2⟩
        · rw [List.mem_singleton] at h1; subst h1; simp at hb
end Lachesis.MegaMhc
