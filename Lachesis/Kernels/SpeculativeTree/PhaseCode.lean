import Kernels.SpeculativeTree.FinalFrame
import Kernels.SpeculativeTree.Possible
import Kernels.SpeculativeTree.Arrival

/-! # One barrier interval in the last grid

The table checks both arms of every branch, including the skip from 438
to 595. Only the registers needed to address shared stores are tracked.
An arrival supplies the next interval's label. A failed CTA barrier
ends the thread and has no successor in the table.
-/

namespace Lachesis.SpeculativeTree.Phase
open Front Flow

def zone (p : Nat) : List Nat :=
  if p ≤ 145 then []
  else if p ≤ 291 then [145]
  else if p ≤ 389 then [291]
  else if p ≤ 434 then [389]
  else if p ≤ 495 then [434]
  else if p ≤ 549 then [495]
  else if p ≤ 572 then [549]
  else if p ≤ 581 then [572]
  else if p ≤ 594 then [581]
  else if p ≤ 615 then [434,594]
  else if p < 660 then [615]
  else if p = 660 then [615,434,594]
  else if p = 661 then [660,291]
  else [661]

def live (p : Nat) : List Nat :=
  [15] ++
  (if 337 ≤ p ∧ p ≤ 385 then [260] else []) ++
  (if p = 384 then [307] else []) ++
  (if p = 385 then [308] else []) ++
  (if 386 ≤ p ∧ p ≤ 613 then [309] else []) ++
  (if p = 509 ∨ p = 510 then [453] else []) ++
  (if p = 510 then [454] else []) ++
  (if 511 ≤ p ∧ p ≤ 547 then [455] else []) ++
  (if p = 570 then [522] else []) ++
  (if p = 571 then [523] else [])

def computed : Nat → Nat
  | 336 => 260 | 383 => 307 | 384 => 308 | 385 => 309
  | 508 => 453 | 509 => 454 | 510 => 455 | 569 => 522 | 570 => 523
  | _ => 0

def image (u : Nat) : Nat → Nat
  | 15 => u | 260 => 7184 | 307 => u/8 | 308 => 4*(u/32) | 309 => 7184+4*(u/32)
  | 453 => 4*u | 454 => 7184 | 455 => 7184+4*u | 522 => 7184 | 523 => 7184+u
  | _ => 0

def Registers (u : Nat) (s : State) :=
  ∀ d ∈ live s.pc, s.regs d = some (image u d)

def nextPC (pc : Nat) (i : Instr Reg) : List Nat :=
  match i with
  | .bra k => [pc+1,k]
  | _ => [pc+1]

def barrier (i : Instr Reg) := decide (i = .bar (.imm 0) (.imm 0) .sync)

def quiet : Instr Reg → Bool
  | .alu .. | .ld .. | .bra .. | .shfl .. | .redux .. | .bar .. | .exit => true
  | .st _ sp .. => decide (sp = .sp .global)
  | _ => false

def stores := [287,288,289,290,387,433,494,547,571,583,587,590,593,613,659]

noncomputable def check (p : Nat) : Bool :=
  let i := (finalText.line p).2
  ((match i with | .bra _ => true | _ => decide (Sym.writes i = some i.dsts))) &&
  (decide (p ≤ 145) || quiet i || stores.contains p) &&
  (nextPC p i).all fun q =>
    decide (26 ≤ q ∧ q ≤ 679) &&
    (if barrier i then (zone q).contains p else (zone p).all (zone q).contains) &&
    (live q).all fun d => (computed p == d) || ((live p).contains d && decide (d ∉ i.dsts))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4200000 in
private theorem checked : ∀ d < 653, check (26+d) := by decide +kernel

variable {s z : State} {g : Guard Reg} {i : Instr Reg} {p q : Nat}
theorem certificate (lo : 26 ≤ p) (hi : p < 679) (hc : finalText.line p = (g,i)) :
    ((∃ k, i = .bra k) ∨ Sym.writes i = some i.dsts) ∧
    ((p ≤ 145 ∨ quiet i) ∨ p ∈ stores) ∧
    ∀ q ∈ nextPC p i, ((26 ≤ q ∧ q ≤ 679) ∧
        (if barrier i then p ∈ zone q else ∀ k ∈ zone p, k ∈ zone q)) ∧
        ∀ d ∈ live q, computed p = d ∨ d ∈ live p ∧ d ∉ i.dsts := by
  have h := checked (p-26) (by omega)
  rw [Nat.add_sub_of_le lo,check,hc] at h
  simp only [Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.contains_iff_mem,
    decide_eq_true_eq,beq_iff_eq] at h
  refine ⟨?_,h.1.2,?_⟩
  · have := h.1.1
    split at this
    · exact .inl ⟨_,rfl⟩
    · exact .inr (of_decide_eq_true this)
  · intro q hq
    obtain ⟨⟨bd,a⟩,b⟩ := h.2 q hq
    refine ⟨⟨bd,?_⟩,b⟩
    split
    next hb => rw [ite_eq_left hb] at a; exact List.contains_iff_mem.mp a
    next hb => rw [ite_eq_right hb] at a; exact fun k hk => List.contains_iff_mem.mp (List.all_eq_true.mp a k hk)

end Lachesis.SpeculativeTree.Phase
