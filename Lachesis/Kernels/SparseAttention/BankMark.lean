import Kernels.SparseAttention.BankTouch
import Kernels.SparseAttention.BankBasic
import Kernels.SparseAttention.HangProject
import Kernels.SparseAttention.AtTick

/-! # Recovering the position of a barrier instruction from a raw prefix

Different witnesses for a path can make different arithmetic choices.
They agree on which records communicate through the pipeline words. -/

namespace Lachesis.SparseAttention
open Front

def MbOp.offset : MbOp → Nat
  | .wait o _ | .arrive o _ _ => o

namespace Bank

variable {boot : Prop} {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {a : MbOp} {r : Rec} {o b c i : Nat} {tick : Option MbOp}

theorem Tag.word (h : Tag b a r) : Word a.offset := by
  cases h <;> simp only [MbOp.offset] <;> first | assumption | (unfold Word; decide)

theorem Tag.hit (tag : Tag b a r) (cell : Cell o) (ht : Touch r (sm c o)) :
    sm c o ∈ mb b a.offset := by
  cases tag with
  | wait h => simpa [MbOp.offset,Touch,Shield.waitRec] using ht
  | arrive h _ => simpa [MbOp.offset,Touch,Shield.arriveRec] using ht
  | commit h _ | complete h _ _ | rotary => simpa [MbOp.offset,Touch,Access.signal] using ht
  | request =>
    simp [Touch,Shield.askRec,Access.signal,mb,CLC.mem_word] at ht
    unfold Cell at cell
    omega
  | tile h _ _ read write zero =>
    have no {ls : List Loc} (h : Clean ls) : sm c o ∉ ls :=
      fun e => (h _ e c o rfl).1 cell
    unfold tileRec at ht
    split at ht <;> simp [Touch,Access.signal,no read,no write,no zero] at ht <;> exact ht

theorem Tag.visible (tag : Tag c a r) : Touch r (sm c a.offset) := by
  cases tag with
  | tile _ _ _ _ _ _ =>
    unfold tileRec
    split <;> simp [Touch,MbOp.offset,Access.signal,mb,CLC.mem_word]
  | _ =>
    simp [Touch,MbOp.offset,Shield.waitRec,Shield.arriveRec,Shield.askRec,
      Access.signal,mb,CLC.mem_word]

theorem Tag.old (tag : Tag c a r) (w : Nat × MbCount) : r ≠ History.fresh c w := by
  cases tag <;> intro e <;> cases e

def kept (a : MbOp) : Bool := decide (a.offset < 229624)

def Mark (c : Nat) (r : Rec) : Prop :=
  (∃ o, Cell o ∧ Touch r (sm c o)) ∧ ∀ w, r ≠ History.fresh c w

theorem Packet.mark (pkt : Packet boot t tick r) :
    Mark t.1 r ↔ tick.any kept := by
  constructor
  · rintro ⟨⟨o,ho,touch⟩,old⟩
    rcases pkt.touch ho touch with ⟨w,_,e⟩|⟨op,rfl,tag⟩
    · exact (old w e).elim
    have := (CLC.mem_word.mp (tag.hit ho touch)).2.1
    change decide (op.offset < 229624) = true
    exact decide_eq_true (this.trans_lt ho.2)
  · cases pkt with
    | tick tag =>
      intro e
      exact ⟨⟨_,⟨tag.word.1,of_decide_eq_true e⟩,tag.visible⟩,tag.old⟩
    | _ => intro e; cases e

end Bank
end Lachesis.SparseAttention
