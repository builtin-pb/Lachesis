import Kernels.TopkMask.LaneValid
import Kernels.TopkMask.LaneHistory
import Proofs.Kit.ByLocation

/-! # Resource safety

All noninitial accesses to a resource word come from a meeting.
Every such access reads the object, including each writer. Therefore
no write blindly overwrites an object and no data read can get one.
Each pair is atomic on the same singleton footprint.
-/

namespace Lachesis.TopkMask.History
open Front Exec

theorem initial_clear (S : Launches) (l : Option Nat × Loc) :
    (S.prog.init l).owed = false := by
  rcases l with ⟨_|k,l⟩
  · cases l <;> try rfl
    case heap m b =>
      change (match S.init m b with | some n => Val.num n.val | none => .leftover).owed = false
      split <;> rfl
  · change (S.launches[k]?.elim .leftover fun g => g.ℓ.init g.d l).owed = false
    cases S.launches[k]? with
    | none => rfl
    | some g => exact g.ℓ.init_owed g.d l

variable {S : Launches} {H : History S} {e : H.E} {l : Option Nat × Loc}

def Resources (H : History S) : Prop :=
  ∀ {e l}, H.X.space l = .res → ¬H.X.IsInit e → H.X.IsMemOp e → H.X.In e l →
    ∃ t i k x r m pc, ∃ j : Nat, H.X.ev e = .own t (t,i) k x ∧
      (H.runs t)[i]? = some r ∧ Lane.Meeting t m pc r ∧
      (r.own[k]?).bind (·[j]?) = some x

namespace Resources

theorem safe (h : H.Resources) (hs : H.X.space l = .res) :
    ¬H.X.RaceAt l ∧ H.X.FedAt l := by
  constructor
  · rintro ⟨_,_,w,mem,ha,hb,la,lb,_,na,_⟩
    obtain ⟨_,_,_,_,_,_,_,_,ea,_,ma,xa⟩ := h hs ha (.inr w) la
    obtain ⟨_,_,_,_,_,_,_,_,eb,_,mb,xb⟩ := h hs hb mem lb
    exact na (ma.atomic mb ea eb xa xb (.inr w) mem la lb)
  · intro r w hr hi ho hl
    obtain ⟨_,_,_,_,_,_,_,_,ev,_,hm,hx⟩ := h hs hi (.inl hr) hl
    exact (Bool.false_ne_true (ho.symm.trans (hm.word ev hx (.inl hr) hl).2.2.1)).elim

theorem reads (h : H.Resources) (hs : H.X.space l = .res)
    (hi : ¬H.X.IsInit e) (hw : H.X.Writes e) (hl : H.X.In e l) : H.X.Reads e := by
  obtain ⟨_,_,_,_,_,_,_,_,ev,_,hm,hx⟩ := h hs hi (.inr hw) hl
  exact (hm.word ev hx (.inr hw) hl).2.1

end Resources
end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.Resources.safe
