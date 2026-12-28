import Kernels.FA4SplitContext.KVLaw

/-! # Both ends of the exchange use the same eight shared bytes -/
namespace Lachesis.FA4SplitContext.Tile.KV
open Front Flow Exec Ring2
open Corr.Fix (Block)
open Loader (Runner)
open Matrix (Reader)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {B : Block c}
  {R : Runner H B t} {M : Reader H B u} {s i j k m n d p' : Nat}
  {e w q : H.E} {full : Bool}

theorem Arr.uses (a : Arr R M s full m d e) :
    H.X.fp e = shared t.2.1.val (atWord s full) 8 ∧ H.X.Reads e ∧ H.X.obj e := by
  cases a with
  | fill h =>
    have at_ := h.at_
    split at at_
    · obtain ⟨_,_,_,A⟩ := at_
      refine ⟨?_,by rw [Exec.Reads,acc?,A.event];rfl,by rw [obj,acc?,A.event];rfl⟩
      rw [W15.shared_fp A.event,gen_full];rfl
    obtain ⟨_,_,_,_,_,ev,_⟩ := at_
    refine ⟨?_,by rw [Exec.Reads,acc?,ev];rfl,by rw [obj,acc?,ev];rfl⟩
    rw [fp_unit ev,gen_full]
    simp only [Access.signal,shared,List.map_map]
    rfl
  | give _ gave =>
    obtain ⟨_,_,_,A⟩ := gave
    refine ⟨?_,by rw [Exec.Reads,acc?,A.event];rfl,by rw [obj,acc?,A.event];rfl⟩
    rw [fp_unit A.event,gen_empty,← M.owner,R.owner]
    simp only [Access.signal,shared,List.map_map]
    rfl

theorem Wait.uses (a : Wait R M s full m q) :
    H.X.fp q = shared t.2.1.val (atWord s full) 8 ∧ H.X.Reads q ∧ H.X.obj q := by
  cases a with
  | test h =>
    obtain ⟨_,_,_,_,A⟩ := h
    refine ⟨?_,by rw [Exec.Reads,acc?,A.event];rfl,by rw [obj,acc?,A.event];rfl⟩
    rw [W15.shared_fp A.event,gen_full,gen_empty];rfl
  | use _ h =>
    obtain ⟨_,_,A⟩ := h
    refine ⟨?_,by rw [Exec.Reads,acc?,A.event];rfl,by rw [obj,acc?,A.event];rfl⟩
    rw [W15.shared_fp A.event,gen_full,← M.owner,R.owner];rfl

theorem isolated (hs : s<4)
    (label : ∀ e, Low.Sender H t.2.1.val (atWord s full) e → (plan R M s).Arr full e)
    (active : (plan R M s).Active full ∨
      ∃ e, H.X.fp e = shared t.2.1.val (atWord s full) 8 ∧ H.X.Reads e ∧ H.X.obj e) :
    ∃ z, H.X.fp z = shared t.2.1.val (atWord s full) 8 ∧ (plan R M s).Word H.X full z := by
  have ok : Low.slot (atWord s full) := by
    unfold atWord Low.slot fullOff emptyOff
    split <;> omega
  refine Low.word M.frame (Tile.barriers M.frame) ok ?_ ?_ (fun e h _ => label e h) active
  · change (mode s full).state 0 ∅ = _
    have cap : (Low.site (atWord s full)).2.val=1 := by
      interval_cases s <;> cases full <;> rfl
    rw [cap]
    unfold mode
    split_ifs <;> rfl
  rintro e (⟨_,_,h⟩|⟨_,h⟩)
  · exact Arr.uses h
  exact Wait.uses h

end Lachesis.FA4SplitContext.Tile.KV
#print axioms Lachesis.FA4SplitContext.Tile.KV.isolated
