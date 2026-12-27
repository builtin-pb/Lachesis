import Kernels.MoeDispatch.Protocol.Base

/-! # A write in the count area must occupy one of its sixteen words

The partition includes alignment padding. Return an actual word and
byte from the writing instruction, without making the padding live. -/

namespace Lachesis.Dispatch.History.Sends.Protocol
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {D : H.Sends}
    {F : Exchange.Flags H} (P : D.Protocol F) {m b : Nat} {w : H.E}

include P in
theorem count_byte (tag : Area.atByte C.capacity m b = .count)
    (wr : H.X.Writes w) (ni : ¬ H.X.IsInit w) (hit : H.X.In w (byte m b)) :
    ∃ x s y, s < 8 ∧ y < 4 ∧ b = At.received x s+y := by
  have range : 40 ≤ b ∧ b < 128 := by
    unfold Area.atByte at tag
    split_ifs at tag; omega
  cases D.by_area P.ready tag wr ni hit with
  | @count t i k act =>
    have hr : t.1.val%8 < 8 := by omega
    rcases act with ⟨hk,h⟩|⟨hk,h⟩
    · have lane := (H.prepare_dims t hk).2
      cases h with
      | received _ _ _ _ _ ev =>
        obtain ⟨_,y,hy,eq⟩ := H.at_buffer ev hr hit
        exact ⟨_,_,y,lane,hy,eq⟩
      | previous _ _ _ _ _ _ ev | phase _ _ _ _ _ ev | advance _ _ _ _ _ _ ev
      | done _ _ _ _ _ _ ev | sent _ _ _ _ _ ev =>
        obtain ⟨_,_,_,eq⟩ := H.at_buffer ev hr hit
        simp only [At.sent,At.done,Nat.zero_add] at eq
        omega
    cases h with
    | received lane _ _ _ ev =>
      obtain ⟨_,y,hy,eq⟩ := H.at_buffer ev lane hit
      exact ⟨_,_,y,hr,hy,eq⟩
    | signal lane _ _ _ ev =>
      obtain ⟨_,_,_,eq⟩ := H.at_buffer ev lane hit
      unfold At.dispatch at eq
      omega
    | countPhase _ _ _ _ ev | flagPhase _ _ _ _ ev | sent _ _ _ _ ev
    | done _ _ _ _ ev | poll _ _ _ _ ev =>
      obtain ⟨_,_,_,eq⟩ := H.at_buffer ev hr hit
      simp only [At.sent,At.done,At.dispatch,Nat.zero_add] at eq
      omega

end Lachesis.Dispatch.History.Sends.Protocol
#print axioms Lachesis.Dispatch.History.Sends.Protocol.count_byte
