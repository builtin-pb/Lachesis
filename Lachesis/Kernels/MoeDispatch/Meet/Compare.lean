import Kernels.MoeDispatch.Meet.Index

/-! # The order of the sites of a warp

Offers appear in strictly increasing order of their meeting numbers.
An observed offer can be located in a walk even if the walk extends
beyond the issued prefix. -/

namespace Lachesis.Dispatch.Meet
open Front Warp
open AllReduce.Meet (advance)
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {allow : Record → Prop} {P : H.Prefix t allow}
    {i j k m n a b pc last : Nat} {rs : Actions} {reg : Flow.Regs}
    {o p : Offer} {x y : Offers}
    (w : P.toTrack.Walk 0 n pc last reg rs)
include w

theorem ordinal (hi : i < n) (off : MeetR (P.recd i) ((S.prog.env t).meet a m) o x) :
    (P.state i).meets = m := by
  obtain ⟨_,eq,_⟩ := advance (P.toTrack.next i (w.path.at_step (Nat.zero_le i) hi).1) off
  simp only [History.meet,Prod.mk.injEq,Loc.meet.injEq] at eq
  omega

theorem earlier (hi : i < n) (left : MeetR (P.recd i) ((S.prog.env t).meet a m) o x)
    (hj : j < n) (right : MeetR (P.recd j) ((S.prog.env t).meet b k) p y)
    (lt : i < j) : m < k := by
  have live u hu := (w.path.at_step (Nat.zero_le u) hu).1
  have lo := bound (P := P) (fun u _ h => live u (h.trans hj)) (show i+1 ≤ j from lt)
  rw [increment (live i hi) left,ordinal w hi left,ordinal w hj right] at lo
  exact lo

theorem equal (hi : i < n) (left : MeetR (P.recd i) ((S.prog.env t).meet a m) o x)
    (hj : j < n) (right : MeetR (P.recd j) ((S.prog.env t).meet b m) p y) : i = j := by
  rcases lt_trichotomy i j with lt|eq|lt
  · exact (lt_irrefl _ (earlier w hi left hj right lt)).elim
  · exact eq
  · exact (lt_irrefl _ (earlier w hj right hi left lt)).elim

theorem ordered (hi : i < n) (left : MeetR (P.recd i) ((S.prog.env t).meet a m) o x)
    (hj : j < n) (right : MeetR (P.recd j) ((S.prog.env t).meet b k) p y)
    (lt : m < k) : i < j := by
  rcases lt_trichotomy i j with l|rfl|l
  · exact l
  · exact (lt.ne ((ordinal w hi left).symm.trans (ordinal w hj right))).elim
  · exact (lt.asymm (earlier w hj right hi left l)).elim

end Lachesis.Dispatch.Meet
