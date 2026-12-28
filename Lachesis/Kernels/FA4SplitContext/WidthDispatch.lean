import Kernels.FA4SplitContext.WidthCode
import Kernels.FA4SplitContext.WidthBring
import Kernels.FA4SplitContext.WidthBroadcast
import Kernels.FA4SplitContext.MapProtectWarp

/-! # Only forward's warp fourteen can be poised at a copy -/
namespace Lachesis.FA4SplitContext.Tile.Width
open Front Flow Prepare
open Dispatch (Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {i : Nat}

private theorem route {rs : List Record} (seen : H.Present t)
    (run : Run (S.prog.env t) s rs z) (eq : rs = (H.runs t).drop i) :
    Corr.Route H t i s rs.length z := by
  induction rs generalizing s i with
  | nil =>
    obtain rfl : z = s := run
    exact .done _ _
  | cons r rs ih =>
    obtain ⟨y,step,tail⟩ := run
    have head : (H.runs t)[i]? = some r := by
      have raw : ((H.runs t).drop i)[0]? = some r := by rw [← eq] <;> rfl
      rw [List.getElem?_drop,Nat.add_zero] at raw
      exact raw
    refine .step (.inl step) (History.Present.visible H seen head) (ih tail ?_)
    rw [← List.drop_drop,← eq]
    rfl

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 16384 in
theorem loader (F : Frame H) (C : Copy H t z)
    (run : Run (S.prog.env t) (S.prog.env t).start (H.runs t) z) : t.2.2.val/32 = 14 := by
  have lim := (limits H C.ht).2
  have a25 := fetch C run
  have a26 := alu C (v:=1024) a25 rfl rfl rfl rfl rfl rfl
  have a27 := broadcast C F (val:=1024) a26 rfl rfl rfl (by decide) (by decide) rfl rfl
  have a28 := alu C (v:=t.2.2.val) a27 rfl rfl rfl rfl rfl rfl
  have e : AluOp.apply (.shr 32 false) [t.2.2.val,5] = t.2.2.val/32 := by
    rw [a_shr,Nat.mod_eq_of_lt (by omega),Nat.shiftRight_eq_div_pow]
    rfl
  have a29 := alu C a28 rfl rfl rfl rfl rfl e
  have a30 := broadcast C F (val:=t.2.2.val/32) a29 rfl rfl rfl (by omega) (by decide) rfl rfl
  have a31 := broadcast C F (val:=t.2.2.val/32) a30 rfl rfl rfl (by omega) (by decide) rfl rfl
  obtain ⟨b,at_,tail⟩ := a31
  have path := route C.seen tail (i:=33) rfl
  refine (atDispatch C.ht path at_.pc ?_).2 C.lo C.hi
  intro x v hx
  refine at_.kn (Keeps.lookup ?_ hx)
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Tile.Width

namespace Lachesis.FA4SplitContext.Tile
open Front Flow
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s : State}

theorem bulk_dispatch (H : History c S p f a) (F : Frame H) (all : ∀ t, H.Present t)
    (run : Run (S.prog.env t) (S.prog.env t).start (H.runs t) s)
    {g dw sw dst src sz mb cm group}
    (code : (S.prog.env t).code[s.pc]? = some (g,.cpBulk dw sw dst src sz mb cm group)) :
    t.1.val = 1 ∧ t.2.2.val/32 = 14 ∧
      ∃ b cs, dw = .sp .shared ∧ sw = .sp .global ∧ sz = .tile [cs] ∧
        mb = some b ∧ cm = none ∧ group = false := by
  obtain ⟨ht,lo,hi,shape⟩ := Width.code H code
  exact ⟨ht,Width.loader F ⟨ht,all t,lo,hi⟩ run,shape⟩

end Lachesis.FA4SplitContext.Tile
#print axioms Lachesis.FA4SplitContext.Tile.bulk_dispatch
