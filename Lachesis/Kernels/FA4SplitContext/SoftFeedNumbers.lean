import Kernels.FA4SplitContext.SoftFeedTurn
import Kernels.FA4SplitContext.SoftMarks

/-! # The generation at each score test and probability notification -/
namespace Lachesis.FA4SplitContext.Soft.Feed
open Front Flow Prepare Tile Link
open Dispatch (Location Record)
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f : Launched}
  {t : S.Thread} {B : Block c} {D : Transcript} {x : Entry Location}

theorem scores (hw : t.2.2.val<256) (pos : 0<size B) :
    Numbers (trace p f t B D) 1 (event t 96) (scoreAt p f t B) (size B) where
  sorted {i j} lt _ := by
    unfold scoreAt
    exact lt_of_lt_of_le (earlier_block lt (by
      have := width_le (f:=f) (t:=t); split <;> omega)) (Nat.le_add_right _ _)
  placed {i} h := by
    refine ⟨_,read_input h,?_⟩
    rintro _ _ ⟨v,w,rfl⟩ _
    exact count_wake rfl
  only {i x m r} h shape use := by
    obtain ⟨op,_,raw⟩ := Link.marked use
    obtain ⟨j,hj,⟨_,at_,_⟩|⟨no,_⟩⟩ := position pos h shape
      (.score t.2.1.val (stage t.2.2.val) op (by unfold stage; omega) raw)
    · exact ⟨j,hj,at_⟩
    cases no

theorem low (hw : t.2.2.val<256) (pos : 0<size B) :
    Numbers (trace p f t B D) 0 (event t 112) (fun i => atBlock p f t B i+11) (size B) where
  sorted {i j} lt _ := lt_of_lt_of_le
    (earlier_block lt (lt_of_lt_of_le (by decide : 11 < 18) width_le)) (Nat.le_add_right _ _)
  placed {i} h := by
    refine ⟨_,lower_signal h,?_⟩
    rintro _ _ ⟨v,rfl⟩ _
    exact count_update (v:=v) rfl
  only {i x m r} h shape use := by
    obtain ⟨v,raw⟩ := update_mark use
    obtain ⟨j,hj,⟨no,_⟩|⟨_,⟨at_,_⟩|⟨_,e,_⟩⟩⟩ := position pos h shape
      (.signal t.2.1.val (flag t.2.2.val 112) 1 0 v (by unfold flag stage; omega) raw)
    · cases no
    · exact ⟨j,hj,at_⟩
    unfold flag at e; omega

theorem high (hw : t.2.2.val<256) (pos : 0<size B) (won : lead f t=(S.prog.env t).lane) :
    Numbers (trace p f t B D) 0 (event t 128) (fun i => atBlock p f t B i+17) (size B) where
  sorted {i j} lt _ := lt_of_lt_of_le
    (earlier_block lt (lt_of_lt_of_le (by decide : 17 < 18) width_le)) (Nat.le_add_right _ _)
  placed {i} h := by
    refine ⟨_,upper_signal h won,?_⟩
    rintro _ _ ⟨v,rfl⟩ _
    exact count_update (v:=v) rfl
  only {i x m r} h shape use := by
    obtain ⟨v,raw⟩ := update_mark use
    obtain ⟨j,hj,⟨no,_⟩|⟨_,⟨_,e⟩|⟨at_,_⟩⟩⟩ := position pos h shape
      (.signal t.2.1.val (flag t.2.2.val 128) 1 0 v (by unfold flag stage; omega) raw)
    · cases no
    · unfold flag at e; omega
    exact ⟨j,hj,at_⟩

end Lachesis.FA4SplitContext.Soft.Feed
#print axioms Lachesis.FA4SplitContext.Soft.Feed.scores
#print axioms Lachesis.FA4SplitContext.Soft.Feed.high
