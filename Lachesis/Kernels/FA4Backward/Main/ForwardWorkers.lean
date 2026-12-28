import Kernels.FA4Backward.Main.ForwardSectors

/-! # The issuer and loader cuts have no joint CTA syncs -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Load Main.Bundle

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {i j : Nat}

open private book_turn from Kernels.FA4Backward.Main.ForwardPages in
private theorem loading_votes (D : Setup S) (i : Nat) (sw : SameWarp t u) :
    (loadingEnd D i t).filterMap point = (loadingEnd D i u).filterMap point := by
  unfold loadingEnd
  rw [work_eq D sw.2.1]
  split
  · unfold readsLast
    simp only [wake,List.filterMap_append,skip_poll,expect_points,tensor_points,wake_points]
  exact book_turn D sw .q true i

open private book_turn from Kernels.FA4Backward.Main.ForwardPages in
private theorem emitting_votes (D : Setup S) (i : Nat) (sw : SameWarp t u) (even : block t%2 = 0) (first : Bool) :
    (emitEnd D first i t).filterMap point = (emitEnd D first i u).filterMap point := by
  cases first
  · have same := book_turn D sw .q false i
    simp only [Load.Feed.book,Load.Feed.localWord,even,← sw.2.1,Bool.false_eq_true,
      ↓reduceIte,mmaBook,work_eq D sw.2.1] at same
    simp only [emitEnd,Bool.false_eq_true,↓reduceIte,work_eq D sw.2.1]
    cases i with
    | zero => exact same
    | succ i =>
      rw [Book.sandwich,Book.sandwich] at same
      rw [issuedPage,issuedPage,work_eq D sw.2.1]
      split
      · next hi => simpa only [ite_eq_left hi] using same
      next hi =>
        simp only [ite_eq_right hi,lastTwo,List.filterMap_append,Issuer.waitAt,
          List.filterMap_cons,List.filterMap_nil,Issuer.after,fixed,Act.poll,
          point,List.append_nil] at same
        exact same
  simp only [emitEnd,↓reduceIte]
  cases i with
  | zero =>
    simp only [early,early0,a887,a960,Issuer.waitAt,Issuer.after,Chunks.score,
      Issuer.report,picked,List.filterMap_append,gate_points,List.filterMap_cons,List.filterMap_nil,
      eight_points,Act.poll,Act.commitBoth,fixed,elect,together]
      <;> simp only [point,ite_self]
  | succ i =>
    simp only [early,work_eq D sw.2.1]
    split <;>
      simp only [earlyTurn,earlyLast,Issuer.a1114,a1117,a1210,aK,Issuer.waitAt,Issuer.after,
        Chunks.score,Chunks.kv,Issuer.report,picked,List.filterMap_append,gate_points,
        List.filterMap_cons,List.filterMap_nil,eight_points,Act.poll,Act.commitBoth,
        fixed,elect,together]
      <;> simp only [point,ite_self]

def Loader (D : Setup S) (i : Nat) (t : S.Thread) := warp t = 13 ∧ i ≤ work D t
def Source (D : Setup S) (i : Nat) (t : S.Thread) := Pulse.issuing t ∧ i ≤ work D t

theorem loading_band (D : Setup S) (i : Nat) :
    Band D (Loader D i) (edgeAt (loadBook D) i (loadingEnd D i)) where
  bound {_} _ w _ _ := ⟨by have := w.1; omega,by have := w.1; omega⟩
  joint {_ _ _} _ w _ _ st _ small := (isolated st small (by rw [w.1]; decide)).elim
  lanes {t u} h w hu sw := by
    have wu : Loader D i u := ⟨sw.2.2.symm.trans w.1,(work_eq D sw.2.1) ▸ w.2⟩
    refine ⟨wu,?_⟩
    rw [edgeAt,edgeAt,votes (load_path h w.1 w.2),votes (load_path hu wu.1 wu.2),loading_votes D i sw]
    exact congrArg (· + _) (base_meter D sw .q true i)

theorem emit_band (D : Setup S) (i : Nat) (first : Bool) :
    Band D (Source D i) (edgeAt (mmaBook D) i (emitEnd D first i)) where
  bound {t} _ w _ lt := by
    have le := reached_limit (emit_part D t i first)
      (show i < (mmaBook D t).count from
        show i < work D t - 1 + 2 from by have := w.2; omega)
    rw [emit_length D w.1] at le
    exact ⟨fun _ => lt.trans_le le,fun low => by rw [w.1.1] at low; omega⟩
  joint {_ _ _} _ w _ _ st _ small := (isolated st small (by rw [w.1.1])).elim
  lanes {t u} h w hu sw := by
    have wu : Source D i u :=
      ⟨⟨sw.2.2.symm.trans w.1.1,by rw [← sw.2.1,w.1.2]⟩,(work_eq D sw.2.1) ▸ w.2⟩
    refine ⟨wu,?_⟩
    rw [edgeAt,edgeAt,votes (emit_path D w.1 w.2 first),votes (emit_path D wu.1 wu.2 first),
      emitting_votes D i sw w.1.2]
    simpa only [Load.Feed.book,Load.Feed.localWord,w.1.2,wu.1.2,Bool.false_eq_true,↓reduceIte] using
      congrArg (· + ((emitEnd D first i u).filterMap point).length) (base_meter D sw .q false i)

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.emit_band
#print axioms Lachesis.Backward.Main.Forward.loading_band
