import Kernels.FA4SplitContext.KVUpdate

/-! # The return path that makes a slot reusable

The next load waits for the previous generation on both words.
The matrix commit waits via the current full barrier, whose loader
had already observed the preceding empty signal. -/
namespace Lachesis.FA4SplitContext.Tile.KV
open Front Flow Exec Ring2
open Corr.Fix (Block)
open Loader (Runner)
open Matrix (Reader)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {B : Block c}
  {R : Runner H B t} {M : Reader H B u} {s i j k m n d p' : Nat}
  {e w q : H.E} {full : Bool}

theorem reuse (h : Arr R M s full (m+1) d e)
    (past : (plan R M s).Earlier H.X e) :
    ∃ q, Wait R M s full (m+1) q ∧ H.X.Before q e := by
  cases h with
  | fill paid =>
    obtain ⟨q,wait,before⟩ := paid.tests true
    exact ⟨q,.test wait,before⟩
  | give hk g =>
    obtain ⟨q,got⟩ := g.took hk
    have before : H.X.Before q e := by
      obtain ⟨_,v,st⟩ := got
      obtain ⟨_,_,_,act⟩ := g
      have lt := M.strict (Matrix.Index.take_give (Soft.size B-1) (gen s (m+1)))
      exact (Soft.Link.earlier_wait act.issuer lt st).trans
        (.single (.inl (.inr (.inl (by rw [issueOf,act.event])))))
    have use : Wait R M s true (m+2) q := .use hk got
    obtain ⟨w,a,pre,_⟩ := past true _ q use before (m+1) (Nat.lt_succ_self _) 0
      (by change 0<(mode s true).slots;rw [slots];omega)
    change Arr R M s true (m+1) 0 w at a
    cases a with
    | fill paid =>
      obtain ⟨r,test,b⟩ := paid.tests false
      exact ⟨r,.test test,b.trans (pre.trans before)⟩

theorem floor (h : Wait R M s full (m+2) q) :
    ∃ w, Wait R M s full (m+1) w ∧ H.X.po w q := by
  cases h with
  | test h =>
    rw [show gen s (m+2)=gen s (m+1)+4 by unfold gen;omega] at h
    obtain ⟨w,act,po⟩ := h.previous
    exact ⟨w,.test act,po⟩
  | use hk h =>
    have lt : gen s m < gen s (m+1) := by unfold gen; omega
    obtain ⟨w,act⟩ := h.previous hk lt
    refine ⟨w,.use (lt.trans hk) act,?_⟩
    obtain ⟨_,_,a⟩ := act
    obtain ⟨_,_,b⟩ := h
    exact H.po a.event b.event (.inl (M.strict (Matrix.Index.takeKV_mono _ lt)))

end Lachesis.FA4SplitContext.Tile.KV
#print axioms Lachesis.FA4SplitContext.Tile.KV.reuse
