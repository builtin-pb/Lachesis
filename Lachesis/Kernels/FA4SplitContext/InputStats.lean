import Kernels.FA4SplitContext.InputStatsHigh
import Kernels.FA4SplitContext.InputStatsPair
import Kernels.FA4SplitContext.InputMailbox

/-! # Forward statistics slots have a prior writer even in a partial execution -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Exec
open Corr.Fix.Output (atByte)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {x j : Nat} {w d : H.E}
  (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (U : H.Units)
  (C : Soft.Certified H) (K : Corr.Fix.Certified H) (all : ∀ t, H.Present t)
include F D G R U C K all

private theorem covered (lo : 316≤j) (hi : j<2368)
    (rd : H.X.Reads d) (nd : ¬H.X.IsInit d) (atD : H.X.In d (atByte x j)) :
    KV.Delivered H (atByte x j) d := by
  cases ev : H.X.ev d with
  | init => exact (nd ⟨_,_,ev⟩).elim
  | unit =>
    have nw : ¬H.X.Writes d := by
      intro wr
      obtain ⟨_,_,_,_,_,_,_,_,W⟩ := Stats.writer F C lo hi wr nd atD
      rw [W.event] at ev
      cases ev
    have := high F D G R U ev atD nw
    omega
  | own t q k y =>
    obtain ⟨i,_,rfl,_⟩ := H.own ev
    obtain ⟨ht,hw⟩ := Stats.reader F ⟨lo,.inl hi⟩ ev rd atD
    obtain ⟨B,owner,z,Q,ok,kind⟩ := Stats.route F K ⟨lo,.inl hi⟩ ev rd atD
    obtain ⟨_,rfl,u,hu,n,d',word,pt,v,read⟩ := kind.resolve_right
      (fun g => by have := g.1; omega)
    exact Stats.pair F C K all lo hi ht hw owner ok hu word pt read atD

theorem stats_order (lo : 316≤j) (hi : j<2368)
    (wr : H.X.Writes w) (nw : ¬H.X.IsInit w) (hit : H.X.In w (atByte x j))
    (mem : H.X.IsMemOp d) (nd : ¬H.X.IsInit d) (atD : H.X.In d (atByte x j)) :
    w=d ∨ H.X.Cause w d ∨ H.X.Cause d w := by
  rcases mem with rd|wr'
  · exact .inr ((covered F D G R U C K all lo hi rd nd atD).order wr nw hit)
  exact Stats.two_writes F C lo hi wr nw hit wr' nd atD

theorem stats_feed (lo : 316≤j) (hi : j<2368)
    (rd : H.X.Reads d) (nd : ¬H.X.IsInit d) (atD : H.X.In d (atByte x j)) :
    ∃ w, H.X.Writes w ∧ ¬H.X.IsInit w ∧ H.X.In w (atByte x j) ∧ w≠d ∧ H.X.Cause w d :=
  (covered F D G R U C K all lo hi rd nd atD).prior

end Lachesis.FA4SplitContext.Tile.Input
#print axioms Lachesis.FA4SplitContext.Tile.Input.stats_order
#print axioms Lachesis.FA4SplitContext.Tile.Input.stats_feed
