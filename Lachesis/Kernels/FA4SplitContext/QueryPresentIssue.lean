import Kernels.FA4SplitContext.QueryPresentPhase
import Kernels.FA4SplitContext.CopyClassTarget

/-! # From a matrix query issue back to a particular loader instruction -/
namespace Lachesis.FA4SplitContext.Tile.KV
open Front Flow Exec Prepare Classical
open Corr.Fix (Block)
open Corr.Fix.Overlay
open Loader (Runner)
open Matrix (Reader)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {B : Block c}
  {R : Runner H B t} {M : Reader H B u} {s i j k n d : Nat}
  {e w q z : H.E} {v : Val}

namespace QueryReceipt

theorem acquired (M : Reader H B u) (hs : s<2)
    (pt : Combine.Point M.path i (Matrix.Leader.base c p u B.b+Matrix.Index.q s j k))
    (ev : H.X.ev z=.own u (u,i) 0 (.issue (.mma (64*s) (128,64) false))) :
    ∃ q n v, H.X.ev q=.own u (u,n) 1 (.acc ⟨shared u.2.1.val (8*s) 8,
      .read (.strong .acquire .cta) (.wait (.parity false)) v⟩) := by
  let E := S.prog.env u
  have read : (Matrix.visit E E.lane u.2.1.val 0 0 (Soft.size B-1))[20*s]? =
      some (Tile.observe (1608+94*s) (shared u.2.1.val (8*s) 8) false) := by
    simp only [Matrix.visit,Matrix.initialScores,Matrix.nextScores,Matrix.give,Matrix.scores,
      Matrix.products,List.range'_succ,List.range'_zero,List.flatMap_cons,List.flatMap_nil,
      Matrix.only,if_pos rfl,List.cons_append,List.nil_append]
    interval_cases s <;> rfl
  obtain ⟨lt,_,hr,⟨_,v,rfl⟩,_⟩ := pt.prior
    (Nat.add_lt_add_left (show 20*s < Matrix.Index.q s j k by unfold Matrix.Index.q;split <;> omega) _)
    (M.get read)
  obtain ⟨q,wait⟩ := H.earlier ev (.inl lt) (n:=1) (j:=0)
    (z:=.acc ⟨shared u.2.1.val (8*s) 8,
      .read (.strong .acquire .cta) (.wait (.parity false)) v⟩)
    (by rw [ownAt,hr] <;> rfl)
  exact ⟨q,_,v,wait⟩

open Partial (low high)

theorem issue (R : Runner H B t) (U : H.Units) (hs : s<2) (hd : d<3)
    (wait : H.X.ev q=.own u (u,n) 1 (.acc ⟨shared t.2.1.val (8*s) 8,
      .read (.strong .acquire .cta) (.wait (.parity false)) v⟩)) :
    ∃ i z, R.Point i (Loader.Index.query s+(5+2*d)) ∧
      H.X.ev z=.own t (t,i) 0 (.issue .bulkMb) := by
  obtain ⟨e,mem,_,price,i,pt,tag⟩ := signal R U hs hd wait
  rcases traffic_iff.mp mem with ⟨_,_,_,_,_,_,_,_,st⟩|⟨_,a,b,z,_,_,_,kind,_,_,unit,ev,_⟩
  · have own : H.X.IsThread e := ⟨_,_,_,_,st.event⟩
    simp [Query.count,own] at price
  obtain ⟨name,_,_,hn,_⟩ := H.graph
  obtain ⟨_,_,_,_,r,_,pos,hr,_,iss,_⟩ := Prog.unit_name hn unit
  have entry : name e=.unit t i 0 2 := tag name hn
  cases entry.symm.trans pos
  obtain ⟨_,_,eq,g,own⟩ := Prog.own_name hn ev
  cases eq
  cases iss.symm.trans g
  obtain ⟨_,hit⟩ := Loader.Index.q_at (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
    (low c B.b B.s) (high c B.b B.s) B.b hs hd
  obtain ⟨_,_,rfl⟩ := pt.shape (R.get hit) hr
  rw [ownAt,hr] at own
  cases own
  exact ⟨i,z,pt,ev⟩

end QueryReceipt
end Lachesis.FA4SplitContext.Tile.KV
#print axioms Lachesis.FA4SplitContext.Tile.KV.QueryReceipt.issue
