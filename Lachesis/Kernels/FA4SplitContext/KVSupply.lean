import Kernels.FA4SplitContext.QueryLatest
import Kernels.FA4SplitContext.KVRetrieve
import Kernels.FA4SplitContext.CopyWitness
import Kernels.FA4SplitContext.MatrixRingComplete

/-! # The loader supplies the operands of each product -/
namespace Lachesis.FA4SplitContext.Tile.KV
open Front Flow Exec Ring2
open Corr.Fix (Block)
open Loader (Runner)
open Matrix (Reader)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {B : Block c}
  {s i j k m n d p' : Nat}
  {e w q : H.E} {full : Bool}
open Matrix
open Partial (high)
variable (R : Runner H B t) (M : Reader H B u)
  (U : H.Units) (C : Corr.Fix.Certified H) (ex : ∃ q k e, H.X.ev e=.own t q k .exit)
  {P : ProductEvents H}

include R M U C ex

theorem query_data (hs : s<2) (hj : j<Soft.size B) (hd : d<12)
    (pt : Combine.Point M.path i (Leader.base c p u B.b+Index.q s j d))
    (prod : Product H u i false (decide (d≠0)) (64*s) 64
      (qBytes u.2.1.val s d) (kBytes u.2.1.val ((2*j)%4) d) P) :
    Supplied H P.left u.2.1.val .q c.queries (64*(d/4))
      (c.q B.b+B.m*256+128*s) B.h (Loader.query s (d/4)) := by
  have same := R.owner.symm.trans M.owner
  have fit : d/4<3 := by omega
  obtain ⟨z,post⟩ := R.query_post U ex hs fit
  rw [← same]
  refine ⟨z,_,_,post.2,?_⟩
  have unit : H.X.ev P.left=.unit P.issue
      ⟨qBytes u.2.1.val s d,.read .weak (.feed .src) (H.X.rv P.left)⟩ := prod.left
  have rd := query_fetch prod.issue hd unit
  rw [← same] at rd
  intro w b ev wr obj ov
  have strip := post.strip U ex (by unfold queries;omega) rd ev wr ov
  obtain ⟨l,hit,_⟩ := ov
  exact query_latest C U hs fit hj hd pt prod.issue unit strip wr ⟨l,hit⟩

theorem key_data (hs : s<2) (hj : j<Soft.size B) (hd : d<12)
    (pt : Combine.Point M.path i (Leader.base c p u B.b+Index.q s j d))
    (prod : Product H u i false (decide (d≠0)) (64*s) 64
      (qBytes u.2.1.val s d) (kBytes u.2.1.val ((2*j)%4) d) P) :
    Supplied H P.right u.2.1.val .k c.keys (64*(d/4))
      (c.k B.b+Partial.start (high c B.b B.s) j) B.h (Loader.slice (2*j) (d/4)) := by
  have same := R.owner.symm.trans M.owner
  have fit : d/4<3 := by omega
  obtain ⟨z,post⟩ := R.key_post U ex hj fit
  rw [← same]
  refine ⟨z,_,_,post.2,?_⟩
  have rd := key_fetch prod.issue hd prod.right
  rw [← same] at rd
  have take := score hj hs hd pt prod.issue (e:=P.right)
    (by rw [IssueEdge,obj,acc?,issueOf,prod.right];exact ⟨rfl,rfl⟩)
  intro w b ev wr obj ov
  have strip := post.strip U ex (by unfold buffer;omega) rd ev wr ov
  obtain ⟨l,hit,_⟩ := ov
  exact latest (exchange R M U) U C (key hj fit strip) take rd wr ⟨l,hit⟩

theorem value_data (hs : s<2) (hj : j<Soft.size B) (hd : d<4)
    (pt : Combine.Point M.path i (Leader.base c p u B.b+Index.v (Soft.size B-1) s j d))
    (prod : Product H u i true (decide (j+d≠0)) (128+128*s) 128
      (cells u.2.1.val (32+64*s+8*d) 8) (vBytes u.2.1.val ((2*j+1)%4) d) P) (fit : n<2) :
    Supplied H P.right u.2.1.val .v (c.k (B.b+1)) (64*n)
      (c.k B.b+Partial.start (high c B.b B.s) j) B.h (Loader.slice (2*j+1) n) := by
  have same := R.owner.symm.trans M.owner
  obtain ⟨z,post⟩ := R.value_post U ex hj fit
  rw [← same]
  refine ⟨z,_,_,post.2,?_⟩
  have rd := value_fetch prod.issue hd prod.right
  rw [← same] at rd
  have take := value hj hs hd pt prod.issue (e:=P.right)
    (by rw [IssueEdge,obj,acc?,issueOf,prod.right];exact ⟨rfl,rfl⟩)
  intro w b ev wr obj ov
  have strip := post.strip U ex (by unfold buffer;omega) rd ev wr ov
  obtain ⟨l,hit,_⟩ := ov
  exact latest (exchange R M U) U C (val hj fit strip) take rd wr ⟨l,hit⟩

end Lachesis.FA4SplitContext.Tile.KV
#print axioms Lachesis.FA4SplitContext.Tile.KV.query_data
#print axioms Lachesis.FA4SplitContext.Tile.KV.value_data
