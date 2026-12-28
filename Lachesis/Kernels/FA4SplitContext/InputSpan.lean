import Kernels.FA4SplitContext.InputPlanes
import Kernels.FA4SplitContext.MatrixWindow
import Kernels.FA4SplitContext.KVUse

/-! # A shared operand is either in one Q stage or in one live K/V slot -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Reader
open Front Flow Exec Prepare
open Dispatch (Location Record)
open Corr.Fix (Block)
local notation "byte" => Corr.Fix.Output.atByte
open Leader (base)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t l : S.Thread} {B : Block c} {x i j m ob u k n pc : Nat}
  {R : Reader H B t} {r : Record} {e z : H.E} {b : Access Location H.E .unit}

theorem span (R : Reader H B t) (U : H.Units) {tag dims ws}
    (ev : H.X.ev z=.own t (t,i) 0 (.issue (.mma tag dims ws)))
    (unit : H.X.ev e=.unit z b) (hit : H.X.In e (byte x ob)) :
    (∃ u<2, ∃ j<Soft.size B, ∃ d<12, ∃ v,
      Combine.Point R.path i (base c p t B.b+Index.q u j d) ∧
      H.X.ev z=.own t (t,i) 0 (.issue (.mma (64*u) (128,64) false)) ∧
      H.X.ev e=.unit z ⟨qBytes t.2.1.val u d,.read .weak (.feed .src) v⟩ ∧
      Fetch H t.2.1.val (queries u) 49152 e) ∨
    (∃ k, KV.Use R k e ∧ Fetch H t.2.1.val (buffer (k%4)) 24576 e ∧
      ob<buffer (k%4)+8192*Loader.Index.parts k) := by
  obtain ⟨_,s,hs,j,hj,⟨v,read⟩,kind⟩ := R.plane U R.lane.1 rfl R.lane.2.2 ev unit hit
  obtain ⟨fp,opr⟩ := b
  change opr=_ at read
  subst opr
  have edge : H.X.IssueEdge z e := ⟨by rw [obj,acc?,unit]; rfl,by rw [issueOf,unit]⟩
  rcases kind with ⟨d,hd,issue,pt,eq|eq⟩|⟨d,hd,pt,eq⟩
  · change fp=_ at eq
    subst fp
    exact .inl ⟨s,hs,j,hj,d,hd,v,pt,issue,unit,query_fetch ev hd unit⟩
  · change fp=_ at eq
    subst fp
    have rd := key_fetch ev hd unit
    refine .inr ⟨_,KV.score hj hs hd pt ev edge,rd,?_⟩
    obtain ⟨_,where_,_,hi⟩ := rd.inside _ hit
    simp [Corr.Fix.Output.atByte] at where_
    rw [Loader.Index.parts,if_pos (by omega : 2*j%2=0)]
    omega
  change fp=_ at eq
  subst fp
  refine .inr ⟨_,KV.value hj hs hd pt ev edge,value_fetch ev hd unit,?_⟩
  have rd : Fetch H t.2.1.val (buffer ((2*j+1)%4)) 16384 e := by
    refine fetch ev unit (by decide) ?_
    intro r hr k hk y hy
    obtain ⟨off,lo⟩ := FA4Causal.spot_low (r:=16*d+k) (Nat.mod_lt r (by decide : 0<64)) hy
    rw [atByte,off]
    omega
  obtain ⟨_,where_,_,hi⟩ := rd.inside _ hit
  simp [Corr.Fix.Output.atByte] at where_
  rw [Loader.Index.parts,if_neg (by omega : ¬(2*j+1)%2=0)]
  omega

theorem lower_bound (R : Reader H B t) (U : H.Units) {tag dims ws}
    (ev : H.X.ev z=.own t (t,i) 0 (.issue (.mma tag dims ws)))
    (unit : H.X.ev e=.unit z b) (hit : H.X.In e (byte x ob)) :
    x=t.2.1.val ∧ 3072≤ob := by
  rcases R.span U ev unit hit with ⟨_,_,_,_,_,_,_,_,_,_,fetched⟩|⟨_,_,fetched,_⟩
  · obtain ⟨_,eq,lo,_⟩ := fetched.inside _ hit
    simp [Corr.Fix.Output.atByte] at eq
    unfold queries at lo
    omega
  obtain ⟨_,eq,lo,_⟩ := fetched.inside _ hit
  simp [Corr.Fix.Output.atByte] at eq
  unfold buffer at lo
  omega

end Lachesis.FA4SplitContext.Tile.Matrix.Reader
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Reader.span
