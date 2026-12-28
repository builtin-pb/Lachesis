import Kernels.FA4SplitContext.InputFills

/-! # An epilogue store and any previous writer of its bytes -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Flow Exec W15
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x i j o k pc : Nat}
  {r : Record} {q e z : H.E} {l : Location} {b : Access Location H.E .unit}
  {y : Access Location Empty .thread}
  (F : Frame H) (D : Domains H) (G : Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (U : H.Units)
local notation "byte" => Corr.Fix.Output.atByte
open Corr.Fix Loader
variable (K : Certified H) {w d h : H.E} {b' : Access Location H.E .unit}
variable {m n v : Nat} {fp : List Location}
include F D G R U K

theorem high_store (lo : 2432≤j) (ht : t.1.val=1) (grp : t.2.2.val/128=2)
    (ev : H.X.ev w=.own t (t,m) n (.acc ⟨fp,.write .weak v⟩))
    (hit : H.X.In w (byte x j)) (wd : H.X.Writes d)
    (nd : ¬H.X.IsInit d) (there : H.X.In d (byte x j)) :
    d=w ∨ H.X.Cause d w := by
  rcases output_owner F (x:=x) (j:=j) (by unfold Output.used;omega) wd nd there with
    ⟨u,_,_,_,_,hu,_,role,store⟩|⟨_,_,_,unit⟩
  · have group : u.2.2.val/128=2 := (role.resolve_left (by rintro ⟨_,_⟩;omega)).2
    exact .inl (K.pad_unique hu ht group grp store ev there hit)
  obtain ⟨B,own⟩ := K.busy ht grp ev
  obtain ⟨_,_,_,hn,_⟩ := H.graph
  have active := K.active ht grp B own
  unfold Block.itinerary at active
  obtain ⟨_,P,ok⟩ := active
  obtain ⟨s,hs,g,hg,a,ha,i,hi,_,_,_,_,_,_,_,rfl,rfl⟩ := cell_place grp ok hn ev hit
  exact .inr (Overlay.ordered_fills F D G R U K ht grp hs hg ha hi ev unit wd ⟨_,there,hit⟩
    (K.protects ht grp hs hg ha hi ev))

theorem high_writes (lo : 2432≤j)
    (wr : H.X.Writes w) (ni : ¬H.X.IsInit w) (hit : H.X.In w (byte x j))
    (wd : H.X.Writes d) (nd : ¬H.X.IsInit d) (there : H.X.In d (byte x j)) :
    w=d ∨ H.X.Cause w d ∨ H.X.Cause d w := by
  have yes : Output.used j := by unfold Output.used;omega
  rcases output_owner F yes wr ni hit with ⟨t,_,_,_,_,ht,_,role,ev⟩|⟨_,_,_,unit⟩
  · have grp : t.2.2.val/128=2 := (role.resolve_left (by rintro ⟨_,_⟩;omega)).2
    exact (high_store F D G R U K lo ht grp ev hit wd nd there).imp Eq.symm Or.inr
  rcases output_owner F yes wd nd there with ⟨t,_,_,_,_,ht,_,role,ev⟩|⟨_,_,_,unit'⟩
  · have grp : t.2.2.val/128=2 := (role.resolve_left (by rintro ⟨_,_⟩;omega)).2
    exact (high_store F D G R U K lo ht grp ev there wr ni hit).imp_right Or.inl
  exact fills_order F D G R U K lo unit unit' wr ni hit wd nd there

end Lachesis.FA4SplitContext.Tile.Input
#print axioms Lachesis.FA4SplitContext.Tile.Input.high_writes
