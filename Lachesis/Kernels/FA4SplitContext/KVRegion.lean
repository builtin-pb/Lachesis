import Kernels.FA4SplitContext.KVUse
import Kernels.FA4SplitContext.CopyClassArea
import Kernels.FA4SplitContext.CorrReadTransfer

/-! # Only the key and value copies write the last four buffers -/
namespace Lachesis.FA4SplitContext.Tile.KV
open Front Flow Exec Ring2
open Corr.Fix (Block)
open Loader (Runner)
open Matrix (Reader)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {B : Block c}
  {R : Runner H B t} {M : Reader H B u} {s i j k m n d p' : Nat}
  {e w q : H.E} {full : Bool}
open Corr.Fix
open Corr.Fix.Output (atByte)
open Loader
variable {o : Nat} {l : Dispatch.Location}

theorem high_writer (F : Frame H) (C : Certified H) (lo : 134144≤o)
    (wr : H.X.Writes w) (ni : ¬H.X.IsInit w) (hit : H.X.In w (atByte s o)) :
    ∃ z b, H.X.ev w=.unit z b := by
  rcases output_owner F (x:=s) (j:=o) (by unfold Output.used;omega) wr ni hit with
    ⟨t,_,_,_,_,ht,_,role,store⟩|⟨_,unit⟩
  · have group : t.2.2.val/128=2 := (role.resolve_left (by rintro ⟨_,_⟩;omega)).2
    obtain ⟨B,owner⟩ := C.busy ht group store
    obtain ⟨_,_,_,hn,_⟩ := H.graph
    have active := C.active ht group B owner
    unfold Block.itinerary at active
    obtain ⟨_,P,ok⟩ := active
    obtain ⟨u,hu,g,hg,d,hd,i,hi,_,_,_,_,_,_,mem,_⟩ :=
      cell_place group ok hn store hit
    obtain ⟨a,ha,eq⟩ := W15.shared_byte mem
    have top := (pad_bound hu (r:=t.2.2.val%128) (v:=2*g+d) (by omega) (by omega)).2
    simp at eq
    omega
  exact unit

theorem Fill.area (U : H.Units) (a : Fill R k d e) :
    R.Area (Runner.payAt k (d+1)) (slice k d) 8192 e := by
  obtain ⟨j,rfl|rfl⟩ : ∃ j, k=2*j ∨ k=2*j+1 := ⟨k/2,by omega⟩
  · obtain ⟨hk,hd,h⟩ := a
    rw [Runner.payAt,Index.even,show 3+2*(d+1)=5+2*d by omega] at h ⊢
    exact h.key_area U (by omega) (by unfold Index.parts at hd;split at hd <;> omega)
  obtain ⟨hk,hd,h⟩ := a
  rw [Runner.payAt,Index.odd,show 3+2*(d+1)=5+2*d by omega] at h ⊢
  exact h.value_area U (by omega) (by unfold Index.parts at hd;split at hd <;> omega)

theorem key (hj : j<Soft.size B) (hd : d<3)
    (strip : R.StripWrite (Index.key j+(5+2*d)) w) : Fill R (2*j) d w := by
  refine ⟨by omega,by unfold Index.parts;split <;> omega,?_⟩
  rwa [Runner.payAt,Index.even,show 3+2*(d+1)=5+2*d by omega]

theorem val (hj : j<Soft.size B) (hd : d<2)
    (strip : R.StripWrite (Index.value j+(5+2*d)) w) : Fill R (2*j+1) d w := by
  refine ⟨by omega,by unfold Index.parts;split <;> omega,?_⟩
  rwa [Runner.payAt,Index.odd,show 3+2*(d+1)=5+2*d by omega]

end Lachesis.FA4SplitContext.Tile.KV
#print axioms Lachesis.FA4SplitContext.Tile.KV.high_writer
