import Kernels.FA4SplitContext.CopyStore
import Kernels.FA4SplitContext.MapChain

/-! # A tensor-core read of a completed strip, before reuse -/
namespace Lachesis.FA4SplitContext.Tile.Strip
open Front Exec
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {x : Buffer} {n row col h off r e y : Nat}
open Dispatch (Location)
variable {cta k : Nat} {z q : H.E} {m : List Location} {v i : Nat}

/-- The completion signal covers both writes of the unit. They touch
disjoint coordinates. Only an overlapping write can supply a read,
including when an entire strip is padding. Reuse is after the consumer of this generation. -/
def Ready (H : History c S p f a) (z q : H.E) : Prop :=
  ∀ w b, H.X.ev w = .unit z b → H.X.Writes w → H.X.obj w=false →
    H.X.Overlap w q → Loader.Latest H w q

theorem Stored.returned {b : Nat} (s : Stored H z (toByte cta off (r,e,y)) b)
    (last : Ready H z q) (rd : H.X.Reads q) (num : H.X.rv q=.num v)
    (get : (H.X.fp q)[i]?=some (toByte cta off (r,e,y))) : v/256^i%256 = b := by
  obtain ⟨w,a,N,j,ev,wr,obj,wv,at_,value⟩ := s
  obtain ⟨w',rf⟩ := H.ok.wf.rf_total _ _ rd (List.mem_of_getElem? get)
  have ni : ¬H.X.IsInit w := by rintro ⟨_,_,h⟩; cases h.symm.trans ev
  obtain rfl := (last w a ev wr obj ⟨_,List.mem_of_getElem? at_,List.mem_of_getElem? get⟩).unique wr ni rf (List.mem_of_getElem? at_)
  rcases H.ok.wf.rv_wf _ rd with ⟨ho,_⟩|⟨_,parts⟩
  · rw [num] at ho
    cases ho
  have space : (H.X.space (toByte cta off (r,e,y))).bits=8 := by
    simp only [toByte,H.graph.space,Launches.prog,Option.bind_some,H.launches]
    rfl
  have ret := (parts _ _ rf).2 _ _ b get at_ (by rw [space,wv,part_eight,value])
  rwa [num,space,part_eight,Option.some.injEq] at ret

theorem Moved.element
    (T : Moved H z (sources c p.ℓ x n col row h) (written cta x n row off) m
      (zeroed cta x n row off) k)
    (F : Frame H) (A : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (R : Region c x n col row h off) (hr : r<rows x) (he : e<64)
    (last : Ready H z q) (rd : H.X.Reads q) (num : H.X.rv q=.num v)
    (get : ∀ y<2, (H.X.fp q)[2*i+y]?=some (toByte cta off (r,e,y))) :
    Lachesis.bits v (16*i) 16 = if row+r<n then input c f.ℓ x (row+r) h (col+e) else 0 := by
  let b := if row+r<n then input c f.ℓ x (row+r) h (col+e) else 0
  have bound : b < 256^2 := by
    unfold b
    split
    · exact Nat.mod_lt _ (by decide)
    decide
  have eq : b = b / 256^0 % 256 + 256*(b/256^1%256) := by omega
  have data (y) (hy : y<2) : v / 256^(2*i+y)%256=b/256^y%256 :=
    (T.store F A R hr he hy).returned last rd num (get y hy)
  rw [Lachesis.bits,show 16*i=8*(2*i) by omega,half_bytes]
  exact (congrArg₂ (fun a b => a+256*b) (data 0 (by decide)) (data 1 (by decide))).trans eq.symm

end Lachesis.FA4SplitContext.Tile.Strip
#print axioms Lachesis.FA4SplitContext.Tile.Strip.Moved.element
