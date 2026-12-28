import Kernels.FA4SplitContext.CopyMoved
import Kernels.FA4SplitContext.CopySource

/-! # Each destination byte comes from the same source index or the zero fill -/
namespace Lachesis.FA4SplitContext.Tile.Strip
open Front Exec
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {x : Buffer} {n row col h off r e y : Nat}
open Dispatch (Location)
variable {cta k : Nat} {z : H.E} {m : List Location}

def Stored (H : History c S p f a) (z : H.E) (l : Location) (v : Nat) : Prop :=
  ∃ w b N j, H.X.ev w = .unit z b ∧ H.X.Writes w ∧ H.X.obj w=false ∧
    H.X.wv w = .num N ∧ (H.X.fp w)[j]?=some l ∧ N/256^j%256=v

theorem Moved.store
    (T : Moved H z (sources c p.ℓ x n col row h) (written cta x n row off) m
      (zeroed cta x n row off) k)
    (F : Frame H) (A : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (R : Region c x n col row h off) (hr : r<rows x) (he : e<64) (hy : y<2) :
    Stored H z (toByte cta off (r,e,y))
      ((if row+r<n then input c f.ℓ x (row+r) h (col+e) else 0)/256^y%256) := by
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
      (toByte cta off (r,e,y)) := by unfold toByte; infer_instance
  have idx : (r,e,y) ∈ indices x := mem.mpr ⟨hr,he,hy⟩
  obtain ⟨d,w,b,v,_,read,write,signal,fill⟩ := T.events
  by_cases ok : row+r<n
  · rw [if_pos ok]
    have ha : (r,e,y) ∈ active x n row := List.mem_filter.mpr ⟨idx,decide_eq_true ok⟩
    obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp ha
    obtain ⟨N,num,value⟩ := R.read F A read
    refine ⟨w,_,N,j,write,by rw [Writes,acc?,write];rfl,by rw [obj,acc?,write];rfl,
      by rw [wv,acc?,write]; exact num,?_,value j _ _ _ get⟩
    rw [fp_unit write]
    simp only [written,List.getElem?_map,get,Option.map_some,lone.byte]
  rw [if_neg ok]
  have ha : (r,e,y) ∈ padding x n row :=
    List.mem_filter.mpr ⟨idx,by simp [inside,ok]⟩
  have mem : toByte cta off (r,e,y) ∈ zeroed cta x n row off :=
    List.mem_map_of_mem ha
  obtain ⟨w,hz⟩ := fill (List.ne_nil_of_mem mem)
  obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp mem
  refine ⟨w,_,0,j,hz,by rw [Writes,acc?,hz];rfl,by rw [obj,acc?,hz];rfl,
    by rw [wv,acc?,hz],?_,by simp⟩
  rw [fp_unit hz]
  simp only [List.getElem?_map,get,Option.map_some,lone.byte]

end Lachesis.FA4SplitContext.Tile.Strip
#print axioms Lachesis.FA4SplitContext.Tile.Strip.Moved.store
