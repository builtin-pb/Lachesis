import Kernels.FA4SplitContext.StreamWord
import Kernels.FA4SplitContext.CopyShape
import Kernels.FA4SplitContext.Publish

/-! # The two host bytes of a mapped element -/
namespace Lachesis.FA4SplitContext.Tile.Strip
open Front Exec
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {x : Buffer} {n row col h off r e y : Nat}

theorem Region.initial_location (R : Region c x n col row h off) (H : History c S p f a)
    (hr : row+r<n) (he : e<64) (hy : y<2) :
    p.ℓ.allocLoc 1 (c.row x (row+r) h + 4*((col+e)/2) + (2*((col+e)%2)+y)) =
      some (fromByte c p.ℓ x col row h (r,e,y)).2 := by
  obtain ⟨lo,hi⟩ := R.bounds (i:=(r,e,y)) he hy hr
  have loc := H.array_loc x (src c x col row h (r,e,y)-c.base x) (by omega)
  rw [Nat.add_sub_of_le lo] at loc
  rw [show c.row x (row+r) h + 4*((col+e)/2) + (2*((col+e)%2)+y) =
      src c x col row h (r,e,y) by simp only [src]; omega]
  exact loc

private theorem piece {k : KLaunch} {a n z : Nat} (init : k.Written a n)
    (lo : a ≤ z) (hi : z+4 ≤ a+n) : k.Written z 4 := by
  obtain ⟨A,hA,lower,upper,num⟩ := init
  refine ⟨A,hA,by omega,by omega,?_⟩
  intro j hj
  rw [show z-A.base+j=a-A.base+(z-a+j) by omega]
  exact num _ (by omega)

private theorem wide {k : KLaunch} {a size : Nat} (init : k.Written a (6144*size))
    (hr : row+r<size) (hc : col+64≤192) (hh : h<16) (he : e<64) :
    k.Written (a+(6144*(row+r)+384*h)+4*((col+e)/2)) 4 :=
  piece init (by omega) (by omega)

theorem Region.word (R : Region c x n col row h off) (H : History c S p f a)
    (hr : row+r<n) (he : e<64) :
    p.ℓ.Written (c.row x (row+r) h + 4*((col+e)/2)) 4 := by
  have hc := R.column
  have hh := R.head
  have ht := hr.trans_le R.extent
  rcases R.kind with rfl|rfl|rfl
  · exact wide (size:=c.queries) (H.contract.given .q (by simp)) ht hc hh he
  · exact wide (size:=c.keys) (H.contract.given .k (by simp)) ht hc hh he
  have hc' : col+64≤128 := hc
  exact piece (H.contract.values (row+r) ht h hh) (Nat.le_add_right _ _) (by omega)

theorem Region.initial (R : Region c x n col row h off) (H : History c S p f a)
    (hr : row+r<n) (he : e<64) (hy : y<2) :
    S.prog.init (none,(fromByte c p.ℓ x col row h (r,e,y)).2) =
      .num (input c f.ℓ x (row+r) h (col+e)/256^y%256) := by
  have eq (addr) : f.ℓ.word addr = p.ℓ.word addr := by simp only [KLaunch.word,H.contract.same.1]
  rw [input,History.field_byte hy,eq]
  exact H.written_byte (o:=0) (i:=2*((col+e)%2)+y)
    (R.word H hr he) le_rfl (by omega) (R.initial_location H hr he hy)

end Lachesis.FA4SplitContext.Tile.Strip
