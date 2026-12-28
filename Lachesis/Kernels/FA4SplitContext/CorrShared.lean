import Kernels.FA4SplitContext.CorrTile
import Kernels.FA4SplitContext.W15Word
import Kernels.FA4SplitContext.Publish

/-! # Recovering a component of a transposed pair
The four-byte store and eight-byte load differ in size. Their equality
on the common bytes follows from the per-byte sources of the load. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Exec Tile
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {w r : H.E}
  {x o d v y i j : Nat}

theorem transferred (hd : d+4 ≤ 8) (small : v < 2^32)
    (store : H.X.ev w = .own t (t,i) 0 (.acc ⟨shared x (o+d) 4,.write .weak v⟩))
    (read : H.X.ev r = .own u (u,j) 0 (.acc ⟨shared x o 8,.read .weak .ret (.num y)⟩))
    (source : ∀ b l, H.X.In w l → H.X.rf b l r → b=w) : y.field d 4 = v := by
  have rd : H.X.Reads r := by rw [Exec.Reads,acc?,read]; rfl
  have val := H.ok.wf.rv_wf r rd
  have num : H.X.rv r = .num y := by rw [rv,acc?,read]; rfl
  rw [num] at val
  rcases val with ⟨obj,_⟩|⟨_,parts⟩
  · cases obj
  apply num_eq_of_parts (k:=8) (len:=4) (Nat.mod_lt _ (by decide : 0<256^4)) small
  intro m hm
  let l := (some 1,Loc.byte "__dynamic_shmem__0" (some (x,none)) (o+d+m))
  have aw : (H.X.fp w)[m]? = some l := by
    rw [W15.shared_fp store]
    simp only [shared,List.getElem?_map,List.getElem?_range hm,Option.map_some,l]
  have ar : (H.X.fp r)[d+m]? = some l := by
    rw [W15.shared_fp read]
    simp only [shared,List.getElem?_map,List.getElem?_range (by omega : d+m<8),
      Option.map_some,l,Nat.add_assoc]
  obtain ⟨b,rf⟩ := H.ok.wf.rf_total _ _ rd (List.mem_of_getElem? ar)
  have wb := source b l (List.mem_of_getElem? aw) rf
  subst b
  have width := W15.shared_bits H l (x:=x) (o:=o+d) (n:=4)
    (by rw [← W15.shared_fp store]; exact List.mem_of_getElem? aw)
  apply Option.some.inj
  change (Val.num (y.field d 4)).part 8 m = (Val.num v).part 8 m
  have vv : H.X.wv w = .num v := by rw [wv,acc?,store]; rfl
  have got := (parts _ _ rf).2 (d+m) m (bits v (8*m) 8) ar aw (by rw [width,vv,Val.part])
  rw [width] at got
  rw [part_eight,History.field_byte hm,←part_eight,got,Val.part]

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.transferred
