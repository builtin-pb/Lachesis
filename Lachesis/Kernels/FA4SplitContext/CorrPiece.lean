import Kernels.FA4SplitContext.CorrStores

/-! # A 32-bit component of the four-word shared store
The matched packed product, rather than a floating arithmetic choice
made outside the script, determines the word. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile
open Dispatch (Location Record)
variable {S : Launches} {t : S.Thread} {u i j d k m v : Nat} {F : Final}
  {r : Record} {fp : List Location}

def atCell (t : S.Thread) (u j d i : Nat) :=
  shared t.2.1.val (pad u (t.2.2.val%128) (2*j+d)+i*4) 4

theorem Final.chunk.short {ys : List Nat} (ok : F.chunk j d ys) :
    ys.length = 4 ∧ ∀ x ∈ ys, x < 2^32 := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := ok
  refine ⟨rfl,?_⟩
  simp only [unpack,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
  rintro _ ((rfl|rfl)|rfl|rfl) <;> exact Nat.mod_lt _ (by decide)

theorem piece_word (shape : (pieceAt t u j d F).shape m r) (hj : j<16) (hd : d<2) (hi : i<4) :
    ∃ x, F.vector (F.accum j (4*d+i)) x ∧ x < 2^32 ∧
      (r.own[0]?).bind (·[i]?) = some (.acc ⟨atCell t u j d i,.write .weak x⟩) := by
  obtain ⟨ys,ok,rfl⟩ := shape
  have size := hi.trans_eq ok.short.1.symm
  let x := ys[i]
  have sel : ys[i]? = some x := List.getElem?_eq_getElem size
  have lt := ok.short.2 _ (List.mem_of_getElem? sel)
  refine ⟨x,ok.component hj hd hi sel,lt,?_⟩
  have at_ : (vec t.2.1.val u (t.2.2.val%128) (2*j+d))[i]? = some (atCell t u j d i) := by
    simp only [vec,List.getElem?_map,List.getElem?_range hi,Option.map_some,atCell]
  have zip : ((vec t.2.1.val u (t.2.2.val%128) (2*j+d)).zip ys)[i]? = some (atCell t u j d i,x) :=
    List.getElem?_zip_eq_some.mpr ⟨at_,sel⟩
  simp only [List.getElem?_cons_zero,Option.bind_some,List.getElem?_map,zip,
    Option.map_some,Nat.mod_eq_of_lt lt]

theorem piece_shape (shape : (pieceAt t u j d F).shape m r) (hj : j<16) (hd : d<2)
    (store : (r.own[k]?).bind (·[i]?) = some (.acc ⟨fp,.write .weak v⟩)) :
    k=0 ∧ i<4 ∧ fp = atCell t u j d i ∧ F.vector (F.accum j (4*d+i)) v := by
  have steps : k=0 ∧ i<4 := by
    obtain ⟨ys,h,rfl⟩ := shape
    cases k with
    | succ k => simp at store
    | zero =>
      simp only [List.getElem?_cons_zero,Option.bind_some] at store
      have fit := (List.getElem?_eq_some_iff.mp store).1
      simp only [List.length_map,List.length_zip,h.short.1] at fit
      exact ⟨rfl,by omega⟩
  obtain ⟨rfl,hi⟩ := steps
  obtain ⟨x,hx,_,sel⟩ := piece_word shape hj hd hi
  cases sel.symm.trans store
  exact ⟨rfl,hi,rfl,hx⟩

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.piece_shape
