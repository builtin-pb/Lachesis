import Kernels.FA4SplitContext.MapSeed
import Kernels.FA4SplitContext.MapStorage
import Kernels.FA4SplitContext.PrepareInput
import Kernels.FA4SplitContext.Publish

/-! # Reading all 128 bytes, before or after a replacement

The four vector stores supply sixteen words. Each subsequent replacement
reads and writes the whole slot. The two cases have the same byte rule. -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Exec
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {r w : H.E} {x i n : Nat}

def slot (c : FA4SplitContext.Call) (k : KLaunch) (x i n : Nat) : List Location :=
  (arrayBytes c k .maps (128*x+i) n).map (none,·)

set_option maxRecDepth 12000 in
theorem on_slot (H : History c S p f a) (hx : x < c.slots) (fit : i+n ≤ 128) :
    (workspace c p.ℓ x i n).map
      (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).byte = slot c p.ℓ x i n :=
  H.heap_names (i:=1) (by rw [H.launches]; simp) (fun _ =>
    bytesAt.heap (H.bytes .maps (off:=128*x+i) (n:=n) (by
      change 128*x+i+n ≤ 128*c.slots
      rw [Nat.add_assoc]
      exact (Nat.add_le_add_left fit _).trans (by rw [←Nat.mul_succ]; exact Nat.mul_le_mul_left _ hx))))

theorem slot_get {j : Nat} (hj : j < n) :
    (slot c p.ℓ x i n)[j]? = some (none,arrayLoc c p.ℓ .maps (128*x+i+j)) := by
  simp only [slot,arrayBytes,List.getElem?_map,List.getElem?_range hj,Option.map_some]

theorem read_slot (read : H.X.Reads r) (fp : H.X.fp r = slot c p.ℓ x 0 128)
    {v : Nat} (small : v < 2^1024)
    (supplied : ∀ j < 128, ∀ w, H.X.rf w (none,arrayLoc c p.ℓ .maps (128*x+j)) r →
      ∃ y i, H.X.wv w = .num y ∧ (H.X.fp w)[i]? = some (none,arrayLoc c p.ℓ .maps (128*x+j)) ∧
        (Val.num y).part 8 i = (Val.num v).part 8 j) : H.X.rv r = .num v := by
  have ar (j : Nat) (lt : j < 128) :
      (H.X.fp r)[j]? = some (none,arrayLoc c p.ℓ .maps (128*x+j)) := by
    rw [fp]; exact slot_get lt
  have spec := H.ok.wf.rv_wf r read
  rcases spec with ⟨obj,u,l,rf,eq⟩|⟨⟨a,eq,lt⟩,parts⟩
  · have mem := (H.ok.wf.rf_wf _ _ _ rf).2.2.2
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
    have bound := (List.getElem?_eq_some_iff.mp hj).1
    rw [fp] at bound
    simp only [slot,arrayBytes,List.length_map,List.length_range] at bound
    cases Option.some.inj (hj.symm.trans (ar j bound))
    obtain ⟨_,_,wv,_⟩ := supplied _ bound u rf
    rw [eq,wv] at obj
    cases obj
  rw [eq]
  rw [fp,width_sum (fp:=slot c p.ℓ x 0 128) (k:=8) (fun _ h => H.array_bits h)] at lt
  simp only [slot,arrayBytes,List.length_map,List.length_range] at lt
  refine congrArg Val.num (num_eq_of_parts (k:=8) (len:=128) lt small ?_)
  intro j hj
  obtain ⟨u,rf⟩ := H.ok.wf.rf_total r _ read (List.mem_of_getElem? (ar j hj))
  obtain ⟨y,i,wv,aw,part⟩ := supplied j hj _ rf
  have bits8 : (H.X.space (none,arrayLoc c p.ℓ .maps (128*x+j))).bits = 8 := by
    rw [H.graph.space]; rfl
  have got := (parts _ _ rf).2 j i (bits y (8*i) 8) (ar j hj) aw (by rw [bits8,wv,Val.part])
  rw [bits8,eq] at got
  apply Option.some.inj
  change (Val.num a).part 8 j = (Val.num v).part 8 j
  rw [got,←part,Val.part]

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.read_slot
