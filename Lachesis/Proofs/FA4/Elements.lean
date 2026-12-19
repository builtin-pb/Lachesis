import Proofs.FA4.Contract
import Proofs.Kit.Realizable.Front.Layout
import Proofs.Kit.Realizable.Front.LayoutDecode

/-!
# Element widths of all maps in a forward launch

Each descriptor occupies a full 128-byte parameter. If the only parameters
that large are the four tensor slots, disjointness identifies each map with
the one the kernel finds at the start of its slot.
-/

namespace Lachesis.FA4

open Lachesis.Front

theorem Forward.elements {ℓ : KLaunch} {d : KDecoded} {blocks heads batches : Nat}
    (hc : Forward ℓ d blocks heads batches) {layout : List (Nat × Nat)}
    (hp : d.params.map (fun v => (v.base,v.size)) = layout)
    (slots : ∀ x ∈ layout, 128 ≤ x.2 → x.2 = 128 ∧
      ∃ i ∈ [5,6,7,8], layout[i]? = some x) : Realizable.Elements ℓ := by
  intro p hm a ha
  obtain ⟨q,_,hq,hlo,hhi,-⟩ := (hc.admits.2.2.2.2.2.2.2.2.1 p hm).2.1
  have hv : (q.base,q.size) ∈ layout := hp ▸
    (List.mem_map_of_mem (f := fun v => (v.base,v.size)) (List.of_mem_zip hq).1)
  obtain ⟨hs,i,hi,he⟩ := slots _ hv (by simp only; omega)
  change q.size = 128 at hs
  have eq : p.1 = paramGeneric + q.base := by omega
  obtain ⟨m,hmap,ht⟩ := hc.maps i hi
  rw [mapAt_layout hp,List.getElem?_map,he] at hmap
  have hm' := Realizable.Layout.lookup_mem
    (show ℓ.maps.lookup p.1 = some m by rw [eq]; exact hmap)
  have hn : ℓ.maps.Pairwise (fun p q => p.1 = q.1 → p = q) :=
    hc.admits.2.2.2.2.2.2.2.1.imp fun h he => by omega
  have hh := hn.forall_of_forall_of_flip (fun _ _ _ => rfl)
    (hn.imp fun h e => (h e.symm).symm) hm hm' rfl
  have h : p.2 = m := congrArg Prod.snd hh
  rw [h] at ha
  have hs := ht.1
  rw [ha,Option.map_some,Option.some.injEq] at hs
  omega

end Lachesis.FA4
