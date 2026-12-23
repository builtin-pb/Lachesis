import Proofs.Kit.Barriers.Continue.Inward
import Proofs.FA4Clc.Plan
import Proofs.FA4.Output

/-! # Check both sets of global-to-shared transfers -/

namespace Lachesis.FA4Clc.Proof
open Front Flow.Barriers

def boxes (d : KDecoded) : Tiles.Layout := ⟨Footprints.addresses d [5,6,7],4,16384⟩

def transfers := Tiles.audit description 200000 budget.liveness 232448 boxes

theorem supplied {ℓ : KLaunch} {d : KDecoded}
    (maps : ∀ i ∈ [5,6,7,8], ∃ m ∈ FA4.mapAt ℓ d i, FA4.Tile m)
    (inputs : ∀ i ∈ [5,6,7], ∀ m ∈ FA4.mapAt ℓ d i, ∀ n, FA4.Reaches m n → FA4.Holds ℓ d n) :
    (boxes d).Supplied ℓ := by
  intro addr hit
  obtain ⟨i,hi,h⟩ := List.mem_filterMap.mp hit
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨m,hm,tile⟩ := maps i (List.mem_append_left [8] hi)
  have map : FA4.mapAt ℓ d i = some m := hm
  refine ⟨m,by simpa [FA4.mapAt,hp] using map,?_,?_⟩
  · obtain ⟨a,b,c,e,he,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := tile.axes
    have pack := fun ok : m.Ok => ok.pack_one (a := a) (by rw [he]; rfl)
      (ok.unpadded (a := a) (by rw [he]; rfl) (by simp [h1,h2])) (by simp [h1])
    simpa [Tiles.Layout.Packed,boxes,he,h1,h2,h3,h4,h5,h6,h7,h8,h9,tile.2.2] using pack
  intro cs sh ps hps q hq n eq
  have ok := inputs i hi m hm n ⟨cs,sh,ps,q,hps,hq,eq⟩
  cases s : ℓ.allocLoc 1 n
  · simp [FA4.Holds,s] at ok
  rfl

theorem inbound : (decodeKernelText text).toOption.map transfers = some true := by native_decide

end Lachesis.FA4Clc.Proof
