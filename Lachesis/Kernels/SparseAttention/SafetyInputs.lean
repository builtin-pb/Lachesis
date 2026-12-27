import Kernels.SparseAttention.SafetyInputsTransfer

/-! # Shared sources of a completed matrix visit -/

namespace Lachesis.SparseAttention.Memory
open Front Layout

variable {k : KLaunch} {d : KDecoded} {H : History k d}
    {c : Fin k.nctas} {r p I : Nat}

set_option maxHeartbeats 750000
set_option maxRecDepth 5000

theorem Order.inputs (O : Order H) (he : (k.prog d).Executes H.runs H.X)
    (ranked : ∀ c z, z < 204800 → Mma.Ranked H.X (sm c z))
    (uses : ∀ c z hz e b, (ranked c z hz).uses e b ↔ Input.Use H c z e b)
    (vis : Visit k c 0 0 (tasks k H.runs c) r p I) (W : Mma.VisitWitness H c r p I) :
    Mma.Ordered W.events W.providers := by
  constructor
  · intro i hi l hl z hz y hy
    have hu := feature_lt (b := l/64) (by omega) hi hz
    have loc := low (s := (I+1)%3) (by omega) (by omega : l%64 < 64) hu hy
    have a := W.events.cp i hi
    have idx := copy_index (w := W.issue) W.stamp hi
    rw [← W.events.cpIndex _ hi] at idx
    have hit := List.mem_of_getElem? (rows16_at (c := c)
      (f := fun l z => kv ((I+1)%3) (l%64) (feature (l/64) (16*i+z))) hl hz hy)
    exact Input.queried ranked uses O.clock he W.issue vis W.stamp (issuer H c)
      (by omega) hu hy a.read (Input.sample O.clock vis (issuer H c)
        loc idx a.head a.read Input.rowsLocal hit (Input.copy hi hit))
  · intro j hj i hi l hl z hz y hy
    have hu := feature_lt (b := l/64) (by omega) hi hz
    have loc := low (s := (I+j)%3) (by omega) (by omega : l%64 < 64) hu hy
    have a := W.events.qk j hj i hi
    have idx := score_index (w := W.issue) W.stamp hj hi
    rw [← W.events.qkIndex _ hj _ hi] at idx
    have hit := List.mem_of_getElem? (rows16_at (c := c)
      (f := fun l z => kv ((I+j)%3) (l%64) (feature (l/64) (16*i+z))) hl hz hy)
    exact Input.cached ranked uses O.clock he W.providers vis W.sources hj
      (by omega) hu hy a.b (Input.sample O.clock vis (issuer H c)
        loc idx a.head a.b Input.rowsLocal hit (Input.key hj hi hit))
  · intro j hj u hu i hi v hv z hz y hy
    have loc := low (s := (I+j)%3) (by omega) (by omega : 16*i+z < 64)
      (by omega : 256*u+v < 576) hy
    have a := W.events.pv j hj u hu i hi
    have idx := product_index (w := W.issue) W.stamp hj hu hi
    rw [← W.events.pvIndex _ hj _ hu _ hi] at idx
    have hit := List.mem_of_getElem? (rows16_at (c := c)
      (f := fun v z => kv ((I+j)%3) (16*i+z) (256*u+v)) hv hz hy)
    exact Input.cached ranked uses O.clock he W.providers vis W.sources hj
      (by omega) (by omega) hy a.b (Input.sample O.clock vis (issuer H c)
        loc idx a.head a.b Input.rowsLocal hit (Input.value hj hu hi hit))

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Order.inputs
