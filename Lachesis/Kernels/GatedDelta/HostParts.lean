import Kernels.GatedDelta.HostBuffers
import Kernels.GatedDelta.HostCopy

/-! # Recovering both footprints of a transfer from its coordinates -/

namespace Lachesis.GatedDelta
open Front

def hostAt (k : KLaunch) (a : Nat) := (k.allocLoc 1 a).getD default

def tileGlobal (k : KLaunch) (j : Fin 4) (n h t u : Nat) :=
  (inside n t).map fun i => hostAt k (gaddr k j h t u i)

def tileShared (c o : Nat) (I : List (Nat × Nat × Nat)) :=
  I.map fun i => sm c (o + spot i.1 i.2.1 i.2.2)

theorem mem_inside {n t : Nat} {i : Nat × Nat × Nat} :
    i ∈ inside n t ↔ i ∈ idx ∧ t + i.1 < n := by simp [inside]

theorem mem_outside {n t : Nat} {i : Nat × Nat × Nat} :
    i ∈ outside n t ↔ i ∈ idx ∧ n ≤ t + i.1 := by simp [outside]

theorem gaddr_bounds {k : KLaunch} {j : Fin 4} {n h t u : Nat} {i : Nat × Nat × Nat}
    (hn : n ≤ T k) (hh : h < 32) (hu : u < 2) (hi : i ∈ inside n t) :
    (tensor j).addr k ≤ gaddr k j h t u i ∧
      gaddr k j h t u i < (tensor j).addr k + (tensor j).size k := by
  obtain ⟨hi, ht⟩ := mem_inside.1 hi
  obtain ⟨-, he, hy⟩ := mem_idx.1 hi
  have size : (tensor j).size k = if j.val < 2 then T k * 4096 else T k * 8192 := by
    fin_cases j <;> rfl
  rw [size]
  dsimp only [gaddr]
  split_ifs <;> omega

namespace Setup
variable {k : KLaunch} {d : KDecoded} (s : Setup k d) (p : Thread k)
  {j : Fin 4} {n h t u o : Nat}
include s

theorem tile_at (j : Fin 4) (hn : n ≤ T k) (hh : h < 32) (hu : u < 2)
    {i : Nat × Nat × Nat} (hi : i ∈ inside n t) :
    k.allocLoc 1 (gaddr k j h t u i) = some (hostAt k (gaddr k j h t u i)) := by
  obtain ⟨ha, hb⟩ := gaddr_bounds (j := j) hn hh hu hi
  obtain ⟨l, hl, -⟩ := s.allocAt (s.buffer (tensor j)) ha (al := 1) hb Nat.one_pos (Nat.mod_one _)
  rw [hostAt, hl]
  rfl

theorem tile_global (j : Fin 4) (t : Nat) (hn : n ≤ T k) (hh : h < 32) (hu : u < 2) :
    (inside n t).mapM (fun i => (env k d p).locate (.sp .global) 1 (gaddr k j h t u i)) =
      some (tileGlobal k j n h t u) := by
  apply mapM_all
  intro i hi
  rw [s.global]
  exact s.tile_at j hn hh hu hi

theorem tile_shared {I : List (Nat × Nat × Nat)} (ho : o + 8192 ≤ smBytes)
    (hs : I ⊆ idx) :
    I.mapM (fun i => (env k d p).locate (.sp .shared) 1 (adr o + spot i.1 i.2.1 i.2.2)) =
      some (tileShared p.1 o I) := by
  apply mapM_all
  intro i hi
  obtain ⟨hr, he, hy⟩ := mem_idx.1 (hs hi)
  have := spot_lt hr he hy
  rw [adr_add]
  exact s.own p (.inl rfl) (by omega) (Nat.mod_one _) (Nat.mod_one _)

theorem rank0 (ho : o < smBytes) : (env k d p).rank (adr o) = some 0 := by
  have ha : (env k d p).mapa (adr o) 0 = some (adr o) :=
    s.mapa p (by unfold adr; unfold smBytes at ho; omega)
  unfold Env.rank
  rw [show List.range 32 = 0 :: (List.range 32).tail from rfl, List.find?_cons, ha]
  simp

/-- The tensor maps placed by the launch are in the parameter window. No workspace address is such a place. -/
theorem workspace_dynamic {j : Nat} (hj : j < 4) :
    (env k d p).tmap (work k p.1 j) = none := by
  have hw := s.work_bounds p.1.isLt hj
  obtain ⟨A, ha, h1, h2⟩ := s.buffer .work
  have hw' := s.admits.windows A ha .param paramGeneric slotSpace rfl
  change k.maps.lookup _ = _
  rw [s.host.maps]
  have outside (i : Nat) (hi : i < 16) : (work k p.1 j == paramGeneric + slotSize * (i+1)) = false := by
    apply beq_eq_false_iff_ne.2
    unfold slotSize
    unfold slotSpace at hw'
    omega
  simp only [maps, fourMaps, List.lookup_cons, List.lookup_nil, outside 5 (by decide),
    outside 7 (by decide), outside 9 (by decide), outside 13 (by decide)]

end Setup
end Lachesis.GatedDelta
