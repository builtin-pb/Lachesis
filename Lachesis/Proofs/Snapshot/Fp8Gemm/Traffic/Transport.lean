import Proofs.Snapshot.Fp8Gemm.Traffic.Profile
import Proofs.Snapshot.Shared.Project.Tile

/-!
# Addresses at the destination

A multicast preserves offsets. Its signal can be redirected once
more to a peer. The map's packed rows are a permutation of the
complete box, including zero-filled elements. Thus none of its
writes can wrap into the next CTA's control words.
-/

namespace Lachesis.Gemm.Traffic

open Front Project

abbrev octet (home j : Nat) := Loc.byte "_ZN7cutlass4smemE" (some (home,none)) j

theorem within {v home off j k : Nat} (h : octet home j ∈ bytes v off k) :
    home = v ∧ off ≤ j ∧ j < off + k := by
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp h
  cases eq
  have := List.mem_range.mp hi
  exact ⟨rfl,by omega,by omega⟩

variable {ℓ : KLaunch} {a b c u t home j r off v : Nat}
    (h : Host ℓ program a b c) {ad : Nat → Option Nat} {mask : Option Nat} {w : Win}

local notation "e" => ℓ.env program u t
include h

theorem routed {q : Nat} (hi : off < 230400)
    (route : (e).mapa (base r off) q = some v) : q < 4 ∧ v = base q off := by
  have size : PTX.vol ℓ.cluster = 4 := by rw [h.cluster]; rfl
  change mapaOf (PTX.vol ℓ.cluster) (base r off) q = some v at route
  rw [mapaOf,size] at route
  split at route
  · rename_i lt
    rw [(window (r := r) hi).2,← Nat.add_assoc] at route
    exact ⟨lt.2,(Option.some.inj route).symm⟩
  contradiction

theorem delivered (dest : (w,ad) ∈ (e).dests .cluster mask)
    (hr : r < 4) (hi : off < 230400) (send : ad (base r off) = some v) :
    w = .cluster ∧ ∃ q < 4, v = base q off := by
  cases mask with
  | none =>
    obtain ⟨rfl,rfl⟩ : w = .cluster ∧ ad = some := by simpa using dest
    exact ⟨rfl,r,hr,(Option.some.inj send).symm⟩
  | some m =>
    simp only [Env.dests,List.mem_map,Prod.mk.injEq] at dest
    obtain ⟨q,_,rfl,rfl⟩ := dest
    obtain ⟨_,_,mapa⟩ := Option.bind_eq_some_iff.mp send
    exact ⟨rfl,q,routed h hi mapa⟩

end Lachesis.Gemm.Traffic
