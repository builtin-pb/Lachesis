import Proofs.Snapshot.Shared.Project.Dynamic
import Proofs.Snapshot.Fp8Gemm.Contract

/-! # Both spellings of an access to the dynamic array

One calculation of the footprint suffices for the local word, a
`mapa`-routed arrival, the multicast response and the payload read.
-/

namespace Lachesis.Gemm

open Front

variable {ℓ : KLaunch} {d : KDecoded} {a b c u t r k off : Nat}

def base (r off : Nat) := r * PTX.ctaSharedWindow + 1024 + off

def bytes (u off k : Nat) : List Loc :=
  Project.Dynamic.bytes "_ZN7cutlass4smemE" u off k

theorem base_add (r off j : Nat) : base r off + j = base r (off+j) := Nat.add_assoc _ _ _

theorem window {r off : Nat} (hi : off < 230400) :
    base r off / PTX.ctaSharedWindow = r ∧ base r off % PTX.ctaSharedWindow = 1024 + off := by
  unfold base PTX.ctaSharedWindow
  constructor <;> omega

theorem represent {r off : Nat} (hr : r < 4) (hi : off < 230400) :
    ofInt 32 (base r off : Int) = base r off := by
  have bound : base r off < 2^32 := by unfold base PTX.ctaSharedWindow; omega
  unfold ofInt
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast bound),Int.toNat_natCast]

namespace Host

theorem rank_lt (h : Host ℓ d a b c) (u : Nat) : ℓ.clusters.rank u < 4 := by
  have hr : ℓ.clusters.rank u < PTX.vol ℓ.cluster := Clusters.rank_lt h.admits.tiles u
  rw [h.cluster] at hr
  exact hr

theorem member (h : Host ℓ d a b c) {u r : Nat} (hu : u < ℓ.nctas) (hr : r < 4) :
    ℓ.clusters.cta u r < ℓ.nctas ∧
    ℓ.clusters.rank (ℓ.clusters.cta u r) = r ∧
    ℓ.clusters.clu (ℓ.clusters.cta u r) = ℓ.clusters.clu u :=
  Clusters.cta_spec h.admits.tiles hu (by change r < PTX.vol ℓ.cluster; rw [h.cluster]; exact hr)

theorem mapa (h : Host ℓ d a b c) {q : Nat} (hr : r < 4) (hq : q < 4)
    (hi : off < 230400) : (ℓ.env d u t).mapa (base r off) q = some (base q off) := by
  obtain ⟨div,rem⟩ := window (r := r) hi
  have size : PTX.vol ℓ.cluster = 4 := by rw [h.cluster]; rfl
  change mapaOf (PTX.vol ℓ.cluster) (base r off) q = _
  rw [mapaOf,size,div,rem,ite_eq_left (And.intro hr hq),base,Nat.add_assoc]

/-- How an instruction names shared memory in a CTA. -/
inductive Shared (ℓ : KLaunch) (u : Nat) : Win → Nat → Nat → Prop
  | here : Shared ℓ u (.sp .shared) (ℓ.clusters.rank u) u
  | there (r : Nat) (hr : r < 4) : Shared ℓ u .cluster r (ℓ.clusters.cta u r)

variable {v : Nat} {sp : Win}

private theorem spec (hd : Layout d) : Project.Dynamic d "_ZN7cutlass4smemE" 1024 1024 :=
  ⟨hd.shared.1,hd.shared.2⟩

private theorem Shared.route (h : Host ℓ d a b c) (s : Shared ℓ u sp r v) :
    Project.Dynamic.Route ℓ u sp r v := by
  cases s with
  | here => exact .here
  | there r hr => exact .there r (by rw [h.cluster]; exact hr)

theorem located (h : Host ℓ d a b c) (hd : Layout d) (route : Shared ℓ u sp r v)
    (hi : off < 230400) (al : 1024 % k = 0) (ho : off % k = 0) :
    (ℓ.env d u t).locate sp k (base r off) =
      some (.byte "_ZN7cutlass4smemE" (some (v,none)) off) := by
  exact (spec hd).locate (route.route h) (by rw [h.smem]; exact hi)
    (by unfold PTX.ctaSharedWindow; omega) al ho

theorem region (h : Host ℓ d a b c) (hd : Layout d) (route : Shared ℓ u sp r v)
    (hi : off + k ≤ 230400) (al : 1024 % k = 0) (ho : off % k = 0) :
    (ℓ.env d u t).bytes sp k k (base r off) = some (bytes v off k) := by
  have pos : 0 < k := by by_contra! n; simp [Nat.eq_zero_of_le_zero n] at al
  exact (spec hd).region (route.route h) pos (by rw [h.smem]; exact hi)
    (by unfold PTX.ctaSharedWindow; omega) al ho

theorem barrier (h : Host ℓ d a b c) (hd : Layout d) (route : Shared ℓ u sp r v)
    (hi : off + 8 ≤ 230400) (ho : off % 8 = 0) :
    (ℓ.env d u t).mbar sp (base r off) = some (bytes v off 8) :=
  h.region hd route hi (by decide) ho

theorem scalar (h : Host ℓ d a b c) (hd : Layout d) (route : Shared ℓ u sp r v)
    (hi : off + k ≤ 230400) (al : 1024 % k = 0) (ho : off % k = 0) :
    (ℓ.env d u t).elems sp k 1 (base r off) = some [bytes v off k] := by
  rw [Env.elems_one,h.region hd route hi al ho]
  rfl

end Host

end Lachesis.Gemm
