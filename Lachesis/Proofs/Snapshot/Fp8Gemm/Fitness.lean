import Proofs.Snapshot.Shared.Project.Constants
import Proofs.Snapshot.Fp8Gemm.Decoded

/-! # A complete execution follows from safety for every host launch

The operand table and all its dependencies are obtained from the
text. There are no source line numbers or hand-supplied constants
other than the host's tensor map offsets.
-/

namespace Lachesis.Gemm

open Front Exist.PlacedMaps

noncomputable def constants : List (Nat × Nat) := by_elab Project.fixed text

private def addresses : List Nat :=
  [128,384,1664].map (paramGeneric + 262144 + ·)

set_option maxRecDepth 64000
set_option maxHeartbeats 12000000 in
theorem operands : mapsAt constants addresses program := by by_reduction

set_option maxHeartbeats 12000000 in
theorem counts : program.body.all (fun p => match p.2 with
      | .bar _ x f => (lit (constants.lookup ·) x).isSome && (f matches .sync | .arrive)
      | _ => true) := by by_reduction

/-- The six slots, including the fallback map addresses, have only
one- and two-byte elements. -/
theorem Host.elements {ℓ : KLaunch} {d : KDecoded} {a b c} (h : Host ℓ d a b c) :
    Realizable.Elements ℓ := by
  obtain ⟨perm,ha,ha',hb,hb',hc,hd⟩ := h.maps
  rintro ⟨n,m⟩ mem ax head
  have key : n ∈ ℓ.maps.map (·.1) := List.mem_map.mpr ⟨(n,m),mem,rfl⟩
  have keys := perm.mem_iff.mp key
  have unique : ℓ.maps.Pairwise (fun p q => p.1 = q.1 → p = q) :=
    h.admits.2.2.2.2.2.2.2.1.imp fun h he => by omega
  have eq {z} (found : ℓ.maps.lookup n = some z) : m = z :=
    congrArg Prod.snd (unique.forall_of_forall_of_flip (fun _ _ _ => rfl)
      (unique.imp fun h e => (h e.symm).symm) mem (Realizable.Layout.lookup_mem found) rfl)
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at keys
  rcases keys with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    first | obtain rfl := eq ha | obtain rfl := eq ha' | obtain rfl := eq hb |
      obtain rfl := eq hb' | obtain rfl := eq hc | obtain rfl := eq hd
    cases head
    first | exact (by decide : 1 ≤ 16) | exact (by decide : 2 ≤ 16)

theorem fit {ℓ : KLaunch} (hc : Contract ℓ program) : Exist.Fit (ℓ.prog program) := by
  obtain ⟨a,b,c,h⟩ := hc
  obtain ⟨_,ha,_,hb,_,_,hd'⟩ := h.maps
  obtain ⟨fixed,syncs⟩ := barriers (ℓ := ℓ) operands counts
  refine Exist.fit_of_tiled decoded h.admits.tiles h.admits.even fixed syncs h.elements
    (of_mapsAt operands ?_)
  have block_eq : block program = paramGeneric + 262144 := rfl
  unfold addresses
  rw [← block_eq]
  intro n mem
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact Option.isSome_iff_exists.mpr ⟨_,ha⟩
  · exact Option.isSome_iff_exists.mpr ⟨_,hb⟩
  · exact Option.isSome_iff_exists.mpr ⟨_,hd'⟩

/-- For this text and host, the remaining obligation is precisely safety. -/
theorem claim_iff_safe :
    KernelClaim text Contract ↔ ∀ ℓ, Contract ℓ program → (ℓ.prog program).Safe := by
  constructor
  · rintro ⟨d,hd,_,_,h⟩
    cases Except.ok.inj (hd.symm.trans decoded)
    exact fun ℓ hc => (h ℓ hc).1
  intro safe
  exact ⟨program,decoded,rfl,inhabits layout,
    fun ℓ hc => ⟨safe ℓ hc,Exist.realizable_of_safe (fit hc) (safe ℓ hc)⟩⟩

end Lachesis.Gemm
