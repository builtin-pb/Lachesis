import Kernels.GemmFp4.Contract
import Proofs.Exist.Theorem
import Proofs.Kit.Realizable
import Proofs.Kit.Realizable.Front.LayoutDecode

/-! # A safe execution exists

The decoded CTA barriers have immediate counts. All five tensor maps are launch parameters.
This suffices for the serial construction once safety is established. -/

namespace Lachesis.GemmFp4
open Front Exist.PlacedMaps

variable {ℓ : KLaunch} {d : KDecoded}

private theorem elements (ha : ℓ.Admits d) (h : Contract ℓ d) : Realizable.Elements ℓ := by
  obtain ⟨perm,ha',hb,hc,hd,he⟩ := h.maps
  rintro ⟨n,m⟩ mem ax head
  have key := perm.mem_iff.mp (List.mem_map.mpr ⟨(n,m),mem,rfl⟩)
  have unique : ℓ.maps.Pairwise (fun p q => p.1 = q.1 → p = q) :=
    ha.mapsApart.imp fun h he => by omega
  have eq {z} (found : ℓ.maps.lookup n = some z) : m = z :=
    congrArg Prod.snd (unique.forall_of_forall_of_flip (fun _ _ _ => rfl)
      (unique.imp fun h e => (h e.symm).symm) mem (Realizable.Layout.lookup_mem found) rfl)
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at key
  rcases key with rfl | rfl | rfl | rfl | rfl
  · obtain rfl := eq ha'; cases head; exact (by decide : 1 ≤ 16)
  · obtain rfl := eq hb; cases head; exact (by decide : 1 ≤ 16)
  · obtain rfl := eq hc; cases head; exact (by decide : 2 ≤ 16)
  · obtain rfl := eq hd; cases head; exact (by decide : 2 ≤ 16)
  · obtain rfl := eq he; cases head; exact (by decide : 2 ≤ 16)

/-- The registers that give each tensor copy its map, including those that form the generic addresses.
The check examines every writer of these registers. -/
def mapRegs : List (Nat × Nat) := by_elab
  let .ok d := decodeKernelText text | throwError "cannot decode"
  let need := d.body.foldr (fun (_,i) ks =>
    match i with
    | .cpBulk _ sw dst src .. => (if sw = .sp .global then src else dst).reg?.toList ++ ks
    | .alu _ r xs => if ks.contains r then xs.filterMap Src.reg? ++ ks else ks
    | _ => ks) ([] : List Nat)
  return Lean.toExpr (constants (d.body.filter fun (_,i) => (Instr.dsts i).any need.contains))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem fixed : mapsAt mapRegs ([2,4,6,8,10].map (param text.program)) text.program = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem barriers {g b x f} (mem : (g, Instr.bar b x f) ∈ text.program.body) :
    (∃ n, x = .imm n) ∧ (f = .sync ∨ f = .arrive) := by
  have all : text.program.body.all (fun p => match p.2 with
      | .bar _ (.imm _) f => (f matches .sync | .arrive)
      | .bar .. => false
      | _ => true) = true := by decide +kernel
  have h := List.all_eq_true.mp all _ mem
  clear mem all
  cases x <;> cases f <;> simp at h ⊢

set_option maxRecDepth 12000 in
theorem fit (ha : ℓ.Admits text.program) (h : Contract ℓ text.program) : Exist.Fit (ℓ.prog text.program) := by
  refine Exist.fit_of_tiled text.decoded ha.tiles ha.even ?_ ?_ (elements ha h) (of_mapsAt fixed ?_)
  · intro t u j g b x f _ hc s z rs us _ _ _ _ _ _ _ a a' h₁ h₂
    obtain ⟨⟨n, rfl⟩, _⟩ := barriers (List.mem_of_getElem? hc)
    change some n = some a at h₁
    change some n = some a' at h₂
    rw [← Option.some.inj h₁, ← Option.some.inj h₂]
  · intro t g b n f hm
    exact (barriers hm).2
  · intro n hn
    obtain ⟨_,a,b,c,d,e⟩ := h.maps
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> simp only [a,b,c,d,e] <;> rfl

theorem realizable_of_safe (ha : ℓ.Admits d) (h : Contract ℓ d) (hd : decodeKernelText text = .ok d)
    (safe : (ℓ.prog d).Safe) : Realizable (ℓ.prog d) := by
  obtain rfl := Except.ok.inj (text.decoded.symm.trans hd)
  exact Exist.realizable_of_safe (fit ha h) safe

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.realizable_of_safe
