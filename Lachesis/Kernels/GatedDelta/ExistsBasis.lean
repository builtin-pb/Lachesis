import Kernels.GatedDelta.Code
import Proofs.Exist.Decoded

/-! # Launch conditions for the serial execution
The descriptor replacements are independent instructions. The copies
use one destination, and all CTA barriers have immediate counts. -/

namespace Lachesis.GatedDelta
open Front Exist

variable {k : KLaunch} {d : KDecoded}

namespace Setup
variable (h : Setup k d)
include h

private theorem ctorChecks :
    (d.body.all fun p => match p.2 with
      | .bar _ x f => (x matches .imm _) && (f matches .sync | .arrive)
      | .cpBulk _ _ _ _ _ _ cm _ => cm.isNone
      | .cpFenceProxy .. => false
      | _ => true) = true := by
  rw [h.body]
  decide +kernel

theorem oneDest {t : Thread k} {s : TState Reg} {g dw sw dst src sz mb cm b}
    (line : (env k d t).code[s.pc]? = some (g,.cpBulk dw sw dst src sz mb cm b)) :
    cm = none := by
  have ok := List.all_eq_true.mp h.ctorChecks _ (List.mem_of_getElem? line)
  exact Option.isNone_iff_eq_none.mp ok

theorem noProxy (t : Thread k) (s : TState Reg) (g a b) :
    (env k d t).code[s.pc]? ≠ some (g,.cpFenceProxy a b) := by
  intro line
  have ok := List.all_eq_true.mp h.ctorChecks _ (List.mem_of_getElem? line)
  cases ok

private theorem elemWidth : Realizable.Elements k := by
  intro p hp a ha
  rw [h.host.maps] at hp
  simp only [maps,fourMaps,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> cases ha <;> exact (by decide : 2 ≤ 16)

private theorem tilesOne : k.clusters.Tiles := by
  simp [Clusters.Tiles,h.host.cluster,Nat.mod_one]

private theorem noPeer : d.peers = true → Even (PTX.vol k.cluster) := by
  rw [h.program]
  intro hp
  cases hp

theorem serialFrame : Exist.Cluster.Frame k d :=
  Exist.Cluster.frame (.of_text h.dec) h.tilesOne h.noPeer h.elemWidth

theorem basis : Basis (k.prog d) := by
  have bars : (d.body.all fun p => match p.2 with
      | .bar _ x f => (x matches .imm _) && (f matches .sync | .arrive)
      | _ => true) = true := by
    apply List.all_eq_true.mpr
    intro p hp
    have check := List.all_eq_true.mp h.ctorChecks p hp
    obtain ⟨_,i⟩ := p
    cases i <;> first | rfl | exact check
  exact basis_of_tiled (.of_text h.dec) h.tilesOne h.noPeer
    (counts_of_immediate bars) (syncs_of_immediate bars) h.elemWidth

end Setup
end Lachesis.GatedDelta
