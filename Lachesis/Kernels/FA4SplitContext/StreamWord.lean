import Kernels.FA4SplitContext.PrepareMemory
import Kernels.FA4SplitContext.TileStream
import Kernels.FA4SplitContext.Tile
import Kernels.DeepSeekRouter.Producer.InputBits
import Proofs.Kit.Param

/-! # Any four consecutive initialized bytes, as seen by the stream -/
namespace Lachesis.FA4SplitContext.History
open Front Exec
variable {c : Call} {S : Launches} {p f a : Launched} (H : History c S p f a)
include H
theorem written_byte {base n o i : Nat} {l : Loc} (hw : p.ℓ.Written base n)
    (ho : o+4 ≤ n) (hi : i < 4) (hl : p.ℓ.allocLoc 1 (base+o+i) = some l) :
    S.prog.init (none,l) = .num (p.ℓ.word (base+o) / 256^i % 256) := by
  obtain ⟨alloc,ha,lo,up,init⟩ := hw
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp ha
  have find : p.ℓ.allocs.find? (fun b => b.base ≤ base+o ∧
      base+o+4 ≤ b.base+b.size) = some alloc := by
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp
      ((List.find?_isSome (xs := p.ℓ.allocs) (p := fun b =>
        b.base ≤ base+o ∧ base+o+4 ≤ b.base+b.size)).mpr
        ⟨alloc,ha,by simp; omega⟩)
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some hb)
    have u := List.find?_some hb
    simp only [decide_eq_true_eq] at u
    obtain rfl : k = j := by
      by_contra ne
      rcases H.first_admits.apart k j b alloc hk hj ne with h|h <;> omega
    exact hb.trans (hk.symm.trans hj)
  let u := base + o - alloc.base
  have nums : ∀ b < 4, (alloc.init (u+b)).isSome := by
    intro b hb
    rw [show u+b = base-alloc.base+(o+b) by unfold u; omega]
    exact init _ (by omega)
  have byte : (alloc.init (u+i)).map Fin.val = some (p.ℓ.word (base+o) / 256^i % 256) := by
    rw [KLaunch.word,find,Option.map_some,Option.getD_some]
    have h := Router.History.byte_of_sum (fun b => alloc.init (u+b)) nums hi
    rw [bits,pow_mul,show 2^8 = 256 from rfl] at h
    exact h
  have mem := (H.accepts.2.1 p (by rw [H.launches];simp)).2.2.2.1 j _ hj
  have ident := (H.contract.device p (by simp)).2.2.2.2.1
  rw [mem,ident] at byte
  obtain ⟨v,hv,eq⟩ := Option.map_eq_some_iff.mp byte
  have loc := allocLoc_eq _ hj (show alloc.base ≤ base+(o+i) by omega)
    (show base+(o+i)+1 ≤ alloc.base+alloc.size by omega) (Nat.mod_one _) Nat.one_pos
    (fun k b h => H.first_admits.apart k j b alloc h hj)
  rw [show base+(o+i)-alloc.base = u+i by unfold u; omega] at loc
  change S.init j (u+i) = some v at hv
  rw [Nat.add_assoc,loc] at hl
  cases hl
  simp only [Launches.prog,hv,eq]

end Lachesis.FA4SplitContext.History
