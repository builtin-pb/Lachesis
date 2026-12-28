import Kernels.FA4SplitContext.TileRegion

/-! # Mailbox separation even for a speculative descriptor read

Any legal swizzle changes only the low seven bits. A copy whose shared
base is at least 3456 therefore cannot reach the mailbox at 3392–3423.
This holds before the issued map contents have been reconstructed.
-/
namespace Lachesis.FA4SplitContext.Tile
open Front
variable {m : Tmap} {sh : Nat} {ps : List (Option Nat × Nat)}

private theorem swizzle_floor (ok : m.Ok) {l : Nat} (h : 3456 ≤ l) :
    3456 ≤ (l ^^^ l / 128 % (m.span / m.atom) * m.atom) := by
  have shapes := ok.1
  simp only [List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at shapes
  have mask : l / 128 % (m.span / m.atom) * m.atom < 2^7 := by
    rcases shapes with ⟨h,g⟩|⟨h,g⟩|⟨h,g⟩|⟨h,g⟩|⟨h,g⟩ <;> rw [h,g] <;> omega
  have high : (l ^^^ l / 128 % (m.span / m.atom) * m.atom) / 2^7 = l / 2^7 := by
    rw [Nat.xor_div_two_pow,Nat.div_eq_of_lt mask,Nat.xor_zero]
  omega

private theorem bytes_floor {cs : List Int} (floor : 3456 ≤ sh)
    (data : m.bytes cs sh = some ps) : ∀ p ∈ ps, 3456 ≤ p.2 := by
  simp only [Tmap.bytes,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at data
  obtain ⟨a,ha,_,_,_,check,rfl⟩ := data
  have ok : m.Ok := by
    simp only [guard] at check
    split at check
    · rename_i h; exact h.1
    contradiction
  intro p hp
  obtain ⟨⟨q,i⟩,_,mem⟩ := List.mem_flatMap.mp hp
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
  apply swizzle_floor ok
  omega

theorem rows_floor {cs : List (List Int)} (floor : 3456 ≤ sh)
    (data : m.rows cs sh = some ps) : ∀ p ∈ ps, 3456 ≤ p.2 := by
  obtain ⟨rows,hs,rfl⟩ := Option.map_eq_some_iff.mp data
  intro p hp
  obtain ⟨row,hr,mem⟩ := List.mem_flatten.mp hp
  obtain ⟨⟨cs',j⟩,_,hb⟩ := mapM_mem hs _ hr
  exact bytes_floor (floor.trans (Nat.le_add_right _ _)) hb _ mem

end Lachesis.FA4SplitContext.Tile
