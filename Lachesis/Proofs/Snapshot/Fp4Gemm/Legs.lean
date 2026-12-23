import Proofs.Snapshot.Fp4Gemm.Legs.Loader
import Proofs.Snapshot.Fp4Gemm.Legs.Mma
import Proofs.Snapshot.Fp4Gemm.Legs.First
import Proofs.Snapshot.Fp4Gemm.Legs.Others

/-! # Every role's legs -/
namespace Lachesis.Fp4
open Front Static

def Role.Ok (r : Role) : Prop := r.rank < 2 ∧ r.w ∈ [0,1,4,5]

noncomputable def Role.legs (r : Role) : Legs := match r.rank, r.w, r.win with
  | 0, 5, true => .r0w5e
  | 0, 5, false => .r0w5o
  | 1, 5, true => .r1w5e
  | 1, 5, false => .r1w5o
  | 0, 4, true => .r0w4e
  | 0, 4, false => .r0w4o
  | 1, 4, true => .r1w4e
  | 1, 4, false => .r1w4o
  | 0, 0, true => .r0w0e
  | 0, 0, false => .r0w0o
  | 1, 0, true => .r1w0e
  | 1, 0, false => .r1w0o
  | 0, _, true => .r0w1e
  | 0, _, false => .r0w1o
  | _, _, true => .r1w1e
  | _, _, false => .r1w1o

noncomputable def Role.outs (r : Role) : Outs := match r.rank, r.w, r.win with
  | 0, 5, true => Legs.outs_r0w5e
  | 0, 5, false => Legs.outs_r0w5o
  | 1, 5, true => Legs.outs_r1w5e
  | 1, 5, false => Legs.outs_r1w5o
  | 0, 4, true => Legs.outs_r0w4e
  | 0, 4, false => Legs.outs_r0w4o
  | 1, 4, true => Legs.outs_r1w4e
  | 1, 4, false => Legs.outs_r1w4o
  | 0, 0, true => Legs.outs_r0w0e
  | 0, 0, false => Legs.outs_r0w0o
  | 1, 0, true => Legs.outs_r1w0e
  | 1, 0, false => Legs.outs_r1w0o
  | 0, _, true => Legs.outs_r0w1e
  | 0, _, false => Legs.outs_r0w1o
  | _, _, true => Legs.outs_r1w1e
  | _, _, false => Legs.outs_r1w1o

theorem Role.Ok.derived {r : Role} (h : r.Ok) : derive (program.body[·]?) r r.outs = some r.legs := by
  obtain ⟨rank,w,win⟩ := r
  obtain ⟨hr,hw⟩ := h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  have : rank = 0 ∨ rank = 1 := by dsimp only at hr; omega
  rcases this with rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;> cases win
  · exact Legs.derive_r0w0o
  · exact Legs.derive_r0w0e
  · exact Legs.derive_r0w1o
  · exact Legs.derive_r0w1e
  · exact Legs.derive_r0w4o
  · exact Legs.derive_r0w4e
  · exact Legs.derive_r0w5o
  · exact Legs.derive_r0w5e
  · exact Legs.derive_r1w0o
  · exact Legs.derive_r1w0e
  · exact Legs.derive_r1w1o
  · exact Legs.derive_r1w1e
  · exact Legs.derive_r1w4o
  · exact Legs.derive_r1w4e
  · exact Legs.derive_r1w5o
  · exact Legs.derive_r1w5e

end Lachesis.Fp4
