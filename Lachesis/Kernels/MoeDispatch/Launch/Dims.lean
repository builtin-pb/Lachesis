import Kernels.MoeDispatch.Code

/-! # The six grids and their special registers

All the work is along x. The linear block and thread indices therefore already
give the coordinates that the texts use.
-/

namespace Lachesis.Dispatch.History
open Front

variable {C : Calls} {S : Launches} (H : History S C) (t : S.Thread)
include H

theorem dims {s : Nat} (hk : t.1.val/8%6 = s) :
    t.2.1.val < (C.geometry (t.1.val/48) (t.1.val%8) s).1 ∧
    t.2.2.val < (C.geometry (t.1.val/48) (t.1.val%8) s).2.1 := by
  refine ⟨lt_of_lt_of_eq t.2.1.isLt ?_, lt_of_lt_of_eq t.2.2.isLt ?_⟩ <;>
    rw [H.contract.call, hk] <;> simp only [Calls.run, KLaunch.nctas, KLaunch.nthreads, PTX.vol,
      Nat.mul_one]

private theorem ctaid :
    S.launches[t.1].ℓ.sreg S.launches[t.1].d t.2 (.ctaid .x) = t.2.1.val := by
  change t.2.1.val % S.launches[t.1].ℓ.grid.1 = _
  apply Nat.mod_eq_of_lt
  refine lt_of_lt_of_eq t.2.1.isLt ?_
  rw [H.contract.call]
  simp only [KLaunch.nctas, Calls.run, PTX.vol, Nat.mul_one]

private theorem tid :
    S.launches[t.1].ℓ.sreg S.launches[t.1].d t.2 (.tid .x) = t.2.2.val := by
  change t.2.2.val % S.launches[t.1].ℓ.block.1 = _
  apply Nat.mod_eq_of_lt
  refine lt_of_lt_of_eq t.2.2.isLt ?_
  rw [H.contract.call]
  simp only [KLaunch.nthreads, Calls.run, PTX.vol, Nat.mul_one]

private theorem ntid {s : Nat} (hk : t.1.val/8%6 = s) :
    S.launches[t.1].ℓ.sreg S.launches[t.1].d t.2 (.ntid .x) =
      (C.geometry (t.1.val/48) (t.1.val%8) s).2.1 := by
  change S.launches[t.1].ℓ.block.1 = _
  rw [H.contract.call, hk]
  rfl

theorem prepare_dims (hk : t.1.val/8%6 = 0) :
    t.2.1.val < 1 ∧ t.2.2.val < 8 :=
  H.dims t hk

theorem prepare_regs (hk : t.1.val/8%6 = 0) (r : Nat) :
    (S.prog.env t).start.regs r = [t.2.1.val, 8, t.2.2.val][r]? := by
  have regs : S.launches[t.1].d.sregs = [.ctaid .x, .ntid .x, .tid .x] := by
    rw [H.contract.call, hk]
    rfl
  rw [initial, ← List.getElem?_map, regs]
  simp only [List.map_cons, List.map_nil, H.ctaid t, H.tid t, H.ntid t hk]
  rfl

theorem kernel_dims (hk : t.1.val/8%6 = 1) :
    t.2.1.val < max (C.rows (t.1.val/48) (t.1.val%8)) 1 ∧ t.2.2.val < 256 :=
  H.dims t hk

theorem kernel_regs (hk : t.1.val/8%6 = 1) (r : Nat) :
    (S.prog.env t).start.regs r = [t.2.2.val, t.2.1.val, 256][r]? := by
  have regs : S.launches[t.1].d.sregs = [.tid .x, .ctaid .x, .ntid .x] := by
    rw [H.contract.call, hk]
    rfl
  rw [initial, ← List.getElem?_map, regs]
  simp only [List.map_cons, List.map_nil, H.ctaid t, H.tid t, H.ntid t hk]
  rfl

theorem sanitize_dims (hk : t.1.val/8%6 = 2) :
    t.2.1.val < (8 * C.slots (t.1.val/48) + 255) / 256 ∧ t.2.2.val < 256 :=
  H.dims t hk

theorem sanitize_regs (hk : t.1.val/8%6 = 2) (r : Nat) :
    (S.prog.env t).start.regs r = [t.2.1.val, 256, t.2.2.val][r]? := by
  have regs : S.launches[t.1].d.sregs = [.ctaid .x, .ntid .x, .tid .x] := by
    rw [H.contract.call, hk]
    rfl
  rw [initial, ← List.getElem?_map, regs]
  simp only [List.map_cons, List.map_nil, H.ctaid t, H.tid t, H.ntid t hk]
  rfl

theorem expert_dims (hk : t.1.val/8%6 = 3) :
    t.2.1.val < 8 * C.slots (t.1.val/48) * rowBytes / (256 * 16) ∧ t.2.2.val < 256 :=
  H.dims t hk

theorem expert_regs (hk : t.1.val/8%6 = 3) (r : Nat) :
    (S.prog.env t).start.regs r = [t.2.1.val, t.2.2.val][r]? := by
  have regs : S.launches[t.1].d.sregs = [.ctaid .x, .tid .x] := by
    rw [H.contract.call, hk]
    rfl
  rw [initial, ← List.getElem?_map, regs]
  simp only [List.map_cons, List.map_nil, H.ctaid t, H.tid t]

theorem stage_dims (hk : t.1.val/8%6 = 4) :
    t.2.1.val < max (if C.direct (t.1.val/48) (t.1.val%8) then 0 else 8 * C.slots (t.1.val/48)) 1 ∧ t.2.2.val < 256 :=
  H.dims t hk

theorem stage_regs (hk : t.1.val/8%6 = 4) (r : Nat) :
    (S.prog.env t).start.regs r = [t.2.1.val, 256, t.2.2.val][r]? := by
  have regs : S.launches[t.1].d.sregs = [.ctaid .x, .ntid .x, .tid .x] := by
    rw [H.contract.call, hk]
    rfl
  rw [initial, ← List.getElem?_map, regs]
  simp only [List.map_cons, List.map_nil, H.ctaid t, H.tid t, H.ntid t hk]
  rfl

theorem combine_dims (hk : t.1.val/8%6 = 5) :
    t.2.1.val < max (C.rows (t.1.val/48) (t.1.val%8)) 1 ∧ t.2.2.val < 256 :=
  H.dims t hk

theorem combine_regs (hk : t.1.val/8%6 = 5) (r : Nat) :
    (S.prog.env t).start.regs r = [t.2.1.val, t.2.2.val, 256][r]? := by
  have regs : S.launches[t.1].d.sregs = [.ctaid .x, .tid .x, .ntid .x] := by
    rw [H.contract.call, hk]
    rfl
  rw [initial, ← List.getElem?_map, regs]
  simp only [List.map_cons, List.map_nil, H.ctaid t, H.tid t, H.ntid t hk]
  rfl

end Lachesis.Dispatch.History
