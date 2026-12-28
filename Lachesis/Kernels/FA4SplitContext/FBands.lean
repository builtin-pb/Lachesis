import Kernels.FA4SplitContext.FBand
import Kernels.FA4SplitContext.FSoftRegs
import Kernels.FA4SplitContext.FEpilogue

/-! # All lane-dependent bases stay in their assigned regions -/
namespace Lachesis.FA4SplitContext.Tile

set_option maxRecDepth 65536
set_option maxHeartbeats 12500000

theorem SoftRegs.bands {x} (h : x < 512) : Band.Good SoftRegs.rows x := by
  have chk : (List.range 512).all (fun i => SoftRegs.rows.all (fun d => Band.ok d i)) =
      true := by decide +kernel
  exact List.all_eq_true.mp (List.all_eq_true.mp chk x (List.mem_range.mpr h))

theorem Epilogue.bands {x} (h : x < 512) : Band.Good Epilogue.rows x := by
  have chk : (List.range 512).all (fun i => Epilogue.rows.all (fun d => Band.ok d i)) =
      true := by decide +kernel
  exact List.all_eq_true.mp (List.all_eq_true.mp chk x (List.mem_range.mpr h))

end Lachesis.FA4SplitContext.Tile
