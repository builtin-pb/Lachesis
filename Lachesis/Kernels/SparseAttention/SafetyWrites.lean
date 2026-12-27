import Kernels.SparseAttention.OutputUnique
import Kernels.SparseAttention.GuideProgram

/-! # Global bytes have at most one writer even before completion -/

namespace Lachesis.SparseAttention
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {x y : H.E} {l : Loc}

theorem History.listed (he : (k.prog d).Executes H.runs H.X) : Output.Listed H := by
  intro t hw _
  obtain ⟨_,issued⟩ := H.issued.1 t
  obtain ⟨_,script⟩ := H.scripts t
  obtain ⟨_,_,_,_,path,_⟩ := script.walk (fun _ _ => .all he _ _) issued
  obtain ⟨rest,eq,_⟩ :=
    (Output.Projects.program_order H.setup H.issued.2.2 hw).prefix_list path
  exact ⟨_,eq⟩

theorem History.one_writer (he : (k.prog d).Executes H.runs H.X)
    (start : CLC.Started H H.start) (hg : H.X.space l = .global)
    (wx : H.X.Writes x) (wy : H.X.Writes y)
    (nx : ¬H.X.IsInit x) (ny : ¬H.X.IsInit y)
    (hx : H.X.In x l) (hy : H.X.In y l) : x = y :=
  Output.Listed.same (History.listed he) (History.writer start wx nx hx hg)
    (History.writer start wy ny hy hg) hx hy

end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.History.one_writer
