import Kernels.SparseAttention.OutputIdentity
import Kernels.SparseAttention.OutputSeparation
import Kernels.SparseAttention.OutputPublication
import Kernels.SparseAttention.Global

/-! # There is at most one non-initial writer of a global byte

This includes the bulk copies and both statistics. The proof uses no
ordering assumption between CTAs. -/

namespace Lachesis.SparseAttention.Output
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {x y : H.E} {l : Loc}

private theorem marked (h : H.Writer x) :
    ∃ t i r, wp t < 4 ∧ (H.runs t)[i]? = some r ∧
      footprint r = some (H.X.fp x) ∧ AtStore H t i r x := by
  rcases h with ⟨t,i,r,fp,n,hw,hr,ev,rec_,j,b,ys,rfl⟩ |
      ⟨t,i,r,issue,rd,a,f,g,hw,hr,head,ev,rec_⟩
  · refine ⟨_,_,_,hw,hr,?_,.scalar ev ?_⟩
    · rw [Exec.fp,ev]
      rcases rec_ with rfl|rfl <;> rfl
    · rcases rec_ with rfl|rfl <;> rfl
  · refine ⟨_,_,_,hw,hr,?_,.bulk (src := f) (v := a) head ev ?_ ?_⟩
    · rw [Exec.fp,ev]
      rcases rec_ with rfl|rfl <;> rfl
    all_goals rcases rec_ with rfl|rfl <;> rfl

theorem Listed.same (paths : Listed H) (hx : H.Writer x) (hy : H.Writer y)
    (lx : H.X.In x l) (ly : H.X.In y l) : x = y := by
  obtain ⟨t,i,a,wt,hi,ma,ax⟩ := marked hx
  obtain ⟨u,j,b,wu,hj,mb,ay⟩ := marked hy
  obtain ⟨ht,r,rm,ha⟩ := paths.location wt hi ma
  obtain ⟨hu,s,sm,hb⟩ := paths.location wu hj mb
  obtain ⟨rfl,ct⟩ := rows_equal H.setup (route_lt H.setup rm) (route_lt H.setup sm) ha hb lx ly
  obtain rfl := ct (unique H.setup H.issued.2.2 ht hu rm sm)
  obtain rfl := paths.index wt hi ma lx hj mb ly
  rw [hi] at hj
  cases hj
  exact ax.once ay hi

theorem same (paths : H.Paths) (hx : H.Writer x) (hy : H.Writer y)
    (lx : H.X.In x l) (ly : H.X.In y l) : x = y :=
  Listed.same (listed paths) hx hy lx ly

theorem sole (paths : H.Paths) (start : CLC.Started H H.start)
    (hw : H.X.Writes x) (hn : ¬H.X.IsInit x)
    (hg : ∀ l ∈ H.X.fp x, H.X.space l = .global) : Sole H.X x := by
  intro l hl y wy ny ly
  exact same paths (History.writer start wy ny ly (hg l hl))
    (History.writer start hw hn hl (hg l hl)) ly hl

end Lachesis.SparseAttention.Output
#print axioms Lachesis.SparseAttention.Output.sole
