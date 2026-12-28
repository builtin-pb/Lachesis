import Kernels.FA4Backward.Pre.Unique
import Kernels.FA4Backward.Collect
import Kernels.FA4Backward.Post.Bytes

/-! # The final word in each statistics slot

The only ownership information needed beyond preprocessing is the
launch of a writer that overlaps such a byte. The unique actual
store, including its width and coherence relation to any initial
writes, then gives the final value of the entire slot. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup
open private width from Kernels.FA4Backward.Post.Bytes

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {H : History S} {b h q : Nat}

def StatOrigin (D : Setup S) (H : History S) : Prop :=
  ∀ x, x = Buffer.dot ∨ x = .log₂ → ∀ w l o, o < D.c.bytes x →
    D.A.ℓ.allocLoc 1 (D.c.base x+o) = some l →
    H.X.Writes w → ¬H.X.IsInit w → H.X.In w (none,l) →
    ∃ u : S.Thread, Pre.Active D u ∧ H.X.thOf w = some u

theorem row (D : Setup S) (all : S.prog.Executes H.runs H.X) (hc : S.prog.Complete H.runs)
    (cf : Confined D.c D.A.ℓ H.X) (origin : StatOrigin D H)
    (hb : b < D.c.batch) (hh : h < D.c.channels .q) (hq : q < D.c.queries) :
    ∃ dot log,
      (∀ T : Table, T.dot b h q = dot → T.log₂ b h q = log → Prepared D.c D.A.ℓ T b h q) ∧
      Backward.Final D.A.ℓ H.X (statistic D.c .dot b h q) 4 dot ∧
      Backward.Final D.A.ℓ H.X (statistic D.c .log₂ b h q) 4 log := by
  obtain ⟨dot,log,ready,produced⟩ := Pre.produced_words D all hc cf hb hh hq
  have last (x : Buffer) (w : Nat) (which : x = .dot ∧ w = dot ∨ x = .log₂ ∧ w = log) :
      Backward.Final D.A.ℓ H.X (statistic D.c x b h q) 4 w := by
    obtain ⟨small,ls,z,bytes,fp,val,wr,non,_,_,only⟩ := produced x w which
    have hx : x = .dot ∨ x = .log₂ := which.imp And.left And.left
    obtain ⟨lo,hi,_⟩ := Layout.statistic_range D.inv.sizes hx hb hh hq
    refine ⟨ls,bytes,Collect.ends H.ok (width H ls)
      ((bytesAt.distinct bytes).map (fun _ _ he => (Prod.mk.inj he).2)) ?_ ?_⟩
    · rw [List.length_map,(mapM_getElem? bytes).1,List.length_range]
      exact small
    intro g hg
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hg
    obtain ⟨here,unique⟩ := only l hl
    refine ⟨z,wr,here,val,.inr fp,?_⟩
    intro a write hit
    by_cases init : H.X.IsInit a
    · exact .inr (H.ok.wf.co_init _ _ init wr ⟨_,hit,here⟩ (by rintro rfl; contradiction))
    obtain ⟨o,ho,loc⟩ := mapM_mem bytes _ hl
    rw [List.mem_range] at ho
    let off := statistic D.c x b h q+o-D.c.base x
    have addr : D.A.ℓ.allocLoc 1 (D.c.base x+off) = some l := by
      rw [show D.c.base x+off = statistic D.c x b h q+o by unfold off; omega]
      exact loc
    obtain ⟨u,pre,who⟩ := origin x hx a l off (by unfold off; omega) addr write init hit
    exact .inl (unique a u write who pre.launch hit)
  exact ⟨dot,log,ready,last _ _ (.inl ⟨rfl,rfl⟩),last _ _ (.inr ⟨rfl,rfl⟩)⟩

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.row
