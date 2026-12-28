import Kernels.FA4Backward.Main.ComputeValueTouch
import Kernels.FA4Backward.Main.ComputeValueName

/-! # The two issues of each multiplication

A cell identifies the unit among the two issued at the same
position. It has just one writer there. The accumulator read of
that cell is a peer of the write in the very same unit. -/

namespace Lachesis.Backward.Main.Product
open Front Setup Exec

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {p : Product t} {u : Told} {v : Pick} {j n : Nat} {o e f w : H.E} {l : Place}

def Work (H : History S) (t : S.Thread) (n : Nat) (a : AsyncOp) (e : H.E) : Prop :=
  ∃ i, H.X.ev i = .own t (t,n) 0 (.issue a) ∧ H.X.issueOf e = some i

theorem write_hits {x : Mma} {z : Nat} (hit : H.X.In w l)
    (ev : H.X.ev w = .unit o ⟨outFp t j x,.write .weak z⟩) :
    l ∈ outFp t j x := by
  rwa [In,fp_unit ev,out_map] at hit

private theorem one_rank {x : Mma} {k : Nat} (a : l ∈ outFp t j x) (b : l ∈ outFp t k x) :
    j = k := by
  obtain ⟨_,_,_,rfl⟩ := out_cell a
  obtain ⟨_,_,_,eq⟩ := out_cell b
  exact Nat.add_left_cancel (Loc.cell.inj (Prod.mk.inj eq).2).1

theorem Work.unique (hr : (H.runs t)[n]? = some (p.record u v))
    (a : Work H t n p.x.issue w) (b : Work H t n p.x.issue f)
    (wr : H.X.Writes w) (fr : H.X.Writes f)
    (wa : H.X.In w l) (fa : H.X.In f l) : f = w := by
  obtain ⟨_,inj,_,named,_⟩ := H.graph
  obtain ⟨s,own,iss⟩ := a
  obtain ⟨r,other,unit⟩ := b
  obtain ⟨j,_,_,_,atW,ev⟩ := write_name named hr own iss wr
  obtain ⟨k,_,_,_,atF,fe⟩ := write_name named hr other unit fr
  obtain rfl := one_rank (write_hits wa ev) (write_hits fa fe)
  exact inj (atF.trans atW.symm)

theorem Work.write (h : Active D t) (hr : (H.runs t)[n]? = some (p.record u v))
    (a : Work H t n p.x.issue w) (wr : H.X.Writes w) (hit : H.X.In w l) :
    Touch H w l ∧ H.X.operand? w = none ∧ ∃ j, l ∈ outFp t j p.x := by
  obtain ⟨_,_,_,named,_⟩ := H.graph
  obtain ⟨s,own,iss⟩ := a
  obtain ⟨j,_,_,_,_,ev⟩ := write_name named hr own iss wr
  have hw := write_hits hit ev
  exact ⟨Touch.output h ev (by simp [Op.operand?]) hw,
    by rw [Exec.operand?,acc?,ev]; rfl,j,hw⟩

private theorem accumulator {fp op k} (m : (fp,op) ∈ p.inputs k)
    (clean : p.Clean) (cell : l ∈ outFp t j p.x)
    (hit : H.X.In e l)
    {z : Val} (ev : H.X.ev e = .unit o ⟨fp,.read .weak (.feed op) z⟩) :
    fp = outFp t k p.x ∧ op = .acc := by
  obtain ⟨r,c,_,loc⟩ := out_cell cell
  have mem : l ∈ fp := by
    rw [In,fp_unit ev,loc] at hit
    rw [loc]
    have sep : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone
        (some t.1.val,.cell (block t+j) r c) := inferInstance
    exact sep.mem.mp hit
  obtain rfl := clean j k l cell fp op m mem
  simp only [inputs,List.mem_cons] at m
  rcases m with m|m|m|m
  · have bad := (Prod.mk.inj m).2
    split at bad <;> cases bad
  · cases (Prod.mk.inj m).2
  · cases (Prod.mk.inj m).2
  split at m
  · exact ⟨(Prod.mk.inj (List.mem_singleton.mp m)).1,rfl⟩
  simp at m

theorem Work.read (h : Active D t) (hr : (H.runs t)[n]? = some (p.record u v))
    (a : Work H t n p.x.issue e) (rd : H.X.Reads e) (hit : H.X.In e l)
    (clean : p.Clean) (cell : l ∈ outFp t j p.x) :
    Touch H e l ∧ H.X.operand? e = some .acc ∧ ¬H.X.Writes e ∧
    ∀ f, H.X.Writes f → H.X.In f l → Work H t n p.x.issue f → H.X.SameUnit e f := by
  obtain ⟨_,inj,_,named,_⟩ := H.graph
  obtain ⟨s,own,iss⟩ := a
  obtain ⟨k,_,fp,op,z,atE,m,ev⟩ := read_name named hr own iss rd
  obtain ⟨rfl,rfl⟩ := accumulator m clean cell hit ev
  have here : l ∈ outFp t k p.x := by rwa [In,fp_unit ev,out_map] at hit
  refine ⟨Touch.output h ev (by simp [Op.operand?]) here,
    by rw [Exec.operand?,acc?,ev]; rfl,by simp [Writes,acc?,ev,Op.writes],?_⟩
  rintro f fr fh ⟨r,other,unit⟩
  obtain ⟨i,_,_,atF,_,fe⟩ := write_name named hr other unit fr
  obtain rfl := one_rank here (write_hits fh fe)
  obtain rfl := inj (atF.trans atE.symm)
  exact ⟨_,iss,unit⟩

end Lachesis.Backward.Main.Product
#print axioms Lachesis.Backward.Main.Product.Work.read
#print axioms Lachesis.Backward.Main.Product.Work.unique
