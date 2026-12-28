import Kernels.FA4Backward.Main.ComputeValueRelay
import Kernels.FA4Backward.Main.ComputeValueWork
import Kernels.FA4Backward.Main.ComputeValueFactors

/-! # The two barriers between a store and its consuming multiply

The source operation is a tcSt by the lane of one score element.
The route to the paired issuer passes through that warp's elected
lane. Both halves of each packed word use exactly the same route. -/

namespace Lachesis.Backward.Main.Compute.Logged
open Front Setup Exec

set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {H : History S} {C : Logged D H}
  {t u : S.Thread} {j d i s n m : Nat} {e o w : H.E} {l : Place}

def Route (H : History S) (t : S.Thread) (n : Nat) (u : S.Thread) (m : Nat) : Prop :=
  ∃ v i j k q p a f b c g,
    H.X.ev a = .own t (t,i) 2 (.asyncWait (.tc true)) ∧
    H.X.ev f = .own t (t,j) 0 (.fence .tcBefore) ∧ n < i ∧ i < j ∧
    H.X.ev b = .own v (v,k) 0 (.fence .tcAfter) ∧
    H.X.ev c = .own v (v,q) 0 (.fence .tcBefore) ∧ k < q ∧
    H.X.ev g = .own u (u,p) 0 (.fence .tcAfter) ∧ p < m ∧
    RelayAt H f b ∧ RelayAt H c g

theorem Route.cause (route : Route H t n u m) (D : Setup S)
    {x y z : Nat} (hit : H.X.In w (some 1,.cell x y z))
    (own : H.X.ev o = .own t (t,n) 0 (.issue .tcSt)) (write : H.X.IssueEdge o w)
    {a : H.E} {op : AsyncOp} (issue : H.X.ev a = .own u (u,m) 0 (.issue op))
    (tc : op.tcgen05 = true) (read : H.X.IssueEdge a e) :
    H.X.BaseCause w e := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,wait,fence,ni,ij,inward,outward,kq,after,pm,first,last⟩ := route
  refine handed first last fence inward outward kq after issue pm tc read
    (released (kind:=true) own write wait fence ni ij) hit ?_
  rw [H.graph.space]
  simp [Launches.prog,D.ls,Vars.spaceOf]

def Other (H : History S) (t : S.Thread) (n : Nat) (u : S.Thread) (m : Nat)
    (op : AsyncOp) (l : Place) : Prop :=
  ∀ w e, Product.Work H t n .tcSt w → Product.Work H u m op e →
    H.X.Writes w → H.X.Reads e → H.X.In w l → H.X.In e l →
    ∀ f, H.X.Writes f → H.X.In f l → ¬H.X.IsInit f → f ≠ w →
      H.X.Cause f w ∨ H.X.Cause e f

theorem packed (x : Product.Issued D H j)
    (routes : ∀ p : Producer D, block p.t = block x.t+j → p.i = s → p.column/16 = i →
      Route H p.t (C.pos p (p.tensorSite d)) x.t x.n)
    (other : ∀ p : Producer D, block p.t = block x.t+j → p.i = s → p.column/16 = i →
      Other H p.t (C.pos p (p.tensorSite d)) x.t x.n x.p.x.issue
        (some 1,.cell (block p.t) (tid p.t%128) (256*d+p.column/2))) :
    C.Packed x s d i := by
  intro e read p rank turn col l o w y own write
  have issue := x.seen.issue
  have wr : H.X.Writes w := by rw [Writes,acc?,write]; rfl
  have rd : H.X.Reads e := by rw [Exec.Reads,acc?,read]; rfl
  have plain : ¬H.X.Writes e := by simp [Writes,acc?,read,Op.writes]
  have left : Touch H w l := by
    refine Touch.of_unit D write ?_ (by simp [Op.operand?]) (by simp)
    intro b hb
    exact ⟨_,_,_,List.mem_singleton.mp hb⟩
  have right : Touch H e l := by
    refine Touch.of_unit D read ?_ (by simp [Op.operand?]) ?_
    · intro b hb
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb
      obtain ⟨r,_,k,_,rfl⟩ := mem_rectangle.mp hz
      exact ⟨_,_,_,by rw [x.active.launch]⟩
    exact List.mem_map.mpr ⟨.cell (block p.t) (tid p.t%128) (256*d+p.column/2),
      cell_rectangle.mpr ⟨rank,by omega,by omega,by omega⟩,by simp [l,x.active.launch]⟩
  have wo : H.X.IssueEdge o w := ⟨by rw [obj,acc?,write]; rfl,by rw [issueOf,write]⟩
  have er : H.X.IssueEdge x.o e := ⟨by rw [obj,acc?,read]; rfl,by rw [issueOf,read]⟩
  refine left.source right wr rd plain ((routes p rank turn col).cause D left.hit own wo issue rfl er) ?_
  intro f fr hit ni ne
  exact (other p rank turn col w e ⟨o,own,wo.2⟩ ⟨x.o,issue,er.2⟩ wr rd left.hit right.hit
    f fr hit ni ne).imp_right .inl

end Lachesis.Backward.Main.Compute.Logged
#print axioms Lachesis.Backward.Main.Compute.Logged.packed
