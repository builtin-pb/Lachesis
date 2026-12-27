import Kernels.AllReduce.Assemble
import Kernels.AllReduce.ResultLinked
import Kernels.AllReduce.TransferNorm
import Kernels.AllReduce.Slot.Results

/-! # One finished row from the sixteen launches of a call -/

namespace Lachesis.AllReduce.History.Buffers
open Front
variable {S : Launches} {C : Calls} {H : History S C} {A : H.Control} (B : Buffers A)
    (full : S.prog.Executes H.runs H.X)
    (complete : ∀ t : S.Thread, ∃ q k e, H.X.ev e = .own t q k .exit)
    (N : NormPlans A.path)
    (first : ∀ t hn, (N t hn).first = A.first t)
    (grid : ∀ t hn, A.grid t = Norm.gridAt t.2.2.val (N t hn).saveAt)
    (values : ∀ t hn, (B.norm t hn).V = (N t hn).V)
    (linked : N.Linked)

include B full complete N first grid values linked

private theorem normalize {j n row r : ℕ} (size : C.rows[j]? = some n) (hx : row<n) (hr : r<8) :
    ∃ U, Normalize B.slots (B.transfers full N first grid).dynamic j row r U := by
  let T := B.transfers full N first grid
  have thread (i : ℕ) (hi : i<896) : ∃ R, ∃ (t : S.Thread) (hn : 8 ≤ t.1.val%16),
      t.1.val = AllReduce.norm j r ∧ t.2.1.val = row ∧ t.2.2.val = i ∧ R = (N t hn).R := by
    obtain ⟨t,⟨launch,bx,ln⟩,_⟩ := H.contract.norm_thread size hr hx hi
    have hn : 8 ≤ t.1.val%16 := by unfold AllReduce.norm at launch; omega
    exact ⟨_,t,hn,launch,bx,ln,rfl⟩
  choose! U regs using thread
  obtain ⟨firstPass,secondPass,shared⟩ := linked j n row r size hx hr U regs
  refine ⟨U,?_,?_,firstPass,secondPass,shared,?_,?_⟩
  · intro i hi
    obtain ⟨t,hn,launch,bx,ln,R⟩ := regs i hi
    obtain ⟨_,_,_,exit⟩ := complete t
    rw [R,←bx,←ln]
    refine ⟨t,T.receive B.slots hn launch exit (N t hn).rows (N t hn).early (N t hn).weight ?_⟩
    intro d hd
    have last := B.received hn exit hd
    unfold AllReduce.norm at launch
    rw [show t.1.val/16=j by omega,show t.1.val%8=r by omega,values t hn] at last
    exact last
  · intro i hi
    obtain ⟨t,hn,_,_,_,R⟩ := regs i hi
    rw [R]; exact (N t hn).data
  · intro i hi d hd
    obtain ⟨t,hn,launch,bx,ln,R⟩ := regs i hi
    obtain ⟨_,_,_,exit⟩ := complete t
    rw [R,←bx,←ln]
    exact T.prenormed hr hn launch exit (N t hn).early hd
  · intro i hi d hd
    obtain ⟨t,hn,launch,bx,ln,R⟩ := regs i hi
    obtain ⟨_,_,_,exit⟩ := complete t
    rw [R,←bx,←ln]
    exact T.output hr hn launch exit hd

theorem row_result (j n : ℕ) (size : C.rows[j]? = some n) (row : ℕ) (hx : row<n) :
    Row S C H.X j row ∧ ∀ r < 8, Close S C H.X j r row :=
  H.assemble size hx (B.unicasts complete size hx) (B.reduced complete size hx)
    (fun _ hr => B.normalize full complete N first grid values linked size hx hr)

end Lachesis.AllReduce.History.Buffers
#print axioms Lachesis.AllReduce.History.Buffers.row_result
