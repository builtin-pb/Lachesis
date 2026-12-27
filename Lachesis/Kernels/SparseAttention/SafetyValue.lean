import Kernels.SparseAttention.Secure
import Kernels.SparseAttention.SafetyWrites
import Proofs.Kit.ByLocation

/-! # Values of scalar outputs and async bulk stores -/

namespace Lachesis.SparseAttention.History
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {x : H.E}

private theorem passing {e : Env Nat Loc} {rs : List Rec} {ts : List (Option Tree.Item)}
    {m n : Nat} {q last : Tree} (path : (Tree.plan e).Path m q rs ts n last) :
    ∀ r ∈ rs, r.fails = false := by
  induction path with
  | nil => simp
  | skip h _ _ => cases h
  | @does m q r tag _ _ _ _ _ _ h _ ih =>
    rw [List.forall_mem_cons]
    refine ⟨?_,ih⟩
    cases tag with
    | none => obtain ⟨rfl,_⟩ := h; rfl
    | some u =>
      obtain ⟨_,_,_,node,good,_⟩ := h
      rw [← node.2.2.1]; exact good.1

theorem Writer.ordinary (w : H.Writer x) : H.X.Data x := by
  rcases w with ⟨_,_,_,_,_,_,_,ev,_⟩ | ⟨_,_,_,_,_,_,_,_,_,_,_,ev,_⟩
  · exact Data.write ev
  · exact Data.copy ev

theorem Writer.number (he : (k.prog d).Executes H.runs H.X)
    (w : H.Writer x) (fed : Numbers H) : ∃ n, H.X.wv x = .num n := by
  rcases w with ⟨_,_,_,_,n,_,_,ev,_⟩ | ⟨t,i,r,j,rd,v,src,dst,_,hr,head,ev,shape⟩
  · exact ⟨n,by rw [wv,acc?,ev]; rfl⟩
  · rcases shape with rfl|rfl
    · obtain ⟨u,a,b,_,read,copy,one,closed⟩ := he.store_events hr
      obtain rfl := one _ _ head
      rcases closed _ _ ev with rfl|rfl
      · cases ev.symm.trans read
      · have hr : H.X.Reads a := by rw [Reads,acc?,read]; rfl
        have rv := fed hr (Data.unit_read read).1
        rw [wv,acc?,copy]
        exact rv
    · obtain ⟨_,issued⟩ := H.issued.1 t
      obtain ⟨_,script⟩ := H.scripts t
      obtain ⟨_,_,_,_,path,_⟩ := script.walk (fun _ _ => .all he _ _) issued
      cases passing path _ (List.mem_of_getElem? hr)

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.Writer.number
