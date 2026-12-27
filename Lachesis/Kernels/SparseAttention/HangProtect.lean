import Kernels.SparseAttention.HangPoolValue
import Kernels.SparseAttention.HangFree
import Kernels.SparseAttention.SecureResource

/-! # Allocator safety in a partial or complete run -/

namespace Lachesis.SparseAttention.History
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c : Nat} {x : H.E}

theorem alloc_no_update (hi : ¬H.X.IsInit x) (hl : H.X.In x (.alloc c 1)) :
    ¬H.X.mbUpdate x := by
  obtain ⟨_,p⟩ := pool hi hl
  exact p.mode.2.2.2.2.2.2

theorem protect_alloc (he : (k.prog d).Executes H.runs H.X)
    (paths : (k.prog d).Complete H.runs → H.Paths) (c : Nat) :
    Secure H (.alloc c 1) ((k.prog d).Complete H.runs) := by
  refine .resource (by rw [he.space]; rfl) (fun _ hi hl => ?_)
    (fun _ _ hi hj hl hl' => ?_) (fun {e} hi hl => ?_) fun hd a hw hi hl last => ?_
  · obtain ⟨_,p⟩ := pool hi hl
    exact ⟨p.mode.1,p.mode.2.2.1⟩
  · obtain ⟨_,p⟩ := pool hi hl
    obtain ⟨_,q⟩ := pool hj hl'
    exact .inr ⟨p.mode.2.2.1,q.mode.2.2.1,fun l => by
      rw [Exec.In,Exec.In,p.mode.2.2.2.1,q.mode.2.2.2.1]⟩
  · obtain ⟨_,p⟩ := pool hi hl
    exact p.value.1
  · obtain ⟨t,i,rfl,_,r,_,hr,_⟩ := alloc hl hi
    obtain ⟨n,p⟩ := pool hi hl
    obtain ⟨y,q⟩ := returned_all (t := t) he hd (paths hd) (by intro no; simp [no] at hr)
    have bound : n ≤ 2 := by cases p <;> decide
    rcases bound.eq_or_lt with rfl|lt
    · rw [p.value.2]; rfl
    · exact (last y (H.ok.co_of_cause hw q.mode.2.1
        ⟨_,hl,by simp [Exec.In,q.mode.2.2.2.1]⟩ (p.ne q lt) (p.forward q lt))).elim

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.protect_alloc
