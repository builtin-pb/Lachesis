import Kernels.TopkMask.RangeParts
import Kernels.TopkMask.RangeGlobal
import Kernels.TopkMask.RadixSync

/-! # The final auxiliary word in a record

Above the three arrays, every access apart from the counter is a
release of zero from the first thread of the group's first CTA. -/

namespace Lachesis.TopkMask.History
open Front Exec
set_option Elab.async false
variable {S : Launches} {H : History S} {t u : S.Thread}
    {e f : H.E} {o n k m l : Nat} {op op' : Op Empty .thread}

theorem auxiliary (he : H.X.ev e = .own t (t,n) k (.acc ⟨stateWord t o,op⟩))
    (lo : 3072 ≤ o) (ne : o ≠ 3080) :
    o = 3084 ∧ t.2.1.val%3 = 0 ∧ t.2.2.val = 0 ∧ op = .write (.strong .release .gpu) 0 := by
  obtain ⟨T⟩ := H.trace t
  rcases T.state_cases he with ⟨i,⟨r⟩,use⟩|⟨i,⟨r⟩,use⟩|⟨j,pc,z,l,_,hit,own,_⟩
  · rcases use r with ⟨_,⟨a⟩⟩|⟨_,_,_,⟨a⟩⟩
    · exact ⟨(a.auxiliary ne).1,(a.auxiliary ne).2.2⟩
    · obtain ⟨hu,h⟩ := a.access.bins rfl ne
      rcases h with h|h|h <;> omega
  · obtain ⟨_,⟨a⟩⟩ := use r
    have := a.erased ne
    omega
  · obtain ⟨F⟩ := T.finish
    obtain ⟨_,_,_,hu,s,hs,eq,_⟩ := F.reset_bin hit own ne
    omega

theorem aux_atomic (hk : t.1 = u.1) (hg : t.2.1.val/3 = u.2.1.val/3)
    (he : H.X.ev e = .own t (t,n) k (.acc ⟨stateWord t o,op⟩))
    (hf : H.X.ev f = .own u (u,m) l (.acc ⟨stateWord u o,op'⟩))
    (lo : 3072 ≤ o) (ne : o ≠ 3080) : H.X.AtomicWith e f := by
  obtain ⟨_,ht,lead,rfl⟩ := auxiliary he lo ne
  obtain ⟨_,hu,lead',rfl⟩ := auxiliary hf lo ne
  obtain rfl := thread_inj t hk (by omega) (lead.trans lead'.symm)
  exact .inl (H.gpu_strong he hf rfl)

end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.auxiliary
#print axioms Lachesis.TopkMask.History.aux_atomic
