import Kernels.TopkMask.RangeOverlap
import Kernels.TopkMask.Cells
import Kernels.TopkMask.LaneCause

/-! # Applying block order to data words -/

namespace Lachesis.TopkMask.History
open Front Exec
variable {S : Launches} {H : History S} {e f : H.E} {t u : S.Thread}
  {i j k l o : Nat} {op op' : Op Empty .thread}

theorem data_basic {ls : List (Option Nat × Loc)} {b : Option Nat × Loc}
    (he : H.X.ev e = .own t (t,i) k (.acc ⟨ls,op⟩))
    (hl : H.X.In e b) (hs : H.X.space b ≠ .res) :
    H.X.tcgen05 e = false ∧ H.X.proxy e = .generic := by
  obtain ⟨z,_,shape,_,own⟩ := H.shape he
  rcases shape own with ⟨_,a,_⟩|⟨_,_,hm⟩
  · change Scalar op at a
    cases a <;> simp [tcgen05,proxy,he]
  · exact (hs (hm.space H he own hl)).elim

theorem shared_basic (he : H.X.ev e = .own t (t,i) k (.acc ⟨Lane.sharedWord t o,op⟩)) :
    H.X.tcgen05 e = false ∧ H.X.proxy e = .generic := by
  let b : Option Nat × Loc := (some t.1.val, .byte smem (some (t.2.1.val,none)) (o+0))
  have hl : H.X.In e b := by rw [In,shared_fp he]; exact List.mem_cons_self
  exact data_basic he hl (by unfold b; rw [H.shared_space]; decide)

theorem shared_order (he : H.X.ev e = .own t (t,i) k (.acc ⟨Lane.sharedWord t o,op⟩))
    (hf : H.X.ev f = .own u (u,j) l (.acc ⟨Lane.sharedWord u o,op'⟩))
    (hk : t.1 = u.1) (hc : t.2.1.val = u.2.1.val)
    (lt : H.barIndex t i < H.barIndex u j) (no : ¬H.barAt t i) : H.X.Cause e f := by
  obtain ⟨te,pe⟩ := shared_basic he
  obtain ⟨tf,pf⟩ := shared_basic hf
  refine H.bar_cause he hf hk hc lt no te tf pe pf ?_
  rw [address,address,he,hf]
  simp only [Ev.fp,Lane.sharedWord,hk,hc]

end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.shared_order
