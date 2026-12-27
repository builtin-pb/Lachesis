import Kernels.SparseAttention.Code
import Kernels.SparseAttention.Secure

/-! # Race-free ordinary shared data

Shared memory starts with leftover bytes. They are not objects, and
the source check for local or Tensor Memory does not apply here. -/

namespace Lachesis.SparseAttention.Memory
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c z : Nat} {done : Prop}

structure Payload (H : History k d) (c : Nat) (x : H.E) : Prop where
  data : H.X.Data x
  origin : H.X.originCta x = c
  ordinary : H.X.Writes x → (H.X.wv x).obj = false
  free : Numbers H → H.X.Writes x → (H.X.wv x).owed = false

theorem sharedSecure (race : ¬H.X.RaceAt (sm c z))
    (classify : ∀ {x}, ¬H.X.IsInit x → H.X.IsMemOp x → H.X.In x (sm c z) → Payload H c x) :
    Secure H (sm c z) done := by
  have ordinary {w : H.E} (hw : H.X.Writes w) (hit : H.X.In w (sm c z)) :
      (H.X.wv w).obj = false := by
    by_cases init : H.X.IsInit w
    · obtain ⟨l,v,he⟩ := init
      obtain rfl : sm c z = l := by simpa [Exec.In,Exec.fp,he] using hit
      obtain ⟨_,hx⟩ := H.initial (sm c z)
      rw [wv,H.graph.init_unique he hx,hx]
      rfl
    exact (classify init (.inr hw) hit).ordinary hw
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro a b _ hw hm hi hj ha hb hu
    by_contra! bad
    exact race ⟨a,b,hw,hm,hi,hj,ha,hb,hu,bad⟩
  · intro r w _ edge
    obtain ⟨hw,_,hl,_⟩ := H.ok.wf.rf_wf _ _ _ edge
    have hs : H.X.space (sm c z) = .shared := by rw [H.graph.space]; rfl
    exact ⟨ordinary hw hl,by simp [hs]⟩
  · intro num e hi hm hl op hop
    obtain ⟨ho,_,hd⟩ := (classify hi hm hl).data
    exact hd op hop (fun hr => num hr ho)
  · intro a b co _ obj _ _ hl _
    exact Bool.false_ne_true ((ordinary (H.ok.wf.co_wf _ _ co).1 hl).symm.trans obj)
  · intro _ e hi hm hl hs
    exact ((classify hi hm hl).data.2.1 hs).elim
  · intro _ e remote
    have hi := remote.not_init
    obtain ⟨hm,hl,_,ne⟩ := remote
    obtain ⟨_,_,_,_,_,_,_,_,home,_⟩ := H.graph
    exact (ne (by rw [home]; exact (classify hi hm hl).origin)).elim
  · intro num _ e wr hi hl _
    exact (classify hi (.inr wr) hl).free num wr

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.sharedSecure
