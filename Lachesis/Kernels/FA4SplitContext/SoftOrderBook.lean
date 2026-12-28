import Kernels.FA4SplitContext.SoftOrderContract
import Kernels.FA4SplitContext.MatrixLifetime

/-! # The completed row scripts for a single CTA

Use one increasing map from script positions to records for each lane,
also when identifying competing writes. -/
namespace Lachesis.FA4SplitContext.Soft.Order
open Front Flow Prepare Tile Exec
open Corr.Fix (Block)
open Dispatch (Record Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {x u : Nat} {t : S.Thread}

structure Book (H : History c S p f a) (B : Block c) (x u : Nat) where
  frame : Frame H
  units : H.Units
  present : ∀ t, H.Present t
  law : (Feed.plan H x u).Rules H.X
  small : u<2
  alive : Matrix.Tensor.Lifetime H
  run : ∀ t : S.Thread, t.1.val=1 → t.2.1.val=x → t.2.2.val<256 →
    Along 0 (trace p f t B (actual H t B)) (H.runs t)

namespace Book
variable (A : Book H B x u) {j i k m : Nat} {w e : H.E}

include A in
theorem bound (h : Link.Lane x u t) : t.2.2.val<256 := by
  have := h.group
  have := A.small
  omega

def script (h : Link.Lane x u t) :=
  A.run t h.launch h.cta (A.bound h)

def At (h : Link.Lane x u t) (j off : Nat) (op : AsyncOp) (e : H.E) :=
  ∃ q, H.X.ev q = .own t (t,(A.script h).pos (atBlock p f t B j + off)) 0 (.issue op) ∧
    H.X.IssueEdge q e

def Store (h : Link.Lane x u t) (j k : Nat) (w : H.E) :=
  ∃ q, H.X.ev q = .own t (t,(A.script h).pos (atBlock p f t B j + storeIndex (k/16))) 0
      (.issue .tcSt) ∧
    H.X.ev w = .unit q ⟨[(some 1,.cell x (t.2.2.val%128) (64*u+(32+k)))],
      .write .weak ((actual H t B).cell j k)⟩

theorem Store.at_site {A : Book H B x u} {h : Link.Lane x u t} (s : A.Store h j k w) :
    A.At h j (storeIndex (k/16)) .tcSt w := by
  obtain ⟨q,iss,ev⟩ := s
  exact ⟨q,iss,by rw [obj,acc?,ev] <;> rfl,by rw [issueOf,ev]⟩

end Book
end Lachesis.FA4SplitContext.Soft.Order
