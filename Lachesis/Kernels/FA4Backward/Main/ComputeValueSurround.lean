import Kernels.FA4Backward.Main.ComputeValuePut
import Kernels.FA4Backward.Main.ComputeValueEndpoints

/-! # A data route excludes every other writer

Only writers strictly after the producing ordinal and no later than
the read need to be ruled out by the arithmetic of the schedule. -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Script Exec Issuer

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {b : Nat → Nat} {log : List Record}
  {i j x d r c k n g z : Nat} {a e w f : H.E} {op : AsyncOp} {l : Place}
  {p : Product t} {slot : Option Nat}

theorem surround (path : Load.Evidence D H pos) (root : Pairing D t c)
    (src : Item D H pos t c r d w i) (dst : Item D H pos t c r d e j)
    (wr : H.X.Writes w) (rd : H.X.Reads e)
    (fr : H.X.Writes f) (hit : H.X.In f (some 1,.cell c r d))
    (ni : ¬H.X.IsInit f) (ne : f ≠ w)
    (gap : ∀ n, Item D H pos t c r d f n → i < n → n ≤ j → False) :
    H.X.Cause f w ∨ H.X.Cause e f := by
  have all := census (D:=D) (H:=H) (pos:=pos) (fun _ ht => path.emb ht)
  have visit : Visit H f (some 1,.cell c r d) := ⟨ni,.inr fr,hit⟩
  have other : e ≠ f := by rintro rfl; exact dst.payload.2.2 rd fr
  rcases all.only ⟨_,_,_,rfl⟩ visit with grant|pay|free
  · exact .inl (all.initial path ⟨src.touch.ordinary,.inr wr,src.touch.hit⟩ grant hit ne)
  · obtain ⟨n,y⟩ := all.item root visit pay
    have left := encounter path root y src fr
    rcases lt_trichotomy n i with lt|eq|gt
    · exact .inl (y.touch.cause src.touch ne (left.left lt))
    · subst n
      exact (ne (left.same src.payload wr)).elim
    have late : j < n := lt_of_not_ge (gap n y gt)
    exact .inr (dst.touch.cause y.touch other ((encounter path root y dst fr).right late))
  exact .inr (all.last path ⟨dst.touch.ordinary,.inl rd,dst.touch.hit⟩ free hit other)

theorem direct (path : Load.Evidence D H pos) (root : Pairing D t c)
    (src : Item D H pos t c r d w i) (dst : Item D H pos t c r d e i)
    (wr : H.X.Writes w) (rd : H.X.Reads e)
    (fr : H.X.Writes f) (hit : H.X.In f (some 1,.cell c r d))
    (ni : ¬H.X.IsInit f) (ne : f ≠ w) :
    H.X.Cause f w ∨ H.X.Cause e f :=
  surround path root src dst wr rd fr hit ni ne fun _ _ gt le => gt.not_ge le

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.surround
#print axioms Lachesis.Backward.Main.Tensor.direct
