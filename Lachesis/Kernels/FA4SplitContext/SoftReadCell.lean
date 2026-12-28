import Kernels.FA4SplitContext.SoftOrderBook
import Kernels.FA4SplitContext.CorrSliceEvents

/-! # Cells carried by a lane's two loads and two stores -/
namespace Lachesis.FA4SplitContext.Soft.Order.Book
open Front Flow Prepare Tile Exec
open Corr.Fix (Block)
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {x u j m k : Nat} {t : S.Thread}
  {A : Book H B x u} {h : Link.Lane x u t} {r w b : H.E}

def Load (A : Book H B x u) (h : Link.Lane x u t) (j m : Nat) (r : H.E) :=
  ∃ q, H.X.ev q = .own t (t,(A.script h).pos (atBlock p f t B j + sourceIndex j (m/32)))
      0 (.issue .tcLd) ∧
    H.X.ev r = .unit q ⟨[(some 1,.cell x (t.2.2.val%128) (64*u+m))],
      .read .weak (.feed .tmem) (.num ((actual H t B).raw j m))⟩

theorem Load.at_site (s : A.Load h j m r) :
    A.At h j (sourceIndex j (m/32)) .tcLd r := by
  obtain ⟨q,iss,ev⟩ := s
  exact ⟨q,iss,by rw [obj,acc?,ev] <;> rfl,by rw [issueOf,ev]⟩

theorem load (A : Book H B x u) (h : Link.Lane x u t)
    (hj : j<size B) (hm : m<64) : ∃ r, A.Load h j m r := by
  obtain ⟨q,r,iss,ev⟩ := Corr.Fix.column_read (A.script h) (A.present t) A.units
    (loaded hj (u:=m/32) (by omega)) (d:=m%32) (by omega)
  have group := h.group
  have eq : stripe t.2.2.val (32*(m/32)) + m%32 = 64*u+m := by unfold stripe stage; omega
  change H.X.ev r = .unit q ⟨[(some 1,.cell t.2.1.val (t.2.2.val%128)
    (stripe t.2.2.val (32*(m/32)) + m%32))],
    .read .weak (.feed .tmem) (.num ((actual H t B).raw j (32*(m/32)+m%32)))⟩ at ev
  rw [eq,h.cta,Nat.div_add_mod] at ev
  exact ⟨r,q,iss,ev⟩

theorem store (A : Book H B x u) (h : Link.Lane x u t)
    (hj : j<size B) (hk : k<32) :
    ∃ w, A.Store h j k w ∧ (actual H t B).cell j k < 2^32 := by
  let P := A.script h
  have pos := written (p:=p) (f:=f) (t:=t) (D:=actual H t B) hj (u:=k/16) (by omega)
  obtain ⟨r,hr,⟨vs,len,shape⟩,_⟩ := P.visit pos
  have recAt := P.record trace_active pos hr
  have sizeEq : vs.length = (rowCells t.2.1.val t.2.2.val
      (stripe t.2.2.val (32+16*(k/16))) 16).length := by simp [rowCells,len]
  obtain ⟨_,_,rfl,_⟩ := write_cell_shape shape sizeEq
  obtain ⟨q,iss⟩ := (show H.Present t from A.present t) (k:=0) (j:=0)
    (i:=P.pos (atBlock p f t B j + storeIndex (k/16))) (by rw [ownAt,hr] <;> rfl)
  obtain ⟨w,ev,small⟩ := write_cell_event A.units hr shape sizeEq iss
    (row_location (d:=k%16) (by omega))
  have group := h.group
  have eq : stripe t.2.2.val (32+16*(k/16)) + k%16 = 64*u+(32+k) := by
    unfold stripe stage; omega
  rw [h.cta,eq] at ev
  refine ⟨w,⟨q,iss,?_⟩,?_⟩ <;> simp only [actual,recAt]
  · exact ev
  exact small

theorem Store.writes (s : A.Store h j k w) : H.X.Writes w := by
  obtain ⟨_,_,ev⟩ := s
  rw [Writes,acc?,ev] <;> rfl

theorem Store.unit (s : A.Store h j k w) :
    ∃ z, H.X.ev w = .unit z ⟨[(some 1,.cell x (t.2.2.val%128) (64*u+(32+k)))],
      .write .weak ((actual H t B).cell j k)⟩ := by
  obtain ⟨q,_,ev⟩ := s
  exact ⟨q,ev⟩

end Lachesis.FA4SplitContext.Soft.Order.Book
