import Kernels.AllReduce.CountBase

/-! # The values to be written from the entering controls

To identify a store in call j assume only the values of control reads in call j. Both scalar operands used from the first vector come from the recorded replies, even in a partial execution. -/

namespace Lachesis.AllReduce.History.Control
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} (A : H.Control)
    {r j k i p : Nat} {t : S.Thread} {x : H.E}

theorem prior_value {e} (hr : r < 8)
    (value : ∀ w y, A.Read r j w y → H.X.rv y = .num ((words (C.prior j)).getD w 0 % 2^32))
    (ht : (t.1.val = AllReduce.push j r ∧ i < 6) ∨ (t.1.val = AllReduce.norm j r ∧ i < 4))
    (hx : H.X.ev x = .own t (t,p) k e)
    (lt : atRead (S := S) C t i < p) :
    (A.reader t i).get (i%4) = (words (C.prior j)).getD i 0 % 2^32 := by
  have ok : (t.1.val % 16 < 8 ∧ i < 6) ∨ (8 ≤ t.1.val % 16 ∧ i < 4) := by
    unfold AllReduce.push AllReduce.norm at ht
    omega
  obtain ⟨y,hy⟩ := A.prior hx lt (A.read_at ok)
  have val := value i y ⟨t,ht,hy⟩
  have eq : (A.reader t i).told.own (i%4) = .num ((words (C.prior j)).getD i 0 % 2^32) := by
    simpa [rv,acc?,hy] using val
  unfold VectorRead.get AllReduce.reply
  rw [eq]
  exact Nat.mod_mod _ _

theorem revision (hr : r < 8) (st : A.Store r j i x)
    (value : ∀ w y, A.Read r j w y → H.X.rv y = .num ((words (C.prior j)).getD w 0 % 2^32)) :
    H.X.wv x = .num ((words (C.prior (j+1))).getD i 0 % 2^32) := by
  obtain ⟨t,ht,hc,hu,hi,ev⟩ := st
  have hn : 8 ≤ t.1.val % 16 := by unfold AllReduce.norm at ht; omega
  have call : t.1.val / 16 = j := by unfold AllReduce.norm at ht; omega
  have row := H.contract.row_at t.1
  rw [call] at row
  have lo := ((A.norm t hn).2.1 hu).1
  have read (w : Nat) (small : w < 4) :
      (A.first t).get w = (words (C.prior j)).getD w 0 % 2^32 := by
    have before : atRead (S := S) C t w < A.atStore t i := by
      rw [atRead,ite_eq_right (Nat.not_lt.mpr hn),atStore]
      split <;> omega
    have h := A.prior_value hr value (.inr ⟨ht,small⟩) ev before
    rwa [reader,ite_eq_left small,Nat.mod_eq_of_lt small] at h
  have d : (A.first t).get 0 = (C.prior j).turn := by
    have hj := (List.getElem?_eq_some_iff.mp row).1
    have ts := C.prior_turn H.contract.turns.1 hj.le
    rw [read 0 (by decide)]
    exact Nat.mod_eq_of_lt (show (C.prior j).turn < 2^32 by rw [ts]; omega)
  have q : (A.first t).get 2 = C.size := by
    rw [read 2 (by decide)]
    change (C.prior j).size % 2^32 = _
    rw [C.prior_size,Nat.mod_eq_of_lt H.contract.room.2.2]
  have rev : A.revised t ++ [0] = words (C.prior (j+1)) := by
    rw [revised,call,d,q]
    exact Norm.written H row _ _
  have len : i < (A.revised t).length := hi
  have get : (words (C.prior (j+1))).getD i 0 = (A.revised t).getD i 0 := by
    rw [← rev,List.getD_eq_getElem?_getD,List.getElem?_append_left len]
    rfl
  rw [get,wv,acc?,ev]
  rfl

end Lachesis.AllReduce.History.Control
