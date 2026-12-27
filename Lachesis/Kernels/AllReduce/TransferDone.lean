import Kernels.AllReduce.TransferIndex
import Kernels.AllReduce.CountPosition

/-! # Actions preceding a later observation or an exit -/

namespace Lachesis.AllReduce.History.Transfers
open Front Exec Control.NormTransfers
variable {S : Launches} {C : Calls} {H : History S C} {A : H.Control} {B : Buffers A}
    {t : S.Thread} (T : Transfers B) {j r d g p : ℕ} {x : Arr} {e a : H.E}

theorem store_at (hr : r < 8) (idx : t.1.val = AllReduce.norm j r)
    (hn : 8 ≤ t.1.val%16) (hw : x.Written) (hd : d < 2)
    (ev : H.X.ev a = .own t (t,(T.norm t hn).storeAt x) 0 (.acc ⟨heapBytes t.1.val (9+x.nth)
      (8*(2*(896*t.2.1.val+t.2.2.val)+d)) 8,.write .weak (((T.norm t hn).words x).getD d 0 % 2^64)⟩)) :
    T.Store j r x (2*(896*t.2.1.val+t.2.2.val)+d) a :=
  ⟨hr,hw,t,hn,idx,by omega,by rw [show (2*(896*t.2.1.val+t.2.2.val)+d)%2=d by omega]; exact ev⟩

theorem stored (h : T.Load t 0 d e) : ∃ a, T.Sum t d a ∧ H.X.po a e := by
  obtain ⟨_,hd,hn,he⟩ := h
  let N := T.norm t hn
  have lt : N.saveAt < N.loadAt 0 := by simp [loadAt]
  obtain ⟨a,ha⟩ := A.prior he lt (N.sum_at hd)
  exact ⟨a,⟨hd,hn,ha⟩,H.po ha he (.inl lt)⟩

include A in
theorem after_grid {k} (hn : 8 ≤ t.1.val%16)
    (exit : H.X.ev e = .own t (t,p) k .exit) : A.grid t ≤ p := by
  by_contra! h
  obtain ⟨s,hs,hit⟩ := (Record.Has.mem ((A.path t).own (A.aligned t) exit))
  exact (A.norm t hn).2.2.1 p h s hs hit

theorem done {q k} (hr : r < 8) (idx : t.1.val = AllReduce.norm j r)
    (he : H.X.ev e = .own t q k .exit) (hw : x.Written) (hd : d < 2)
    (hn : 8 ≤ t.1.val%16 := by unfold AllReduce.norm at idx; omega) :
    ∃ a, T.Store j r x (2*(896*t.2.1.val+t.2.2.val)+d) a ∧
      H.X.wv a = .num (((T.norm t hn).words x).getD d 0 % 2^64) := by
  obtain ⟨p,_,rfl,_⟩ := H.own he
  have lo := after_grid (A:=A) hn he
  have hi := (T.norm t hn).hi
  have lt : (T.norm t hn).storeAt x < p := by unfold storeAt; split <;> omega
  obtain ⟨a,ha⟩ := A.prior he lt ((T.norm t hn).store_at hw hd)
  exact ⟨a,T.store_at hr idx hn hw hd ha,by rw [wv,acc?,ha]; rfl⟩

end Lachesis.AllReduce.History.Transfers
