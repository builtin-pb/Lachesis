import Kernels.AllReduce.TransferRows
import Kernels.AllReduce.AssembleShape

/-! # The operands and results of an exited norm thread -/

namespace Lachesis.AllReduce.History.Transfers
open Front Exec Control.NormTransfers
variable {S : Launches} {C : Calls} {H : History S C} {A : H.Control} {B : Buffers A}
    {t : S.Thread} (T : Transfers B) {j r k d : ℕ} {q : S.Thread × ℕ} {e : H.E}

theorem receive (slots : H.Slots) (hn : 8 ≤ t.1.val%16)
    (idx : t.1.val = AllReduce.norm j r) (exit : H.X.ev e = .own t q k .exit)
    (rows : Norm.Rows (T.norm t hn).f (T.norm t hn).g (T.norm t hn).P)
    (early : ∀ k<163, (T.norm t hn).R k = (T.norm t hn).P k)
    (weight : ∀ l<4, (T.norm t hn).R (325+l) = (T.norm t hn).w.get l)
    (last : ∀ d<4, slots.LastRead j r (C.sumSlot j t.2.1.val t.2.2.val + 4*d) ((T.norm t hn).V d)) :
    Receive slots T.dynamic j t.2.1.val r t.2.2.val t (T.norm t hn).R := by
  let N := T.norm t hn
  obtain ⟨p,_,rfl,_⟩ := H.own exit
  have lo := after_grid (A:=A) hn exit
  have hi := N.hi
  refine ⟨idx,rfl,rfl,?_,?_⟩
  · intro d hd
    obtain ⟨a,ha⟩ := A.prior exit (show N.saveAt < p by omega) (N.sum_at hd)
    exact ⟨_,a,last d hd,⟨hd,hn,ha⟩,by rw [wv,acc?,ha]; rfl⟩
  intro g hg d hd
  have lt : N.loadAt g < p := by unfold loadAt; split_ifs <;> omega
  obtain ⟨a,ha⟩ := A.prior exit lt (N.load_at hg hd)
  have operand : N.R ((if g=0 then 96 else if g=1 then 100 else 325)+d) = (N.reader g).get d := by
    interval_cases g
    · exact (early (96+d) (by omega)).trans (rows.sum _ hd)
    · exact (early (100+d) (by omega)).trans (rows.residual _ hd)
    · exact weight d hd
  refine ⟨a,⟨hg,hd,hn,ha⟩,?_⟩
  rw [operand,rv,acc?,ha]
  exact Val.loads _ _ _

theorem prenormed (hr : r < 8) (hn : 8 ≤ t.1.val%16)
    (idx : t.1.val = AllReduce.norm j r) (exit : H.X.ev e = .own t q k .exit)
    (early : ∀ k<163, (T.norm t hn).R k = (T.norm t hn).P k) (hd : d < 2) :
    ∃ a, T.dynamic.tensors.store j r .prenormed (2*(896*t.2.1.val+t.2.2.val)+d) a ∧
      H.X.wv a = .num ((T.norm t hn).R (if d=0 then 139 else 136) % 2^64) := by
  obtain ⟨a,store,val⟩ := T.done hr idx exit (x:=.prenormed) (.inr rfl) hd hn
  refine ⟨a,store,?_⟩
  rw [early _ (by split <;> decide)]
  interval_cases d <;> exact val

theorem output (hr : r < 8) (hn : 8 ≤ t.1.val%16)
    (idx : t.1.val = AllReduce.norm j r) (exit : H.X.ev e = .own t q k .exit) (hd : d < 2) :
    ∃ a, T.dynamic.tensors.store j r .output (2*(896*t.2.1.val+t.2.2.val)+d) a ∧
      H.X.wv a = .num ((T.norm t hn).R (if d=0 then 388 else 385) % 2^64) := by
  obtain ⟨a,store,val⟩ := T.done hr idx exit (x:=.output) (.inl rfl) hd hn
  refine ⟨a,store,?_⟩
  interval_cases d <;> exact val

end Lachesis.AllReduce.History.Transfers
