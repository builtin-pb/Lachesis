import Kernels.SparseAttention.BankOwes

/-! # One issuing lane for each pipeline seat -/

namespace Lachesis.SparseAttention.Progress
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t u : Thread k}
    {m n o p s : Nat} {z y : Job}

def author (o s : Nat) (t : Thread k) : Prop :=
  if o < 229488 then Issuer t
  else if o < 229536 then
    if s = 0 then Issuer t else Gatherer t ∧ wp t = 4+(s-1)/16
  else if o = 229536 then t.2.val = 320+s
  else if o < 229568 then t.2.val = s
  else if o < 229576 then Gatherer t ∧ wp t = 4+s
  else if o < 229600 then t.2.val = 288+s
  else t.2.val = s

theorem author.unique (a : author o s t) (b : author o s u) (hc : t.1 = u.1) : t = u := by
  unfold author at a b
  split_ifs at a b
  all_goals first
    | exact History.same_elected hc (a.1.trans b.1.symm) a.2 b.2
    | exact History.same_elected hc (a.2.trans b.2.symm) a.1.2.2 b.1.2.2
    | exact Prod.ext hc (Fin.ext (a.trans b.symm))

theorem Pulse.author_of (h : Pulse t z (give n o p s)) (cell : Bank.Cell o) :
    author o s t := by
  have lo : o < 229624 := cell.2
  cases h with
  | ack | issue | announce => omega
  | maskFull hw hl _ =>
    unfold author wp ln at *
    split_ifs <;> omega
  | @box j h v hw hj hh hv =>
    have he := hw.1
    have hg := hw.2.1
    have hv' : v < 16 := by split at hv <;> omega
    unfold author
    rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_right (by omega)]
    exact ⟨hw,by omega⟩
  | finish hw =>
    have := hw.1
    exact ⟨hw,by omega⟩
  | rotaryFull hw _ =>
    unfold wp at hw
    exact (show t.2.val = 320+(t.2.val-320) by omega)
  | _ =>
    unfold author
    split_ifs <;> first | assumption | rfl | omega

end Lachesis.SparseAttention.Progress
