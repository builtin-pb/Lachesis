import Kernels.MoeDispatch.Combine.Plan

/-! # Maximum combine path

Each output vector adds at most eight input vectors. A thread issues
at most four iterations even when every destination contributes.
-/

namespace Lachesis.Dispatch.Combine
open Front

private theorem check_cap {S : Launches} (t : S.Thread) : checkStep (S:=S) t ≤ 52 := by
  unfold checkStep checkAt acquireAt pollStart entry
  split_ifs <;> omega

private theorem rows_cap {S : Launches} (t : S.Thread) (a : Routes) :
    rowsStep (S:=S) t a ≤ 101 := by
  have start := check_cap (S:=S) t
  unfold rowsStep mergeAt endWarp publishStart countStart countDone afterIndex
  split_ifs <;> omega

private theorem fold_cap {n : Nat} (u i : Nat) (size : n ≤ 8) :
    finish u n i ≤ i+1080 := by
  have rounds : trips u ≤ 4 := by unfold trips; omega
  have per : cost n ≤ 258 := by
    unfold cost Short.delay Long.delay
    split_ifs <;> omega
  have loop := Nat.mul_le_mul per rounds
  unfold finish startLoop
  split <;> omega

theorem Plan.end_bound {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {allow : Record → Prop} {P : H.Prefix t allow} {a : Routes} (p : Plan P a) :
    endStep (S:=S) t C a ≤ 1185 := by
  unfold endStep
  split
  · have upper := rows_cap (S:=S) t a
    have fold := fold_cap t.2.2.val (rowsStep (S:=S) t a+1) (Routes.compact_valid p.valid).size
    omega
  have upper := check_cap (S:=S) t
  omega

end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.Plan.end_bound
