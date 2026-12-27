import Kernels.AllReduce.Exist.CountStep
import Kernels.AllReduce.Exist.Host
import Proofs.Exist.Launches

/-! # The barrier counts agree with and without a multicast address

All waits other than barrier 1 use the immediate zero count. Adding
the multicast address leaves those operands and ntid.x untouched.
-/

namespace Lachesis.AllReduce.Contract
open Front Lachesis.AllReduce.Count

variable {S : Launches} {C : Calls} (hc : Contract C S [text.program,normText.program])
    (k : Fin S.launches.length)

set_option maxRecDepth 100000 in
private theorem push_lines : text.program.body.all (checks false) := by decide +kernel

set_option maxRecDepth 100000 in
private theorem norm_lines : normText.program.body.all (checks true) := by decide +kernel

include hc

private theorem ready :
    ∃ d, ∀ t : Fin S.launches[k].ℓ.nctas × Fin S.launches[k].ℓ.nthreads,
      Ready d ((S.launches[k].ℓ.prog S.launches[k].d).env t) := by
  rcases Nat.lt_or_ge (k.val%16) 8 with hp|hn
  · refine ⟨false,fun _ => ⟨?_,nofun⟩⟩
    change S.launches[k].d.body.all (checks false)
    rw [(hc.pushing k hp).1]
    exact push_lines
  obtain ⟨eq,_,_,block,_⟩ := hc.norming k hn
  refine ⟨true,fun t => ⟨?_,fun _ => ?_⟩⟩
  · change S.launches[k].d.body.all (checks true)
    rw [eq]
    exact norm_lines
  apply Count.initial
  · change S.launches[k].d.sregs[1]?.map (S.launches[k].ℓ.sreg S.launches[k].d t) = _
    rw [eq]
    exact congrArg some (congrArg Prod.fst block)
  · intro r hr
    change S.launches[k].d.sregs[r]?.map (S.launches[k].ℓ.sreg S.launches[k].d t) = _
    rw [eq,List.getElem?_eq_none (show normText.program.sregs.length ≤ r from
      Nat.le_trans (by decide : normText.program.sregs.length ≤ 14) hr)]
    rfl

private theorem standalone :
    Exist.Counts (S.launches[k].ℓ.prog S.launches[k].d) ∧
      Exist.Syncs (S.launches[k].ℓ.prog S.launches[k].d) := by
  obtain ⟨d,ok⟩ := hc.ready k
  exact Count.uniform fun t u _ => ⟨d,ok t,ok u⟩

theorem counts_one : Exist.Counts (S.launches[k].ℓ.prog S.launches[k].d) := (hc.standalone k).1

theorem syncs_one : Exist.Syncs (S.launches[k].ℓ.prog S.launches[k].d) := (hc.standalone k).2

theorem counts : Exist.Counts (Launches.own S.launches[k]) := by
  obtain ⟨d,ok⟩ := hc.ready k
  exact (Count.uniform (P:=Launches.own S.launches[k]) fun t u _ => ⟨d,ok t,ok u⟩).1

end Lachesis.AllReduce.Contract
#print axioms Lachesis.AllReduce.Contract.counts_one
#print axioms Lachesis.AllReduce.Contract.counts
