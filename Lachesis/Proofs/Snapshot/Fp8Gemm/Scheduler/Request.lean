import Proofs.Snapshot.Fp8Gemm.Scheduler.Locations

/-! # The request and the two trailing credit waits -/
namespace Lachesis.Gemm.Scheduler
open Project Flow Front

variable {e : Env Nat Loc} {rs : List (StepOut Loc)} {x : Trace e rs}
  {p l n m : Nat} {v : Nat → Nat}

structure Sends (x : Trace e rs) (l b m : Nat) : Prop where
  wait : x.Says (b+6) (.wait .acquire .cta (localAt 304 m) (phase m))
  done : x.Says (b+10) (arrive (localAt 320 m) 0)
  reuse : x.Says (b+15) (.wait .relaxed .cluster (localAt 224 m) (credit m))
  fence : x.Says (b+16) (.fence (.restricted (.sharedCluster true)))
  arm : l < 4 → x.Says (b+21) (arrive (base l (word 208 m)) 16)
  release : l = 0 → x.Says (b+23) (.fence (.thread .release .cta))
  issue : l = 0 → x.Says (b+26) (.cancel (base 0 (payload m)) (localAt 208 m) true)

theorem leads {l : Nat} (h : (duty l).leads) : l = 0 := by
  unfold duty at h
  split_ifs at h <;> first | assumption | contradiction

theorem Schedule.sends (s : Schedule x p l n v) (hm : m ≤ n) : Sends x l (pos p l m) m := by
  constructor
  all_goals
    intro arg
    apply (s.visits m hm).says
    unfold round duty
    split_ifs <;> first | omega | cases (v m).testBit 64 <;> rfl

theorem Schedule.drain (s : Schedule x p l n v) :
    x.Says (pos p l (n+1)+5) (.wait .acquire .cta (localAt 224 (n+1)) (credit (n+1))) ∧
    x.Says (pos p l (n+1)+14) (.wait .acquire .cta (localAt 224 (n+2)) (credit (n+2))) :=
  ⟨s.last.says (i := 5) rfl,s.last.says (i := 14) rfl⟩

end Lachesis.Gemm.Scheduler
