import Proofs.Snapshot.Fp8Gemm.Traffic.Placement
import Proofs.Snapshot.Fp8Gemm.Traffic.Values
import Proofs.Snapshot.Shared.Project.Predicated

/-!
# The predicated remote credit

The low four lanes address the four destination ranks, one each.
For the other lanes there is no valid rank with that lane number. The
two predicates coincide, so these lanes never use the result.
-/

namespace Lachesis.Gemm.Traffic

open Project Flow Front

set_option maxRecDepth 64000
set_option maxHeartbeats 750000

theorem across : Interval.check ⟨747,747,[631,630]⟩ program.body := by by_reduction
theorem armMap : program.body[746]? =
    some (some (630,true),.mapa 631 (.reg 628) (.reg 132)) := by by_reduction
theorem armSite : program.body[747]? = some (some (630,true),
    .arrive (.strong (.relaxed,.relaxed) .cluster) .cluster 632 (.disp 631 32 0) (.imm 1) (.reg 629)) := by
  by_reduction

def armLane : List Nat → Bool
  | [t,g,r] => r == t%32 && ((g != 0) == decide (r < 4))
  | _ => false

theorem arms : Slice.test cap [.var 1,table.form 630,table.form 132] armLane = true := by by_reduction

def armSlot : List Nat → Bool
  | [r,a] => slots r 208 2 8 a
  | _ => false

theorem arming : Slice.test cap [.var 0,table.form 628] armSlot = true := by by_reduction

variable {ℓ : KLaunch} {a b c u j : Nat} {t : Fin ℓ.nthreads} {rs : List (StepOut Loc)}
  (h : Host ℓ program a b c) (x : Trace (ℓ.env program u t) rs)
  (start : x.st 0 = (ℓ.env program u t).start)

include h start

local notation "e" => ℓ.env program u t

private theorem map_inputs (le : j ≤ rs.length) (pc : (x.st j).pc = 746)
    (active : Guard.eval e (x.st j) (some (630,true)) = some true) :
    t.val%32 < 4 ∧ (x.st j).regs 132 = some (t.val%32) ∧
      ∃ i < 2, (x.st j).regs 628 = some (base (ℓ.clusters.rank u) (208+8*i)) := by
  have line : program.body[(x.st j).pc]? = some (some (630,true),.mapa 631 (.reg 628) (.reg 132)) := by
    rw [pc]; exact armMap
  obtain ⟨ρ,b,hr,ht,vs⟩ := observed h x start le line
  have hg : (x.st j).regs 630 = some ((table.form 630).eval ρ) :=
    value vs (.reg 630) (by simp [inspect])
  have ha : (x.st j).regs 628 = some ((table.form 628).eval ρ) :=
    value vs (.reg 628) (by simp [inspect])
  have hj : (x.st j).regs 132 = some ((table.form 132).eval ρ) :=
    value vs (.reg 132) (by simp [inspect])
  have right := Slice.test.holds arms b
  have chosen := Slice.test.holds arming b
  simp only [List.map_cons,List.map_nil,Term.eval,hr,armSlot,in_slots] at chosen
  have onBit : ((table.form 630).eval ρ != 0) = true := by
    simpa [Guard.eval,TState.val,hg] using active
  simp only [List.map_cons,List.map_nil,Term.eval,ht,armLane,Bool.and_eq_true,beq_iff_eq,
    onBit,Bool.true_eq,decide_eq_true_eq] at right
  obtain ⟨i,hi,eq⟩ := chosen
  exact ⟨right.1 ▸ right.2,right.1 ▸ hj,i,hi,eq ▸ ha⟩

theorem armed (le : j ≤ rs.length) (pc : (x.st j).pc = 747)
    (active : Guard.eval e (x.st j) (some (630,true)) = some true) :
    t.val%32 < 4 ∧ ∃ i < 2, (x.st j).regs 631 = some (base (t.val%32) (208+8*i)) := by
  have proof := x.predicated (P := fun n => t.val%32 < 4 ∧ ∃ i < 2, n = base (t.val%32) (208+8*i))
    (p := 746) (q := 747) start rfl across armMap rfl (by decide) le (by omega) pc.le active
  suffices ∃ n, (x.st j).regs 631 = some n ∧ t.val%32 < 4 ∧ ∃ i < 2, n = base (t.val%32) (208+8*i) by
    obtain ⟨n,hn,ht,i,hi,rfl⟩ := this
    exact ⟨ht,i,hi,hn⟩
  apply proof
  intro k hk atK act
  obtain ⟨lt,hr,i,hi,ha⟩ := map_inputs h x start (by omega) atK act
  have route := h.mapa (u := u) (t := t.val) (off := 208+8*i) (h.rank_lt u) lt (by omega)
  exact Trace.mapping (a := .reg 628) (b := .reg 132) ha hr route ⟨lt,i,hi,rfl⟩

end Lachesis.Gemm.Traffic
