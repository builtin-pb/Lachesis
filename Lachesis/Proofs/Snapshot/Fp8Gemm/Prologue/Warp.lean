import Proofs.Snapshot.Fp8Gemm.Prologue.Nominate

/-! # Recovering the warp id at each broadcast -/
namespace Lachesis.Gemm.Prologue
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {l : Fin 32}
  {y : Actor} {i j : Nat}

  {h : Host ℓ program a b c} {v : View h runs G} {m p q r₀ w addr : Nat}
  {win : Nat → Nat → Fin 32}

set_option maxRecDepth 64000 in
set_option maxHeartbeats 30000000 in
theorem retained : Interval.check ⟨6,219,[15]⟩ program.body := by by_reduction

theorem warp_value (t : Thread ℓ) (v : View h runs G) (lt : i < (runs t).length)
    (lo : 5 ≤ ((v.run t).st i).pc) (hi : ((v.run t).st i).pc ≤ 219) :
    ((v.run t).st i).regs 15 = some (t.2.val/32) := by
  have boot (j) (le : j ≤ (runs t).length) (pc : ((v.run t).st j).pc = 5) :=
    warp_number h (u := t.1) (t := t.2) (v.run t) (v.start t) le pc
  rcases lo.eq_or_lt with eq | high
  · exact boot i lt.le eq.symm
  obtain ⟨j,l,pc,_,carry⟩ := Interval.source (v.run t) retained
    (by rw [v.start t]; rfl) lt.le high hi
  rw [carry 15 List.mem_cons_self,← boot j (by omega) pc]
  obtain ⟨_,_,site,_,keep⟩ := ((v.run t).step (List.getElem?_eq_getElem
    (show j < (runs t).length by omega))).frame
  change program.body[_]? = _ at site
  rw [pc] at site
  cases site.symm.trans Scheduler.broadcast
  exact keep _ (by decide)

structure Send (p d : Nat) : Prop where
  pc : program.body[p]? = some (none,.shfl .idx d (d+1) (.reg 15) (.imm 0) (.imm 31) (.imm full))
  lo : 5 ≤ p
  hi : p ≤ 219

namespace Send
variable {d : Nat} (code : Send p d)
include code

theorem fetch (f : Together v.run r₀ w p m 0)
    (ht : t.1.val = r₀) (hw : t.2.val/32 = w) (b : Frontier (v.run t) i p m 0) :
    Frontier (v.run t) (i+1) (p+1) (m+1) 0 ∧
      (i+1 < (runs t).length → ((v.run t).st (i+1)).regs d = some w) := by
  have small := Nat.lt_of_lt_of_eq t.2.isLt (threads h)
  apply f.broadcast v.support (by rw [threads h]) v.issued v.met code.pc
    (by omega) (by omega) _ ht hw b
  intro y _ yw j lt pc
  rw [← yw]
  exact warp_value y v lt (pc.symm ▸ code.lo) (pc.symm ▸ code.hi)

theorem pass (f : Together v.run r₀ w p m 0) : Together v.run r₀ w (p+1) (m+1) 0 := by
  intro t ht hw
  obtain ⟨i,b⟩ := f t ht hw
  exact ⟨_,(code.fetch f ht hw b).1⟩

end Send

end Lachesis.Gemm.Prologue
