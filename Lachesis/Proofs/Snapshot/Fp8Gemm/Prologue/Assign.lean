import Proofs.Snapshot.Fp8Gemm.Prologue.Layout
import Proofs.Snapshot.Shared.Project.Linear

/-! # A unique elected initializer at any used address -/
namespace Lachesis.Gemm.Prologue
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {l : Fin 32}
  {n i j k : Nat}

  {h : Host ℓ program a b c} {v : View h runs G}
  {e : E} {m p q r₀ w off : Nat}
  {win : Nat → Nat → Fin 32}

open Traffic

def Assigned (v : View h runs G) (u : Fin ℓ.nctas) (off : Nat) : Prop :=
  ∃ t : Thread ℓ, ∃ i, t.1 = u ∧
    (∀ t' : Thread ℓ, ∀ j, t'.1 = u → j < (runs t').length →
      ((v.run t').st j).pc = startPC off → t' = t ∧ j = i) ∧
    (∀ j, j < (runs t).length → ((v.run t).st j).pc = 250 → i < j ∧
      (runs t)[i]? = some ⟨[[.acc ⟨bytes u off 8,.fresh (amount (ℓ.clusters.rank u) off)⟩]],[]⟩)

variable (v : View h runs G) (u : Fin ℓ.nctas) (aligned : Aligned off)

include aligned in
theorem assign {p n w : Nat} (win : Nat → Nat → Fin 32)
    (body : ∀ t, Through (v.run t) p (p+n) (t.2.val/32 = w ∧ won win t))
    (limit : w < 8) (once : Interval.check ⟨0,p+n-1,[]⟩ program.body)
    (sequence : straight program.body p n) (before : p+n ≤ 250)
    (pc : p ≤ startPC off ∧ startPC off < p+n) : Assigned v u off := by
  let l := win u w
  let t : Thread ℓ := (u,⟨w*32+l.val,by rw [threads h]; omega⟩)
  have hw : t.2.val/32 = w := by dsimp [t]; omega
  have chose : won win t := by
    rw [won,hw,beq_iff_eq]
    change (w*32+l.val)%32 = l.val
    omega
  obtain ⟨m,i,f⟩ := (body t).atStart ⟨hw,chose⟩
  refine ⟨t,i+(startPC off-p),rfl,?_,?_⟩
  · intro s j home live site
    obtain ⟨warp,lead⟩ := (body s).only _ live (by omega) (by omega)
    rw [won,warp,home,beq_iff_eq] at lead
    have eq : s = t := by
      refine Prod.ext home (Fin.ext ?_)
      change s.2.val = w*32+(win u w).val
      omega
    subst s
    have pos := f.position (v.start t) sequence once live (by omega) (by omega)
    exact ⟨rfl,by rw [pos,site]⟩
  intro j live site
  obtain ⟨lt,here⟩ := f.mustPass (v.start t) sequence (k := startPC off-p)
    (by omega) live (by omega)
  exact ⟨lt,aligned.produces v (lt.trans live) (here.trans (Nat.add_sub_of_le pc.1))⟩

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000 in
theorem stretches :
    straight program.body 69 35 ∧ straight program.body 124 19 ∧
    straight program.body 155 6 ∧ straight program.body 174 11 ∧
    straight program.body 198 19 ∧ straight program.body 230 10 ∧
    straight program.body 245 4 := by
  decide +kernel

include aligned in
theorem assigned (elections : Warp.Elections ℓ program runs (won win)) :
    Assigned v u off := by
  have s (t) := (cuts v elections t).1
  obtain ⟨a,b,c,d,e,f,g⟩ := stretches
  rcases aligned.checked.1 with A|A|A|A|A|A|A
  · exact assign v u aligned (p := 69) (n := 35) (w := 0) win (fun t => (s t).pc68)
      (by decide) gate57.vote.once a (by decide) A
  · exact assign v u aligned (p := 124) (n := 19) (w := 1) win (fun t => (s t).pc122)
      (by decide) gate111.vote.once b (by decide) A
  · exact assign v u aligned (p := 155) (n := 6) (w := 3) win (fun t => (s t).pc153)
      (by decide) gate142.vote.once c (by decide) A
  · exact assign v u aligned (p := 174) (n := 11) (w := 4) win (fun t => (s t).pc172)
      (by decide) gate161.vote.once d (by decide) A
  · exact assign v u aligned (p := 198) (n := 19) (w := 5) win (fun t => (s t).pc196)
      (by decide) gate185.vote.once e (by decide) A
  · exact assign v u aligned (p := 230) (n := 10) (w := 3) win (fun t => (s t).pc228)
      (by decide) gate217.vote.once f (by decide) A
  · exact assign v u aligned (p := 245) (n := 4) (w := 0) win (fun t => (s t).pc243)
      (by decide) once246 g (by decide) A

end Lachesis.Gemm.Prologue
