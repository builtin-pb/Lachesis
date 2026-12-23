import Proofs.Snapshot.Fp8Gemm.Prologue.Path
import Proofs.Snapshot.Fp8Gemm.Traffic.Posts
import Proofs.Snapshot.Shared.Project.Initialize

/-! # A physical word determines its own setup instruction -/
namespace Lachesis.Gemm.Prologue
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {r : Fin 4}
  {n i : Nat}

  {h : Host ℓ program a b c} {v : View h runs G}
  {e : E} {m p q r₀ w off : Nat}
  {win : Nat → Nat → Fin 32}

open Traffic

def Aligned (off : Nat) := off ≤ 336 ∧ off%8 = 0

def amount (r off : Nat) : MbCount :=
  ⟨Traffic.count r off,by unfold Traffic.count; split_ifs <;> omega⟩

def region (p : Nat) :=
  (69 ≤ p ∧ p < 104) ∨ (124 ≤ p ∧ p < 143) ∨ (155 ≤ p ∧ p < 161) ∨
  (174 ≤ p ∧ p < 185) ∨ (198 ≤ p ∧ p < 217) ∨ (230 ≤ p ∧ p < 240) ∨ (245 ≤ p ∧ p < 249)

instance (p : Nat) : Decidable (region p) := by unfold region; infer_instance

def setup (c : List Flow.Line) (off : Nat) :=
  let pc := startPC off
  decide (region pc) && 8 * initializers.idxOf pc == off &&
    (c[pc]?).any (fun (g,o) => g.isNone && (o matches .mbInit ..))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 2400000 in
theorem table : (List.range 43).all fun i => setup program.body (8*i) := by by_reduction

theorem Aligned.checked (a : Aligned off) :
    region (startPC off) ∧ 8 * initializers.idxOf (startPC off) = off ∧
      ∃ d n, program.body[startPC off]? = some (none,.mbInit d n) := by
  have ok := List.all_eq_true.mp table (off/8)
    (List.mem_range.mpr (by have := a.1; omega))
  change setup program.body (8*(off/8)) = true at ok
  rw [show 8*(off/8) = off by have := a.2; omega] at ok
  simp only [setup,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Option.any_eq_true,
    Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨part,inv⟩,⟨g,i⟩,line,rfl,h⟩ := ok
  refine ⟨part,inv,?_⟩
  cases i <;> first | contradiction | exact ⟨_,_,line⟩

theorem Aligned.produces (a : Aligned off) (v : View h runs G)
    (lt : i < (runs t).length) (pc : ((v.run t).st i).pc = startPC off) :
    (runs t)[i]? = some ⟨[[.acc ⟨bytes t.1 off 8,.fresh (amount (ℓ.clusters.rank t.1) off)⟩]],[]⟩ := by
  obtain ⟨_,inv,d,n,site⟩ := a.checked
  rw [← pc] at site
  obtain ⟨ns,vals,ok⟩ := Traffic.placed h (u := t.1) (t := t.2) (v.run t) (v.start t) lt.le site
    (by simp [inspect])
  simp only [inspect] at vals
  obtain ⟨addr,c,ha,hn,rfl⟩ := Warp.mapM_two vals
  change initAt ((v.run t).st i).pc (ℓ.clusters.rank t.1) addr c = true at ok
  simp only [pc,initAt,Bool.and_eq_true,beq_iff_eq,inv] at ok
  rw [ok.1.2] at ha
  rw [ok.2] at hn
  have word : ((ℓ.prog program).env t).mbar (.sp .shared)
      (base (ℓ.clusters.rank t.1) off) = some (bytes t.1 off 8) :=
    h.barrier layout .here (by have := a.1; omega) a.2
  have cnt : mbCount (Traffic.count (ℓ.clusters.rank t.1) off % 2^32) = some (amount (ℓ.clusters.rank t.1) off) := by
    have pos := (amount (ℓ.clusters.rank t.1) off).property
    change 0 < Traffic.count (ℓ.clusters.rank t.1) off ∧ Traffic.count (ℓ.clusters.rank t.1) off < 2^20 at pos
    rw [Nat.mod_eq_of_lt (show Traffic.count (ℓ.clusters.rank t.1) off < 2^32 by omega),mbCount,dite_eq_left pos]
    rfl
  exact (v.run t).initialize (v.start t) lt site ha hn word cnt

end Lachesis.Gemm.Prologue
