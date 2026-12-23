import Proofs.Snapshot.Fp8Gemm.Accum.Guard
import Proofs.Snapshot.Fp8Gemm.Grant.Address
import Proofs.Snapshot.Fp8Gemm.Inputs.Conclusion

/-! # Nothing else writes these words, so every wait has seen its payments, stalls included -/
namespace Lachesis.Gemm.Accum
open Front Project Flow Reader Iterations Prologue
open Inputs (group lead)

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {u : Fin ℓ.nctas} {win : Nat → Nat → Fin 32}
  {x : Actor} {t : Thread ℓ} {i j k m n : Nat} {e f q : E} {w : Word}
local notation "T" => place h u
local notation "B" => ledger v u win

theorem bounds (w : Word) : 240 ≤ w.offset ∧ w.offset%8 = 0 ∧ (w.offset ≤ 296 ∨ w.offset = 336) := by
  cases w <;> dsimp only [Word.offset] <;> omega

theorem apart {w' : Word} (rank : w.rank = w'.rank) (off : w.offset = w'.offset) : w = w' := by
  cases w <;> cases w' <;> simp only [Word.offset,Word.rank,lead,Fin.ext_iff] at rank off <;>
    simp only [reduceCtorEq,Word.full.injEq,Word.empty.injEq,Word.close.injEq,Fin.ext_iff] <;> omega

variable (team : Team v u win)
include team

omit team in
theorem unturn (i : Nat) : turn ⟨slot i,slot_lt i⟩ (i/4) = i := by unfold turn slot; simp only; omega

/-- What a payment line issues is a payment. -/
theorem sourced {out : StepOut Loc} (wr : G.Writes e) (pos : (v.name e).record = some (T x,k)) (hr : (runs (T x))[k]? = some out)
    (ne : out ≠ ⟨[],[]⟩) (line : ((v.run (T x)).st k).pc = 1013 ∨ ((v.run (T x)).st k).pc = 1740 ∨
      ((v.run (T x)).st k).pc = 1065 ∨ ((v.run (T x)).st k).pc = 1078) : ∃ w', (B).Edit w' e := by
  have here := local_to h u x
  have live := (v.index.record pos).le
  rcases line with pc|pc|pc
  · obtain ⟨start,role⟩ := Iterations.route v (d := .mma) (by rw [pc]; decide) (by rw [pc]; decide) hr ne
    have even := Mma.pair_leader v live (by omega) (by omega)
    obtain ⟨i,at_⟩ := View.At.locate role start live pc (by decide) (by decide)
    have work := team.multiply _ here role even
    have votes := team.votes _ here role even
    have zero : x.1.2 = 0 := by
      unfold View.assigned at role
      rw [place_job] at role
      unfold task job at role
      split_ifs at role <;> first | (exact Fin.ext (by assumption)) | simp at role
    obtain ⟨elected,tx⟩ := full_row work votes at_
    obtain ⟨m,j',stamp⟩ := v.index.unitWriter wr pos hr (tx _ hr).kind
    obtain ⟨rfl,lt,_⟩ := full_event (w := work) votes at_ stamp
    rw [Gemm.place_rank] at even
    refine ⟨.full ⟨x.1.1.val+m,by omega⟩ ⟨slot i,slot_lt i⟩,i/4,x,?_,.full (by rwa [unturn]) zero
      (by rw [stamp]; congr 1; simp only; omega)⟩
    refine Finset.mem_singleton.mpr ?_
    have r : x.1.1 = lead (group ⟨x.1.1.val+m,by omega⟩) := Fin.ext (by simp only [lead,Inputs.group]; omega)
    have lane : x.2 = win (ℓ.clusters.cta u x.1.1) 0 := by
      simp only [won,beq_iff_eq,place_lane,place_warp,zero] at elected
      exact Fin.ext elected
    unfold committer
    rw [← r]
    exact Prod.ext (Prod.ext rfl zero) lane
  · obtain ⟨start,role⟩ := Iterations.route v (d := .output) (by rw [pc]; decide) (by rw [pc]; decide) hr ne
    obtain ⟨i,at_⟩ := View.At.locate role start live pc (by decide) (by decide)
    have high : 4 ≤ x.1.2.val := by
      unfold View.assigned at role
      rw [place_job] at role
      unfold task job at role
      split_ifs at role <;> first | assumption | simp at role
    obtain ⟨z,row⟩ := empty_row role at_ hr
    rw [row] at hr
    exact ⟨.empty (group x.1.1) ⟨slot i,slot_lt i⟩,i/4,x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,high⟩,
      .empty (by rwa [unturn]) high (v.index.singleton pos hr)⟩
  have zero : x.1.2 = 0 := Fin.ext ((place_warp h u x).symm.trans (Grant.mma_warp v (by omega) (by omega) hr ne))
  have line := pay_line live pc
  obtain ⟨o,z,row⟩ := close_row live pc hr
  rw [row] at hr
  rw [Gemm.place_rank] at line
  refine ⟨.close (mate x.1.1),0,x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Prod.ext ?_ zero⟩,
    .close live line (v.index.singleton pos hr)⟩
  exact (by decide : ∀ r : Fin 4, r = mate (mate r)) x.1.1

def ring : Ring v u (B) where
  rank := Word.rank
  offset := Word.offset
  aligned w := ⟨by have := bounds w; omega,(bounds w).2.1⟩
  count w := by
    refine congrArg Protocol.Counter.mbar ?_
    cases w with
    | full _ s => fin_cases s <;> rfl
    | empty _ s => fin_cases s <;> rfl
    | close => rfl
  apart := apart
  source {w e x k out j} wr pos row hit point lt late := by
    have low := bounds w
    have sep : ¬Traffic.schedulerByte (w.offset+j) := by unfold Traffic.schedulerByte; omega
    have := (Traffic.writers h (v.run _) (v.start _) hit row).control hit (by omega) sep
    exact sourced team wr pos row hit.not_empty (by omega)
  pay p := ⟨_,pays team p⟩
  ask {w n q} ask := by
    obtain ⟨x,k,pos,row,_⟩ := asked_row team ask
    exact ⟨_,k,pos,row.query,fun m eq => by subst eq; exact previous team ask⟩

noncomputable def account : Account v (B) := (ring team).account

theorem projects : (B).Projects G := (account team).projects (guard team) balanced
  (fun a b => Paid.label a.2 b.2)

/-- **Every wait at these words has seen every payment of the laps before it.** -/
theorem matched : (B).Matched G := (projects team).matched v.admitted

end Lachesis.Gemm.Accum
