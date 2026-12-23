import Proofs.Snapshot.Fp8Gemm.Inputs.Identify
import Proofs.Snapshot.Fp8Gemm.Inputs.Incoming
import Proofs.Snapshot.Fp8Gemm.Traffic.Control

/-! # Every successful full wait saw the data, every empty wait saw both returns -/
namespace Lachesis.Gemm.Inputs
open Front Project Flow Scheduler Reader Traffic Prologue Iterations

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {r : Fin 4}
  {n j k : Nat}

  {h : Host ℓ program a b c} {v : View h runs G} {win : Nat → Nat → Fin 32}
  {p : Fin 2} {s : Fin 8} {m : Nat} {e f q : E} {d : Input}

variable {w : Key} {z : Seat}

local notation "B" => ledger v u win

theorem bounds (w : Key) : offset w ≤ 120 ∧ offset w % 8 = 0 := by
  rcases w with ⟨p|r,s⟩ <;> simp only [offset] <;> omega

variable (team : Workers v u win)
include team

/-- What a fill or a commit writes below the input stages is a payment. -/
theorem sourced {out : StepOut Loc} {home : Nat} (here : InCluster ℓ u t) (wr : G.Writes e) (pos : (v.name e).record = some (t,k))
    (hr : (runs t)[k]? = some out) (hit : Touch out (octet home j) true) (point : G.In e (octet home j)) (low : j < 344)
    (line : (((v.run t).st k).pc = 447 ∨ ((v.run t).st k).pc = 503 ∨ inboundPC ((v.run t).st k).pc) ∨ ((v.run t).st k).pc = 997) : ∃ w', (B).Edit w' e := by
  rcases line with act|pc
  · have range : 410 ≤ ((v.run t).st k).pc ∧ ((v.run t).st k).pc ≤ 643 := by
      unfold inboundPC at act
      omega
    obtain ⟨start,role⟩ := Iterations.route v (d:=.loader) range.1 range.2 hr hit.not_empty
    have worker := team.load t here role
    rcases act with arm|arm|cp
    · exact charge worker here pos hr start (.inl arm)
    · exact charge worker here pos hr start (.inr arm)
    rcases incoming worker here wr pos hr hit point cp with ⟨_,paid⟩|⟨D,n,j,fill,eq⟩
    · exact paid
    have address := (Loc.byte.inj eq).2.2
    have large := D.bounds
    omega
  obtain ⟨start,role⟩ := Iterations.route v (d:=.mma) (by rw [pc]; decide) (by rw [pc]; decide) hr hit.not_empty
  have lead := Mma.pair_leader v (t:=t) (k:=k) (v.index.record pos).le (by omega) (by omega)
  exact credit (team.multiply t here role lead) here wr pos hr start pc

def ring : Ring v u (B) where
  rank w := rank w.1
  offset := offset
  aligned w := ⟨by have := bounds w; omega,(bounds w).2⟩
  count w := by
    rcases w with ⟨p|r,s⟩
    · exact congrArg Protocol.Counter.mbar ((by decide : ∀ (p : Fin 2) (s : Fin 8), size (.full p) = Prologue.amount (lead p) (offset (.full p,s))) p s)
    exact congrArg Protocol.Counter.mbar ((by decide : ∀ (r : Fin 4) (s : Fin 8), size (.empty r) = Prologue.amount r (offset (.empty r,s))) r s)
  apart {w w'} same addr := by
    rcases w with ⟨a|a,s⟩ <;> rcases w' with ⟨b|b,s'⟩ <;> simp only [offset,rank,lead,Fin.ext_iff] at same addr <;>
      simp [Fin.ext_iff] <;> omega
  source {w e x k out j} wr pos row hit point lt late := by
    have low := bounds w
    have sep : ¬schedulerByte (offset w+j) := by unfold schedulerByte; omega
    have := (writers h (v.run _) (v.start _) hit row).control hit (by omega) sep
    refine sourced team (local_to h u x) wr pos row hit point (by omega) ?_
    rcases this with early|⟨_,act⟩|_ <;> first | omega | exact .inl act
  pay p := payment p
  ask q := q.query

def account : Account v (B) := (ring team).account

theorem projects : (B).Projects G :=
  (account team).projects (fun p => guard p) (fun w => balanced w.1) (fun a b => label a b)

theorem matched : (B).Matched G := (projects team).matched v.admitted

end Lachesis.Gemm.Inputs
