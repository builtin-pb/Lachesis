import Proofs.Snapshot.Fp8Gemm.Inputs.Ledger
import Proofs.Snapshot.Fp8Gemm.Inputs.Rows

/-! # Payment addresses and publication in the same cluster -/
namespace Lachesis.Gemm.Inputs
open Front Project Flow Scheduler Reader Traffic Prologue Iterations

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {r : Fin 4}
  {n i k : Nat}

  {h : Host ℓ program a b c} {v : View h runs G} {win : Nat → Nat → Fin 32}
  {p : Fin 2} {s : Fin 8} {m : Nat} {e f q : E} {d : Input}

variable {w : Key} {ch : Channel} {z : Seat}

local notation "B" => ledger v u win

theorem payment (a : (B).Post w n z e) :
    ∃ t k, Pays v u e t k (location ℓ u w) (((B).batch w n).weight z) (((B).batch w n).bytes z) := by
  obtain ⟨ch,s⟩ := w
  obtain ⟨due,action⟩ := a
  change Paid v u win (turn s n) ch z e at action
  cases action with
  | @arm t k p _ worker issuer visit pos =>
    refine ⟨t,k,?_⟩
    have pays := armPays issuer.cluster visit pos
    rw [stage,← home issuer.cluster issuer.atRank h] at pays
    change Pays v u e t k _ 1 ((pieces.card*8192 : Nat) : Int)
    rw [six,location,offset,Nat.zero_add]
    exact pays
  | @copy t k p d side _ worker issuer visit pos =>
    obtain ⟨f,b,atF,issue,ev⟩ := copyEvent issuer visit pos
    refine ⟨t,k,.unit (z := b) issuer.cluster pos atF issue ?_ (.inl (by rw [Exec.tcgen05,issue]; rfl))⟩
    simp only [location,rank,offset,Nat.zero_add]
    rwa [stage] at ev
  | @release t k m p r _ worker issuer visit aim pos =>
    obtain ⟨_,q,kth,_,f,b,atF,issue,ev⟩ := visit.signal pos
    rw [issuer.atRank,aim] at kth
    obtain rfl := Option.some.inj kth
    have live := v.index.record (e:=e) (t:=t) (i:=k) (by rw [pos]; rfl)
    obtain ⟨g,i,lt,pc,_,fence⟩ := visit.fence (v.index.heldUnit (v.run t) pos) live
    refine ⟨t,k,.unit (z := b) issuer.cluster pos atF issue ?_ (.inr ⟨g,i,0,lt,by rw [pc]; decide,fence⟩)⟩
    rw [ev,region_eq h (v:=t.1) issuer.cluster r.isLt,stage]; rfl

end Lachesis.Gemm.Inputs
