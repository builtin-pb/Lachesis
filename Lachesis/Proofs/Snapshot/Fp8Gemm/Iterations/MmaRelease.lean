import Proofs.Snapshot.Fp8Gemm.Iterations.MmaLocation
import Proofs.Snapshot.Fp8Gemm.Iterations.MmaMask
import Proofs.Snapshot.Shared.Project.Completion

/-! # A commit returns exactly one credit to its own CTA and to each follower -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ}
  {y : Actor} {n i j k : Nat}

open Prologue
namespace Mma

variable {h : Host ℓ program a b c} {v : View h runs G}
local notation "X" => v.run t
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))
local notation "Eₜ" => Prog.env (ℓ.prog program) t

variable {win : Nat → Nat → Fin 32}
local notation "W" => won win t
local notation "S" => Trace.st X k

set_option maxRecDepth 64000 in
theorem done : program.body[997]? =
    some (none,.commit (.disp 841 32 0) (some (.reg 215))) := by by_reduction

namespace Worker
variable {w : Worker v win t} {m : Nat} {e : E}

theorem At.commit (a : w.At 997 n k) :
    W ∧ Ready Eₜ S ∧ ∀ out, (runs t)[k]? = some out →
      Committed out (recipients ℓ t.1 (64+8*(n%8))) := by
  obtain ⟨picked,addr⟩ := a.image.releaseAt a.toOccurs
  have mask := multicast v w.role a.live (by rw [a.pc]; decide) (by rw [a.pc]; decide)
  have site := done
  rw [← a.pc] at site
  have clean := (X).unfaulted (v.start t) a.live site rfl
  have selected : (some (.reg 215) : Option (Src Nat)).mapM ((S).val Eₜ) = some (some (Iterations.mask R)) := by
    simp [Option.mapM,TState.val,mask]
  obtain ⟨can,post⟩ := Project.commit addr selected (allRanks (u:=t.1) (j:=t.2) (off:=64+8*(n%8)) h (by omega) (by omega))
  have ready : Ready Eₜ S := Can.valid site rfl clean can
  refine ⟨picked,ready,?_⟩
  intro out row
  exact post _ _ (took site rfl clean (ready.valid ((X).step row)))

theorem At.signal (a : w.At 997 n k) (pos : v.name e = .unit t k m j) :
    j = 0 ∧ ∃ q, (returned R)[m]? = some q ∧ q < 4 ∧ ∃ f state,
      v.name f = .own t k 0 m ∧ G.ev f = .own t (t,k) 0 (.issue .commit) ∧
      G.ev e = .unit f (.signal (bytes (ℓ.clusters.cta t.1 q) (64+8*(n%8)) 8) (.mb 1 0) state) := by
  have live := v.index.record (e:=e) (t:=t) (i:=k) (by rw [pos]; rfl)
  have row := List.getElem?_eq_getElem live
  obtain ⟨j0,_,f,y,fp,eq,atF,ev,hit⟩ :=
    v.index.completion v.units pos row (a.commit.2.2 _ row)
  rw [recipients,List.getElem?_map,Option.map_eq_some_iff] at eq
  obtain ⟨q,kth,rfl⟩ := eq
  exact ⟨j0,q,kth,List.mem_range.mp (List.mem_filter.mp (List.mem_of_getElem? kth)).1,f,y,atF,ev,hit⟩

end Worker

end Mma

end Lachesis.Gemm.Iterations
