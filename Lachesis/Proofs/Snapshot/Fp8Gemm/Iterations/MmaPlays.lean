import Proofs.Snapshot.Fp8Gemm.Iterations.MmaOpening
import Proofs.Snapshot.Fp8Gemm.Iterations.Multiply

/-! # Which offers need equal scalar arguments -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ}
  {n k : Nat}

open Prologue
namespace Mma

variable {h : Host ℓ program a b c} (v : View h runs G)
local notation "X" => v.run t
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))
local notation "Eₜ" => Prog.env (ℓ.prog program) t

open Trace
variable {win : Nat → Nat → Fin 32} {p : Nat}

def arguments (r : Nat) : Nat → Option Nat
  | 813 => some (Nat.pair 512 (base r 384))
  | 817 => some 6
  | _ => none

set_option maxRecDepth 64000 in
set_option maxHeartbeats 2000000 in
theorem lastVote : Nomination program 1006 843 846 847 1003 :=
  ⟨by decide,by by_reduction,by by_reduction,by by_reduction⟩

theorem member {pc : Nat} (mem : pc ∈ meetings ℓ n) :
    pc ∈ opening ∨ pc = 1006 ∨ pc ∈ ballots.map Ballot.pc := by
  rw [meetings,List.mem_append] at mem
  refine mem.imp_right ?_
  intro h
  obtain ⟨b,inB,site⟩ := List.mem_flatten.mp h
  rw [(List.mem_replicate.mp inB).2,ballotsAt,List.mem_append,List.mem_singleton] at site
  rcases site with site|rfl
  · obtain ⟨b,inB,site⟩ := List.mem_flatten.mp site
    rw [(List.mem_replicate.mp inB).2] at site
    exact .inr site
  exact .inl rfl

variable (geo : Exist.Cluster.Frame ℓ program) (elec : Warp.Elections ℓ program runs (won win))
include geo elec

/-- What a lane offers at a meeting of the common word. -/
theorem expected (live : k < (runs t).length) (clean : ((X).st k).fault = false) (mem : ((X).st k).pc ∈ meetings ℓ n) :
    Expected Eₜ ((X).st k) (arguments R ((X).st k).pc) := by
  rcases member mem with first|last|inB
  · simp only [opening,List.mem_cons,List.not_mem_nil,or_false] at first
    rcases first with pc|pc|pc
    · rw [pc]
      exact allocation v geo live.le clean pc
    · have line : (Eₜ).code[((X).st k).pc]? = some (none,.barWarp (.imm full)) := by
        rw [pc]; exact syncWarp
      refine ⟨_,line,rfl,Can.valid line rfl clean
        ⟨(fun _ => none,.num 0,.num 0),_,_,rfl⟩,?_⟩
      rw [pc]; rfl
    rw [pc]
    exact named v live.le clean pc
  · have line : (Eₜ).code[((X).st k).pc]? = some (none,.elect 846 847 (.reg 843)) := by
      rw [last]; exact lastVote.pick
    refine ⟨_,line,rfl,lastVote.ready (by rw [threads h]) elec (v.start t) last live.le clean,?_⟩
    rw [last]; rfl
  obtain ⟨b,hb,pc⟩ := List.mem_map.mp inB
  have vote : Nomination program b.pc b.mask b.dst b.out b.load := verified b hb
  have line : (Eₜ).code[((X).st k).pc]? = some (none,.elect b.dst b.out (.reg b.mask)) := by
    rw [← pc]; exact vote.pick
  refine ⟨_,line,rfl,vote.ready (by rw [threads h]) elec (v.start t) pc.symm live.le clean,?_⟩
  have undef : arguments R b.pc = none := by
    obtain ⟨_,_⟩ := (by decide : ∀ b ∈ ballots, b.pc ≠ 813 ∧ b.pc ≠ 817) b hb
    unfold arguments; split <;> first | rfl | contradiction
  rw [← pc]
  exact undef

end Mma

end Lachesis.Gemm.Iterations
