import Proofs.Snapshot.Fp8Gemm.Reader.Roster
import Proofs.Snapshot.Fp8Gemm.Scheduler.Request
import Proofs.Snapshot.Shared.Project.Interaction

/-! # Every request and every mailbox load belongs to a visit -/
namespace Lachesis.Gemm
open Front Project Flow Scheduler Reader Reader.Journal

namespace Scheduler
variable {e : Env Nat Loc} {rs : List (StepOut Loc)} {x : Trace e rs}
  {p l n k : Nat} {v : Nat → Nat} {out : StepOut Loc}

theorem asks (l m raw b : Nat) :
    Project.positions Interaction.issue.select b (request (duty l) l m raw (raw.testBit 64)) =
      if (duty l).leads then [b+26] else [] := by
  cases duty l <;> cases raw.testBit 64 <;> rfl

theorem loads (l m raw b : Nat) :
    Project.positions Interaction.load.select b (request (duty l) l m raw (raw.testBit 64)) =
      [b+readAt (duty l)] := by
  cases duty l <;> cases raw.testBit 64 <;> rfl

theorem Schedule.issue (s : Schedule x p l n v) (lo : p ≤ k)
    (row : rs[k]? = some out) (hit : Interaction.issue.Hit out) :
    l = 0 ∧ ∃ m ≤ n, k = pos p l m+26 := by
  rcases s.filter lo row hit.present hit.active hit.test with ⟨m,le,mem⟩ | bad
  · rw [asks] at mem
    split at mem
    · rename_i yes
      exact ⟨leads yes,m,le,List.mem_singleton.mp mem⟩
    contradiction
  contradiction

theorem Schedule.load (s : Schedule x p l n v) (lo : p ≤ k)
    (row : rs[k]? = some out) (hit : Interaction.load.Hit out) :
    ∃ m ≤ n, k = (controller p l n v).read m := by
  rcases s.filter lo row hit.present hit.active hit.test with ⟨m,le,mem⟩ | bad
  · rw [loads] at mem
    refine ⟨m,le,?_⟩
    rw [List.mem_singleton.mp mem]
    unfold Journal.read controller readAt delayToWait
    dsimp only
    split <;> rfl
  contradiction

end Scheduler
namespace Job
variable {ℓ : KLaunch} {u i k : Nat} {rs : List (StepOut Loc)}
  {t : Fin ℓ.nthreads} {x : Trace (ℓ.env program u t) rs} {w : Journal}
  {out : StepOut Loc} (s : Roster (u := u) (t := t) x i w)
local notation "L" => t.val%32
local notation "Z" => job (ℓ.clusters.rank u) (t.val/32)

include s in
theorem Roster.issue (row : rs[k]? = some out) (hit : Interaction.issue.Hit out)
    (site : (x.st k).pc = 752) :
    Z = .schedule ∧ L = 0 ∧ ∃ m ≤ w.last, k = Scheduler.pos i L m+26 := by
  obtain ⟨_,choice⟩ := s.chose
  obtain ⟨lo,first,last⟩ := choice.range (by omega) (by omega) row hit.present
  rw [site] at first last
  have e : Z = .schedule := by
    cases eq : Z
    all_goals rw [eq] at first last
    case work d => cases d <;> contradiction
    contradiction
  exact ⟨e,((s.scheduler e).1.issue lo row hit)⟩

def payloadPC (p : Nat) := [553,767,862,1139].contains p

include s in
theorem Roster.load (row : rs[k]? = some out) (hit : Interaction.load.Hit out)
    (site : payloadPC (x.st k).pc) :
    Z ≠ idle ∧ ∃ m ≤ w.last, k = w.read m := by
  simp [payloadPC] at site
  obtain ⟨_,choice⟩ := s.chose
  obtain ⟨lo,first,last⟩ := choice.range (by omega) (by omega) row hit.present
  cases eq : Z with
  | idle => rw [eq] at first; change 1853 ≤ _ at first; omega
  | schedule =>
    obtain ⟨sch,defw⟩ := s.scheduler eq
    obtain ⟨m,le,hm⟩ := sch.load lo row hit
    refine ⟨by simp,m,le,?_⟩
    conv => rhs; rw [defw]
    exact hm
  | work d =>
    rw [eq] at first last
    have pc : (x.st k).pc = (Reader.sites d).probe+8 := by
      cases d <;> simp [beginAt,finish,Reader.sites] at first last ⊢ <;> omega
    have live := (List.getElem?_eq_some_iff.mp row).choose.le
    obtain ⟨_,_,session,defw⟩ := s.work d eq (lo.trans live)
    obtain ⟨m,le,atM⟩ := session.covers live (by omega) (by omega)
    refine ⟨by simp,m,le,?_⟩
    conv => rhs; rw [defw]
    rw [atM,pc,Nat.add_sub_cancel_left]
    rfl

end Job
end Lachesis.Gemm
