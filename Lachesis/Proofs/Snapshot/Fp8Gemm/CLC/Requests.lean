import Proofs.Snapshot.Fp8Gemm.CLC.Packet
import Proofs.Snapshot.Fp8Gemm.Reader.Interactions

/-! # The source of every cancellation issue -/
namespace Lachesis.Gemm.CLC
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {r : Fin 4} {l : Fin 32}
  {x y : Actor} {i j k : Nat}
variable {h : Host ℓ program a b c} (v : View h runs G) (u : Fin ℓ.nctas)
  {e : E} {z : Member}
local notation "B" => fun x => v.book (place h u x)
local notation "S" => fun l => place h u (manager l)

def issueSite (p : Nat) : Flow.Line → Bool
  | (_,.tryCancel ..) => p == 752
  | _ => true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 1500000 in
theorem only_issue :
    program.body.zipIdx.all (fun (l,p) => issueSite p l) = true := by by_reduction

theorem issue_pc {raw : Nat} {out : StepOut Loc} {g : List (Ev Loc)}
    (row : (runs t)[k]? = some out) (stage : g ∈ out.own) (ask : .issue (.tryCancel raw) ∈ g) :
    ((v.run t).st k).pc = 752 := by
  rcases (v.run t).step row with valid | ⟨_,eq,_⟩
  · unfold Valid at valid
    split at valid
    · rename_i guard inst line
      obtain ⟨choice,step⟩ := valid
      by_cases yes : ∃ dst mb all, inst = .tryCancel dst mb all
      · obtain ⟨dst,mb,all,rfl⟩ := yes
        have good := List.all_eq_true.mp only_issue _ (List.mk_mem_zipIdx_iff_getElem?.mpr line)
        exact beq_iff_eq.mp good
      push Not at yes
      exact (step_noCancel yes step _ stage _ ask).elim
    contradiction
  rw [eq] at stage
  contradiction

theorem issuing {raw stage : Nat} {rec : Thread ℓ × Nat}
    (clu : InCluster ℓ u t) (atE : G.ev e = .own t rec stage (.issue (.tryCancel raw))) :
    ∃ i r, t = S 0 ∧ rec = (S 0,begin v u 0 i+26) ∧ stage = 0 ∧
      offered v u i raw ∧ i ≤ (B (manager 0)).last ∧
      v.name e = .own (S 0) (begin v u 0 i+26) 0 (r : Fin 4) := by
  obtain ⟨k,j,rfl,pos,occ⟩ := Prog.own_name v.index.atName atE
  simp only [ownAt,Option.bind_eq_some_iff] at occ
  obtain ⟨out,row,g,hg,item⟩ := occ
  have pc := issue_pc v row (List.mem_of_getElem? hg) (List.mem_of_getElem? item)
  have hit : Interaction.issue.Hit out :=
    ⟨g,List.mem_of_getElem? hg,_,List.mem_of_getElem? item,rfl⟩
  obtain ⟨x,rfl⟩ := place_covers h clu
  have reach := (v.log _).issue row hit pc
  rw [place_job,place_lane] at reach
  obtain ⟨job,lane,i,hi,here⟩ := reach
  obtain rfl : x = manager 0 := ((scheduler_iff x).mp job).trans (congrArg manager (Fin.ext lane))
  subst k
  obtain ⟨p,a,b,c,d,eq⟩ := reply_row v u hi row
  subst out
  have zero : stage = 0 := by have := (List.getElem?_eq_some_iff.mp hg).choose; change stage < 1 at this; omega
  subst stage
  cases hg
  have small : j < 4 := (List.getElem?_eq_some_iff.mp item).choose
  let r : Fin 4 := ⟨j,small⟩
  have fixed := delivered_at (ℓ := ℓ) (d := (S 0).1) (y := payload i)
    (z := Scheduler.word 208 i) (raw := p) (a := a) (b := b) (c := c) (e := d) r
  cases item.symm.trans fixed.1
  refine ⟨i,r,rfl,rfl,rfl,?_,hi,pos⟩
  have hitRow : (runs (S 0))[begin v u 0 i+26]? = some (sent ℓ (S 0).1 (payload i)
      (Scheduler.word 208 i) raw a b c d) := row
  rw [offered,ownAt,hitRow]
  rfl

end Lachesis.Gemm.CLC
