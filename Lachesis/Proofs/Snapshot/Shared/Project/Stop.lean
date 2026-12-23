import Proofs.Snapshot.Shared.Project.Cursor
import Proofs.Snapshot.Shared.Project.Positions
import Proofs.Snapshot.Shared.Project.Turns

/-! # Only the wait positions of a path can hold it up -/
namespace Lachesis.Project
open Flow
variable {L : Type} {e : Env Nat L} {r : StepOut L} {z : State}

def Request.waits : Request Nat → Bool
  | .wait .. => true
  | _ => false

def Blocks (r : StepOut L) : Prop :=
  ∃ g ∈ r.own, ∃ a : Access L Empty .thread, Ev.acc a ∈ g ∧ a.op.blocks

theorem Blocks.test (h : Blocks r) (q : Request Nat) (m : q.Record e r z) : q.waits := by
  cases q <;> try rfl
  case cancel =>
    obtain ⟨⟨n,ws⟩,msg⟩ := m
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at msg
    obtain ⟨_,_,_,_,_,_,_,_,eq,_⟩ := msg
    rw [← eq] at h
    simp [Blocks] at h
  case init => obtain ⟨_,_,_,_,rfl⟩ := m; simp [Blocks,Op.blocks] at h
  case arrive => obtain ⟨_,_,_,_,_,rfl⟩ := m; simp [Blocks,Op.blocks] at h
  case load => obtain ⟨_,_,_,_,_,rfl,_⟩ := m; simp [Blocks,Op.blocks] at h
  all_goals simp only [Request.Record] at m; subst r; simp [Blocks] at h

namespace Stall
variable {Th Cta Clu : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L Nat} (c : Stall P) {t : Th} {i b : Nat}

theorem blocks (p : c.Waiting t i) (row : (c.runs t)[i]? = some r) : Blocks r := by
  obtain ⟨a,k,m,pause,pos⟩ := p
  obtain ⟨y,occ,ev⟩ := c.current pause pos
  have h := pause.2.1
  rw [Exec.blocks,Exec.acc?,ev] at h
  rw [ownAt,row,Option.bind_some,Option.bind_eq_some_iff] at occ
  obtain ⟨g,hg,atG⟩ := occ
  cases y <;> try contradiction
  rename_i a
  change (a.op.mapR (Empty.elim : Empty → c.E)).blocks at h
  exact ⟨g,List.mem_of_getElem? hg,_,List.mem_of_getElem? atG,by simpa using h⟩

variable {c} {x : Trace (P.env t) (c.runs t)} {w : Script}

omit [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L]
  [Inhabited Clu] [Inhabited L] in
theorem Cursor.wait (p : c.Cursor t i) (actual : x.st = (c.tape t).st)
    (ready : Ready (P.env t) (x.st i)) : c.Waiting t i := by
  apply p.why.resolve_right
  rintro ⟨rfl,endAt⟩
  obtain ⟨_,_,step⟩ := ready
  unfold Exited at endAt
  rw [actual,Valid,endAt] at step
  contradiction

theorem Cursor.position (p : c.Cursor t i) (actual : x.st = (c.tape t).st)
    (rep : x.Replay b (laws (P.env t) w))
    (lo : b ≤ i) (hi : i < b+(laws (P.env t) w).length) :
    c.Waiting t i ∧ i ∈ positions Request.waits b w := by
  have pause := p.wait actual (rep.ready lo hi p.bound)
  have row := List.getElem?_eq_getElem (c.record pause)
  have hit := c.blocks pause row
  exact ⟨pause,rep.position lo hi row (by rintro eq; rw [eq] at hit; simp [Blocks] at hit)
    (fun q r => hit.test q r)⟩

end Stall
end Lachesis.Project
