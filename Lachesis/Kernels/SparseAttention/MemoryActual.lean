import Kernels.SparseAttention.MemoryProgram
import Kernels.SparseAttention.MemoryEnter
import Kernels.SparseAttention.MmaProfileLifetime
import Kernels.SparseAttention.GuideProgram
import Kernels.SparseAttention.CancelNames

/-! # Recovering data sites from execution events

Every contested byte or cell is attached to a performed instruction.
Both occurrence proofs and the underlying record are retained, so
later footprint arguments can distinguish reads from writes even
inside one accumulating product. -/

namespace Lachesis.SparseAttention.Memory
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i : Nat} {e : H.E} {r : Rec} {l : Loc}

/-- A location covered by the matrix and staging proofs. -/
def Region (l : Loc) := ¬Safe l ∨ ∃ c a b, l = .cell c a b

inductive Occurs (H : History k d) (e : H.E) (t : Thread k) (i : Nat) (r : Rec) : Prop
  | own {p j : Nat} {a : Access Loc Empty .thread}
      (he : H.X.ev e = .own t (t,i) p (.acc a))
      (hr : (r.own[p]?).bind (·[j]?) = some (Ev.acc a)) : Occurs H e t i r
  | unit {issue y a} {u j : Nat} {z : Access Loc Nat .unit}
      (he : H.X.ev e = .unit issue a) (ha : H.X.ev issue = .own t (t,i) 0 y)
      (hr : (r.unit[u]?).bind (·[j]?) = some z)
      (same : CLC.renamed (H := H) a z) : Occurs H e t i r

theorem locate (hm : H.X.IsMemOp e) (hn : ¬H.X.IsInit e) :
    ∃ t i r, (H.runs t)[i]? = some r ∧ Occurs H e t i r := by
  cases he : H.X.ev e with
  | init => exact (hn ⟨_,_,he⟩).elim
  | unit issue a =>
    obtain ⟨t,i,r,y,u,j,z,ha,hr,hz,eq⟩ := CLC.unit_at he
    exact ⟨t,i,r,hr,.unit he ha hz eq⟩
  | own t pair p y =>
    obtain ⟨i,j,rfl,ho⟩ := H.own he
    cases y <;> simp [Exec.IsMemOp,Exec.Reads,Exec.Writes,Exec.acc?,he] at hm
    obtain ⟨r,hr,hz⟩ := Option.bind_eq_some_iff.mp ho
    exact ⟨_,_,_,hr,.own he hz⟩

theorem Occurs.past (occur : Occurs H e t i r) : H.Past t i := by
  cases occur with
  | own h _ => exact H.past_of h
  | unit _ h _ _ => exact H.past_of h

theorem Occurs.nonempty (occur : Occurs H e t i r) : r ≠ ⟨[],[]⟩ := by
  rintro rfl
  cases occur with
  | own _ h | unit _ _ h _ => simp at h

theorem Occurs.outer (life : Lifetime H) (occur : Occurs H e t i r) (quiet : Quiet r)
    (reg : Region l) (hm : H.X.IsMemOp e) (hit : H.X.In e l) (hn : ¬H.X.IsInit e) :
    Outer H.X l e := by
  cases occur with
  | @own p j a he hr =>
    obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hr
    rcases reg with no|⟨_,_,_,rfl⟩
    · exact (no (quiet.own _ (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hx) l
        (by simpa [Exec.In,Exec.fp,he,Ev.fp] using hit))).elim
    · exact life hm hit hn (by simp [Exec.issueOf,he])
  | @unit issue y a u j z he _ hr eq =>
    obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hr
    have atZ : l ∈ z.fp := by rw [← eq.fp.1]; simpa [Exec.In,Exec.fp,he] using hit
    obtain ⟨safe,free⟩ := quiet.unit _ (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hx)
    rcases reg with no|⟨_,_,_,rfl⟩
    · exact (no (safe _ atZ)).elim
    · exact (free _ _ _ atZ).elim

structure Actual (H : History k d) (e : H.E) (t : Thread k) (i : Nat)
    (r : Rec) (s : Cursor) (tick : Option MbOp) : Prop where
  recd : (H.runs t)[i]? = some r
  occurs : Occurs H e t i r
  site : Data H.runs t s tick r
  here : ∀ a, tick = some a → H.AtTick t i a
  prior : Prior H t i s
  enter : Entered H t i s

theorem actual (clock : Bank.Clock H) (life : Lifetime H) (reg : Region l)
    (hm : H.X.IsMemOp e) (hit : H.X.In e l) (hn : ¬H.X.IsInit e) :
    Outer H.X l e ∨ ∃ t i r s tick, Actual H e t i r s tick := by
  obtain ⟨t,i,r,hr,at_⟩ := locate hm hn
  obtain ⟨_,script⟩ := H.scripts t
  obtain ⟨_,_,_,_,x,path,node⟩ := script.locate at_.past hr at_.nonempty
  obtain rfl := node.2.2.1.symm
  rcases classify H.setup (H.setup.tasks_jobs H.issued.2.2 t.1) path node with quiet|site
  · exact .inl (at_.outer life quiet reg hm hit hn)
  · exact .inr ⟨_,_,_,_,_,hr,at_,site,fun _ tick => ⟨_,_,_,_,_,path,hr,node,tick⟩,prior clock path,entered path⟩

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.actual
