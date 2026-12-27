import Kernels.SparseAttention.MemoryOrdinal
import Kernels.SparseAttention.BankUpper

/-! # The mask byte and word occur immediately after a pipeline mark -/
namespace Lachesis.SparseAttention.MaskRole
open Front Memory

variable {k : KLaunch} {t : Thread k}

def Touch (t : Thread k) (r : Rec) (z : Nat) : Prop :=
  ∃ st, r.own[0]? = some st ∧ ∃ (a : Access Loc Empty .thread), Ev.acc a ∈ st ∧
    (∃ c, sm c z ∈ a.fp) ∧ ((∃ v, a.op = .read .weak .ret v) ∨ (wp t = 9 ∧ ∃ n, a.op = .write .weak n))

def Mark (t : Thread k) (z : Nat) (a : Option MbOp) :=
  if wp t < 4 then ∃ i, a = some (.arrive 229544 i t.2) ∧ i%3 = (z-229376)/8
  else ∃ p, a = some (.wait (229600+8*((z-229376)/8)) p)

inductive Track (t : Thread k) : Cursor → Tree → Prop
  | done {s} : Track t s .done
  | ask {s : Cursor} {a : Action} {next : Told → Pick → Tree}
      (check : ∀ m u v r, a.effect m u v r → ∀ z, Bank.Mask z → Touch t r z → Mark t z s.mark)
      (more : ∀ m u v r, a.effect m u v r → Track t (s.step a.tick r) (next u v)) :
      Track t s (.ask a next)

def Watch (t : Thread k) (q : Tree) := ∀ s, Track t s q

variable {d : KDecoded} {H : History k d} {q last : Tree} {a : Action}
    {s : Cursor} {m n i j z : Nat} {r : Rec}
    {rs : List Rec} {ts : List (Option Tree.Item)}

theorem Track.after (track : Track t s q)
    (path : (Tree.plan (env k d t)).Path m q rs ts n last) :
    Track t (s.scan ts) last := by
  induction path generalizing s with
  | nil => exact track
  | skip bad _ _ => cases bad
  | @does _ _ _ tag _ _ _ _ _ _ step _ ih =>
    cases tag with
    | none => obtain ⟨_,_,rfl⟩ := step; exact ih track
    | some x =>
      obtain ⟨_,_,rfl,⟨_,act,rec_,effect⟩,_,_,rfl⟩ := step
      cases track with
      | ask _ more =>
        change Track t (Cursor.scan (s.step x.act.tick x.recd) _) _
        rw [act,rec_]
        exact ih (more _ _ _ _ effect)

theorem mark (clock : Bank.Clock H)
    (watch : Watch t (Tree.program t (tasks k H.runs t.1)))
    (past : H.Past t i) (hr : (H.runs t)[i]? = some r)
    (mask : Bank.Mask z) (hit : Touch t r z) :
    ∃ s, Prior H t i s ∧ Mark t z s.mark := by
  obtain ⟨_,script⟩ := H.scripts t
  obtain ⟨_,_,_,_,_,path,node⟩ := script.locate past hr (by rintro rfl; simp [Touch] at hit)
  cases (watch ⟨none,0,0,false⟩).after path with
  | ask check _ => exact ⟨_,prior clock path,check _ _ _ _ node.2.2.2 z mask hit⟩

end Lachesis.SparseAttention.MaskRole

namespace Lachesis.SparseAttention.MaskRole
open Front
variable {k : KLaunch} {t : Thread k}

def Skip (t : Thread k) (r : Rec) := ∀ z, Bank.Mask z → ¬ Touch t r z

def Clear (ls : List (List Loc)) := ∀ l ∈ ls, ∀ c z, Bank.Mask z → sm c z ∉ l

theorem clear {o c n : Nat} (away : o+n ≤ 229376 ∨ 229400 ≤ o) :
    Clear [smBytesAt c o n] := by
  rintro l h u z ⟨lo,hi⟩ hit
  obtain rfl := List.mem_singleton.mp h
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp hit
  have := List.mem_range.mp hj
  have := (Loc.byte.inj eq).2.2
  omega

end Lachesis.SparseAttention.MaskRole
