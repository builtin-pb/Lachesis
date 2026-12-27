import Kernels.SparseAttention.GuideProgram
import Kernels.SparseAttention.Soft
import Kernels.SparseAttention.AtTick
import Kernels.SparseAttention.HangPath

/-! # The proxy fences around a probability vector

A group of four writes at stage zero identifies one vector. While
publishing the vector there is no second stage, hence no mbarrier
passage. Between the final proxy fence and the release there is no
vector. Silent instructions preserve either fact. -/

namespace Lachesis.SparseAttention.Memory.Publication
open Front

inductive State where
  | start
  | writing
  | sending

def Four (r : Rec) : Prop := ∃ st, r.own[0]? = some st ∧ st.length = 4 ∧
  ∃ fp v, Ev.acc ⟨fp,.write .weak v⟩ ∈ st
def Proxy (r : Rec) : Prop := r.own = [[.fence (.proxy (.sp .shared))]]

def Allows : State → Rec → Prop
  | .start, _ => True
  | .writing, r => r.own[1]? = none
  | .sending, r => ¬Four r

structure Rule (s z : State) (a : Action) : Prop where
  vector : ∀ m u v r, a.effect m u v r → Four r → s = .writing
  release : ∀ i n, a.tick = some (.arrive 229552 i n) → s = .sending
  after : z ≠ .start → ∀ m u v r, a.effect m u v r → Proxy r ∨ s = z ∧ Allows z r

inductive Checks : State → Tree → Prop
  | done : Checks .start .done
  | ask {s z : State} {a : Action} {next : Told → Pick → Tree}
      (rule : Rule s z a) (more : ∀ u v, Checks z (next u v)) : Checks s (.ask a next)

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {s z : State} {m n i j : Nat} {q last : Tree}
    {rs : List Rec} {ts : List (Option Tree.Item)} {r : Rec} {a : Action}

def Seen (H : History k d) (t : Thread k) (i : Nat) (s : State) : Prop :=
  s ≠ .start → ∃ l < i, ∃ r, (H.runs t)[l]? = some r ∧ Proxy r ∧
    ∀ j, l ≤ j → j < i → ∀ r, (H.runs t)[j]? = some r → Allows s r

private theorem next (h : Seen H t i s) (hr : (H.runs t)[i]? = some r)
    (keep : z ≠ .start → Proxy r ∨ s = z ∧ Allows z r) : Seen H t (i+1) z := by
  intro ne
  rcases keep ne with fence|⟨rfl,allowed⟩
  · refine ⟨i,by omega,r,hr,fence,?_⟩
    intro j lo hi v hv
    obtain rfl : j = i := by omega
    obtain rfl := Option.some.inj (hv.symm.trans hr)
    unfold Proxy at fence
    cases z <;> simp [Allows,Four,fence]
  obtain ⟨l,lt,v,hv,proxy,span⟩ := h ne
  refine ⟨l,by omega,v,hv,proxy,?_⟩
  intro j lo hi y hy
  rcases (show j ≤ i by omega).eq_or_lt with rfl|lt
  · obtain rfl := Option.some.inj (hy.symm.trans hr)
    exact allowed
  exact span j lo lt _ hy

private theorem pass (h : Seen H t i s) (ch : Checks s q)
    (path : (Tree.plan (env k d t)).Path m q rs ts n last)
    (read : ∀ j r, rs[j]? = some r → (H.runs t)[i+j]? = some r) :
    ∃ z, Seen H t (i+rs.length) z ∧ Checks z last := by
  induction path generalizing i s with
  | nil => exact ⟨_,h,ch⟩
  | skip bad _ _ => cases bad
  | @does m q r tag f tail rs ts n last step _ ih =>
    have hr := read 0 r rfl
    have rest : ∀ j y, rs[j]? = some y → (H.runs t)[i+1+j]? = some y := by
      intro j y hy
      rw [show i+1+j = i+(j+1) by omega]
      exact read (j+1) y hy
    rw [show i+(r::rs).length = i+1+rs.length by simp;omega]
    cases tag with
    | none =>
      obtain ⟨rfl,rfl,rfl⟩ := step
      refine ih (next h hr (z := s) (fun _ => .inr ⟨rfl,?_⟩)) ch rest
      cases s <;> simp [Allows,Four]
    | some x =>
      obtain ⟨_,next_,rfl,node,_,rfl,rfl⟩ := step
      cases ch with
      | ask rule more =>
        exact ih (next h hr fun nz => rule.after nz _ _ _ _ node.2.2.2) (more _ _) rest

theorem through {tail : Told → Pick → Tree} (check : Checks .start q)
    (path : (Tree.plan (env k d t)).Path 0 q ((H.runs t).take i) ts m (.ask a tail))
    (len : i ≤ (H.runs t).length) :
    ∃ s z, Seen H t i s ∧ Rule s z a := by
  obtain ⟨s,h,c⟩ := pass (H := H) (i := 0) (fun bad => (bad rfl).elim) check path
    (by
      intro j r hj
      rw [List.getElem?_take] at hj
      rw [Nat.zero_add]
      split at hj
      · exact hj
      · contradiction)
  rw [List.length_take,min_eq_left len,Nat.zero_add] at h
  cases c with
  | ask rule _ => exact ⟨_,_,h,rule⟩

end Lachesis.SparseAttention.Memory.Publication
#print axioms Lachesis.SparseAttention.Memory.Publication.through
