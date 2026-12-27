import Kernels.SparseAttention.MemorySafe
import Kernels.SparseAttention.SafetyCellSource

/-! # Three kinds of prior writes

A single prior writer suffices. In particular, the check stops
at the first initialization of a column in the first row. -/

namespace Lachesis.SparseAttention.Safety
open Front Memory

inductive Region where
  | query (i : Nat)
  | score
  | value (u : Nat)

namespace Region

def columns : Region → Nat → Prop
  | .query i => fun z => Layout.qCol i ≤ z ∧ z < Layout.qCol i+8
  | .score => fun z => 400 ≤ z ∧ z < 464
  | .value u => fun z => 128*u ≤ z ∧ z < 128*u+128

def writer : Region → AsyncOp
  | .query _ => .tcCp true
  | .score => .mma 400 (64,128) true
  | .value u => .mma (128*u) (64,256) true

def covers (a : Region) (c : Nat) (r : Rec) :=
  ∃ (st : List (Access Loc Nat .unit)) (j : Nat), ∃ op fp, r = ⟨[[.issue a.writer]],[st]⟩ ∧ st[j]? = some (⟨fp,op⟩ : Access Loc Nat .unit) ∧
    (∀ h < 128, ∀ z, a.columns z → Loc.cell c h z ∈ fp) ∧
    op.operand? = none ∧ op.writes = true

def acc (r : Rec) := ∃ st ∈ r.unit, ∃ a ∈ st, a.op.operand? = some .acc

def uses (a : Region) (tick : Option MbOp) (r : Rec) :=
  r.unit ≠ [] ∧
    match a with
    | .query _ => r.own[0]? = some [.issue (.mma 400 (64,128) true)]
    | .score =>
      (r.own[0]? = some [.issue a.writer] ∧ acc r) ∨
      (r.own[0]? = some [.issue .commit] ∧ ∃ o p, tick = some (.arrive o p 0) ∧
        229432 ≤ o ∧ o < 229456)
    | .value _ =>
      (r.own[0]? = some [.issue a.writer] ∧ acc r) ∨
      (r.own[0]? = some [.issue .commit] ∧ ∃ o p, tick = some (.arrive o p 0) ∧
        229464 ≤ o ∧ o < 229488)

inductive PriorWrite (a : Region) (c : Nat) : Tree → Prop
  | step {act : Action} {next : Told → Pick → Tree}
      (safe : ∀ m v p r, act.effect m v p r → ¬a.uses act.tick r)
      (rest : ∀ m v p r, act.effect m v p r → ¬a.covers c r → PriorWrite a c (next v p)) :
      PriorWrite a c (.ask act next)

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {c m n i h z : Nat} {q : Tree} {a : Region} {e : Env Nat Loc}
    {r : Rec} {ts : List (Option Tree.Item)} {rs : List Rec} {x : Tree.Item}
    {act : Action} {next : Told → Pick → Tree}

theorem suffix {last : Tree} (h : PriorWrite a c q)
    (path : (Tree.plan e).Path m q rs ts n last) :
    (∃ y ∈ rs, a.covers c y) ∨ PriorWrite a c last := by
  induction path with
  | nil => exact .inr h
  | skip no _ _ => cases no
  | @does m q r tag _ _ rs ts n last step _ ih =>
    have go : ((∃ y ∈ rs, a.covers c y) ∨ PriorWrite a c last) →
        ((∃ y ∈ r :: rs, a.covers c y) ∨ PriorWrite a c last)
        := by exact fun result => result.imp_left (fun ⟨y,hy,h⟩ => ⟨y,List.mem_cons_of_mem r hy,h⟩)
    cases tag with
    | none =>
      obtain ⟨_,rfl,rfl⟩ := step
      exact go (ih h)
    | some z =>
      obtain ⟨_,_,rfl,node,_,rfl,rfl⟩ := step
      cases h with
      | step safe tail =>
        by_cases paid : a.covers c r
        · exact .inl ⟨_,.head _,paid⟩
        exact go (ih (tail _ _ _ _ node.2.2.2 paid))

theorem earlier (h : PriorWrite a c q)
    (path : (Tree.plan e).Path m q rs ts n (.ask act next))
    (node : x.AtNode n act r) (need : a.uses act.tick r) :
    ∃ y ∈ rs, a.covers c y := by
  rcases suffix h path with ok|here
  · exact ok
  cases here with
  | step safe _ => exact (safe _ _ _ _ node.2.2.2 need).elim

theorem prior (he : (k.prog d).Executes H.runs H.X) (col : a.columns z) (lo : h < 128)
    (hit : ∃ y ∈ (H.runs t).take i, a.covers t.1 y) :
    ∃ j < i, ∃ e, UnitOf H e t j a.writer none true ∧ H.X.In e (.cell t.1 h z) := by
  obtain ⟨r,hr,st,u,op,fp,rfl,slot,inside,tag,wr⟩ := hit
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hr
  rw [List.getElem?_take] at hj
  split at hj
  swap
  · contradiction
  obtain ⟨a,ix,head,_,ev,_⟩ := he.unit_events hj
  have hu := ev u _ slot
  refine ⟨j,by assumption,ix u,⟨⟨_,head,by rw [Exec.issueOf,hu]⟩,?_,?_⟩,?_⟩
  · rw [Exec.operand?,Exec.acc?,hu]
    cases op <;> first | exact tag | (cases ‹Lachesis.Use .unit›; exact tag)
  · rw [Exec.Writes,hu,Exec.acc?,hu]
    cases op <;> exact ⟨fun _ => rfl,fun _ => wr⟩
  · rw [Exec.In,Exec.fp,hu]
    exact inside h lo z col

end Region
end Lachesis.SparseAttention.Safety
#print axioms Lachesis.SparseAttention.Safety.Region.prior
