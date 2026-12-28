import Kernels.SpeculativeTree.FinePhaseFetch
import Kernels.SpeculativeTree.FinePhasePrior
import Kernels.SpeculativeTree.FinePhaseTransfers

/-! # Recording the queried words of an execution plan

The current phase dictates which copy supplies a reused slot. This
classification also applies to the preferred record at the cut, before
its return value has been justified. -/

namespace Lachesis.SpeculativeTree.Fine
open Front
open CoarseStage (crossing source slot)
open FinalShared (bytes dynName)

variable {S : Launches} {x : Batch} {t : S.Thread}
  {y m i j n : Nat} {r : Record} {a : Access Location Empty .thread}

inductive Answer (x : Batch) (t : S.Thread) (y m : Nat) : List Location → Nat → Prop
  | shared {fp v} (h : Fetch x t y m fp v) : Answer x t y m fp v
  | minimum (h : 2 < m) (high : ∀ c, crossing x t.2.1.val = some c → 8 < m) :
      Answer x t y m (bytes t dynName 2048) (index x t.2.1.val)
  | argument {p : Var} {j : Nat} (h : S.launches[t.1].d.params[j]? = some p) :
      Answer x t y m (paramBytes (S:=S) t.1 p 0 p.size) (S.launches[t.1].ℓ.arg j)
  | metadata {i : Nat} (h : i < 3) :
      Answer x t y m (arrayBytes (S:=S) S.launches[t.1].ℓ x t .metadata
        (8*(3*t.2.1.val+i)) (if i = 1 then 4 else 8))
        (source x t.2.1.val .metadata (3*t.2.1.val+i))
  | coin : Answer x t y m (arrayBytes (S:=S) S.launches[t.1].ℓ x t .finalCoin
      (4*t.2.1.val) 4) (x.coin t.2.1.val x.nodes)
  | plane {s} (h : t.2.2.val < x.chunks) (hs : s < 3) :
      Answer x t y m (arrayBytes (S:=S) S.launches[t.1].ℓ x t
        (if s < 2 then .sums else .valid) (4*slot x t.2.1.val s t.2.2.val) 4)
        (CoarseStage.plane x t.2.1.val s t.2.2.val)
  | token {v : Tensor} {z : Nat} (h : z < x.vocab) (hv : v = .target ∨ v = .draft) :
      Answer x t y m (arrayBytes (S:=S) S.launches[t.1].ℓ x t v
        (4*(Chunk.row x t.2.1.val*x.vocab+z)) 4) (Chunk.token x t.2.1.val v z)

def Needed (a : Access Location Empty .thread) : Prop :=
  a.op.reads ∧ ¬a.op.writes ∧ (Chunk.LocalByte a ∨ ∃ v, a.op = .read .weak .ret v)

def Input (x : Batch) (t : S.Thread) (y m : Nat) (test : Record → Prop) (r : Record)
    (a : Access Location Empty .thread) (early : Prop) :=
  early ∧ test r ∧ ∃ v, a.op = .read .weak .ret (.num v) ∧ Answer x t y m a.fp v

def Indexed (x : Batch) (t : S.Thread) (y cut : Nat) (phase : Nat → Nat) (p : Plan) :=
  ∀ ⦃i r⦄, (i,r) ∈ p.events → i ≤ cut →
    ∀ ⦃a : Access Location Empty .thread⦄, Ev.acc a ∈ r.own.flatten → Needed a →
      Input x t y (phase i) (p.allow i) r a (i < p.count)

variable {p : Plan} {cut : Nat} {phase : Nat → Nat}
  {ok : Record → Prop} {rs : List (Nat × Record)}

def Section (x : Batch) (t : S.Thread) (y m n : Nat) (ok : Record → Prop)
    (rs : List (Nat × Record)) :=
  ∀ ⦃i r⦄, (i,r) ∈ rs → ∀ ⦃a : Access Location Empty .thread⦄,
    Ev.acc a ∈ r.own.flatten → Needed a → Input x t y m ok r a (i < n)

theorem Indexed.add (h : Indexed x t y cut phase p)
    (s : Section x t y m n ok rs)
    (time : ∀ i, p.count ≤ i → i < p.count+n → i ≤ cut → phase i = m) :
    Indexed x t y cut phase (p.add n ok rs) := by
  intro i r hr hi a ha needed
  simp only [Plan.add,History.Route.extend]
  rcases Plan.mem_add.mp hr with prev|⟨j,here,rfl⟩
  · obtain ⟨lt,rst⟩ := h prev hi ha needed
    rw [ite_eq_left lt]
    exact ⟨by omega,rst⟩
  obtain ⟨lt,rst⟩ := s here ha needed
  rw [time _ (by omega) (by omega) hi,ite_eq_right (by omega)]
  exact ⟨by omega,rst⟩

theorem Indexed.silent (h : Indexed x t y cut phase p)
    (s : ∀ ⦃i r⦄, (i,r) ∈ rs → ∀ ⦃a : Access Location Empty .thread⦄,
      Ev.acc a ∈ r.own.flatten → Needed a → False) :
    Indexed x t y cut phase (p.add n ok rs) := by
  intro i r hr hi a ha need
  rcases Plan.mem_add.mp hr with prev|⟨j,here,_⟩
  · obtain ⟨lt,rst⟩ := h prev hi ha need
    simp only [Plan.add,History.Route.extend,lt,↓reduceIte]
    exact ⟨by omega,rst⟩
  exact (s here ha need).elim

end Lachesis.SpeculativeTree.Fine
