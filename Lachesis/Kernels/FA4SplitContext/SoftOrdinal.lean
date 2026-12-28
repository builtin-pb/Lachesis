import Kernels.FA4SplitContext.History
import Kernels.FA4SplitContext.CombineForecast

/-! # Dynamic occurrence numbers for synchronization records

Count earlier visits to the same stage and footprint. Every counted
stage is a singleton. The number is defined on the issued record list,
so choosing a simulation witness cannot change it.
-/

namespace Lachesis.FA4SplitContext.Soft.Link
open Front Exec
open Dispatch (Location Record)
variable {c : Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {H : History c S p f a}
  {i j k : Nat} {fp : List Location} {op op' : Op Empty .thread} {e d : H.E}

def bar (v : Val) : Op Empty .thread :=
  .rmw (.strong (.relaxed,.release) .cta) (.bar (64,none) 0 64 1) none v

def update (v : Val) : Op Empty .thread :=
  .rmw (.strong (.relaxed,.release) .cta) (.mb 1 0) (some .ret) v

def indexed (k : Nat) (op : Op Empty .thread) : Bool :=
  let v := op.rv?.getD (.num 0)
  if k = 0 then op == update v else if k = 2 then op == bar v else true

@[simp] theorem indexed_bar (v : Val) : indexed 2 (bar v) = true := by
  change ((bar v == bar v) = true)
  exact beq_self_eq_true _

@[simp] theorem indexed_update (v : Val) : indexed 0 (update v) = true := by
  change ((update v == update v) = true)
  exact beq_self_eq_true _

def mark (k : Nat) (fp : List Location) (r : Record) : Bool :=
  match r.own[k]? with
  | some [.acc b] => b.fp == fp && indexed k b.op
  | _ => false

def sequence (H : History c S p f a) (t : S.Thread) (k : Nat) (fp : List Location)
    (i : Nat) := ((H.runs t).take i).countP (mark k fp)

structure Stage (H : History c S p f a) (t : S.Thread) (i k : Nat) (fp : List Location)
    (op : Op Empty .thread) (e : H.E) : Prop where
  event : H.X.ev e = .own t (t,i) k (.acc ⟨fp,op⟩)
  single : ((H.runs t)[i]?).bind (·.own[k]?) = some [.acc ⟨fp,op⟩]

theorem Stage.name (h : Stage H t i k fp op e)
    {name : H.E → Name S.Thread Location}
    (hn : ∀ x, S.prog.evAt H.runs (name x) = some ((H.X.ev x).mapE name)) :
    name e = .own t i k 0 := by
  obtain ⟨_,j,eq,named,raw⟩ := Prog.own_name hn h.event
  cases eq
  obtain ⟨r,hr,hs⟩ := Option.bind_eq_some_iff.mp h.single
  cases j
  · exact named
  simp [ownAt,hr,hs] at raw

theorem Stage.same (h : Stage H t i k fp op e) (b : Stage H t i k fp op' d) :
    e = d := by
  obtain ⟨_,inj,_,hn,_⟩ := H.graph
  exact inj ((h.name hn).trans (b.name hn).symm)

theorem next_sequence (H : History c S p f a) (t : S.Thread) (k : Nat) (fp : List Location)
    (i : Nat) : sequence H t k fp (i+1) = sequence H t k fp i +
      if ((H.runs t)[i]?).any (mark k fp) then 1 else 0 := by
  rw [sequence,sequence,List.take_add_one,List.countP_append]
  cases (H.runs t)[i]? <;> simp [List.countP_cons]

theorem monotone (H : History c S p f a) (t : S.Thread) (k : Nat) (fp : List Location) :
    Monotone (sequence H t k fp) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [next_sequence]
  exact Nat.le_add_right _ _

theorem Stage.earlier (h : Stage H t i k fp op e) (ok : indexed k op = true) (lt : i < j) :
    sequence H t k fp i < sequence H t k fp j := by
  refine lt_of_lt_of_le ?_ (monotone H t k fp (show i+1 ≤ j from lt))
  obtain ⟨r,hr,hs⟩ := Option.bind_eq_some_iff.mp h.single
  rw [next_sequence,hr]
  simp [mark,hs,ok]

theorem Stage.unique (h : Stage H t i k fp op e) (b : Stage H t j k fp op' d)
    (yes : indexed k op = true) (other : indexed k op' = true)
    (eq : sequence H t k fp i = sequence H t k fp j) : e = d := by
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact ((h.earlier yes lt).ne eq).elim
  · exact h.same b
  exact ((b.earlier other gt).ne eq.symm).elim

end Lachesis.FA4SplitContext.Soft.Link
