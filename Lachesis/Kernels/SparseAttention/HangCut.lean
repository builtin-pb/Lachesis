import Kernels.SparseAttention.HangOrder
import Kernels.SparseAttention.HangWarp
import Kernels.SparseAttention.HangTurn
import Kernels.SparseAttention.HangProgram
import Kernels.SparseAttention.AtTick

/-! # The records corresponding to the checkpoints already taken

A checkpoint's rank fixes both the meeting number and named barrier
turn before its instruction. These counts can be recovered separately
on each lane, without assuming the stopped lanes took equal paths. -/

namespace Lachesis.SparseAttention.Progress
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {i m n a : Nat} {ps qs : List Point} {x : Point} {r : Rec} {act : Action}
  {pt : Option Point}

def prior (n : Nat) (ps : List Point) := ps.filter fun x => decide (x.rank < n)

theorem prior_split (eq : itinerary H t = ps ++ x :: qs) : prior x.rank (itinerary H t) = ps := by
  have ord := ordered H t
  rw [eq,List.pairwise_append] at ord
  rw [eq,prior,List.filter_append]
  have less := ord.2.2
  have gt := (List.pairwise_cons.mp ord.2.1).1
  rw [List.filter_eq_self.mpr (fun y hy => decide_eq_true (less y hy x (.head _)))]
  rw [List.filter_eq_nil_iff.mpr (by
    intro y hy
    simp only [decide_eq_true_eq]
    rcases List.mem_cons.mp hy with rfl | tail
    · exact lt_irrefl _
    · exact not_lt_of_ge (gt _ tail).le)]
  simp

noncomputable def index (H : History k d) (t : Thread k) (n : Nat) :=
  calls (prior n (itinerary H t))

noncomputable def cycle (H : History k d) (t : Thread k) (n : Nat) (b : Bar) :=
  (bells b (prior n (itinerary H t))).length

structure Witness (H : History k d) (t : Thread k) (i : Nat) (x : Point) : Prop where
  tick : ∀ op, x.kind.op = some op → H.AtTick t i op
  turn : ∀ b, Named.turn (H.runs t) t.1 b i = cycle H t x.rank b
  effect : ∃ r, (H.runs t)[i]? = some r ∧ Emission t (index H t x.rank) r (some x.kind)

structure Cut (H : History k d) (t : Thread k) (i m : Nat) (ps : List Point) : Prop where
  clock : m = calls ps
  count : ∀ b, Named.turn (H.runs t) t.1 b i = (bells b ps).length
  served : ∀ x ∈ ps, ∃ j, H.Here t j ∧ Witness H t j x

theorem Cut.initial (H : History k d) (t : Thread k) : Cut H t 0 0 [] :=
  ⟨rfl,fun _ => rfl,by simp⟩

theorem Cut.quiet (c : Cut H t i m ps) (hr : (H.runs t)[i]? = some ⟨[],[]⟩) :
    Cut H t (i+1) m ps := by
  refine ⟨c.clock,fun b => ?_,c.served⟩
  exact (Named.no_turn hr (fun _ _ h => by cases h.1)).trans (c.count b)

theorem Cut.witness (c : Cut H t i m ps) (eq : itinerary H t = ps ++ x :: qs)
    (hr : (H.runs t)[i]? = some r) (he : Emission t m r (some x.kind))
    (tick : ∀ op, x.kind.op = some op → H.AtTick t i op) : Witness H t i x := by
  have before := prior_split eq
  refine ⟨tick,fun b => ?_,r,hr,?_⟩
  · rw [cycle,before]; exact c.count b
  · rw [index,before,← c.clock]; exact he

theorem Cut.step (c : Cut H t i m ps) (eq : itinerary H t = ps ++ (pt.toList ++ qs))
    (hr : (H.runs t)[i]? = some r) (here : H.Here t i) (rule : Rule t m act pt)
    (he : Emission t m r (pt.map Point.kind))
    (tick : ∀ op, act.tick = some op → H.AtTick t i op) :
    Cut H t (i+1) (m+act.meets) (ps ++ pt.toList) := by
  refine ⟨?_,fun b => ?_,?_⟩
  · rw [Course.calls_append,calls_one,rule.meets,c.clock]
  · rw [Emission.turn hr he,c.count,bells_append,List.length_append]
  intro y hy
  rcases List.mem_append.mp hy with h | h
  · exact c.served y h
  cases pt with
  | none => cases h
  | some x =>
    obtain rfl := List.mem_singleton.mp h
    exact ⟨i,here,c.witness eq hr he (fun op ho => tick op (rule.tick.trans ho))⟩

end Lachesis.SparseAttention.Progress
#print axioms Lachesis.SparseAttention.Progress.Cut.step
