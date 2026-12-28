import Kernels.FA4SplitContext.MatrixTensorEnds
import Kernels.FA4SplitContext.MatrixTensorOrigin

/-! # The gate before deallocation and the two sides of every load -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record} {i j k n x m pc : Nat}
  {y : Ev Location} {e : H.E}

def Closing (H : History c S p f a) (t : S.Thread) (i : Nat) :=
  ∃ s u, (H.runs t)[i]? = some (Gate.mark (S.prog.env t) s u true) ∧
    Gate.rank (t.2.2.val/32) (Gate.region s.pc) = 1

theorem Closing.hit (h : Closing H t i) : Gate.Hit H t i 1 := by
  obtain ⟨s,u,hr,rk⟩ := h
  exact ⟨_,_,true,hr,rk,fun _ => rfl⟩

theorem close {s : State} (ht : t.1.val = 1) (step : Next (S.prog.env t) s r z)
    (hr : (H.runs t)[i]? = some r) (small : z.pc < 5309)
    (site : s.pc = 2160) : Closing H t i := by
  have yes : lineAt s.pc = (none,Gate.op true) := by rw [site]; rfl
  have here := (decoded_step H ht step).2.1
  rw [yes] at here
  have can : Can (S.prog.env t) s (Gate.op true) :=
    ⟨.all,.all,_,_,Gate.perform _ (units H ht).1 _ _ _ _⟩
  obtain ⟨u,d,did⟩ := took here rfl (Combine.Control.real step (can.valid here rfl))
  rw [Gate.perform _ (units H ht).1] at did
  split at did <;> cases did
  · exact ⟨s,u,hr,by rw [site]; rfl⟩
  change (S.prog.env t).code.length < 5309 at small
  rw [(code H ht).1,forward.body] at small
  simp at small

def Load (r : Record) : Prop :=
  ∃ us ∈ r.unit, ∃ x i j v,
    (⟨[(some 1,Loc.cell x i j)],.read .weak (.feed .tmem) v⟩ : Access Location Nat .unit) ∈ us

theorem Load.active (h : Load r) (origin : Origin x pc r) : running pc := by
  obtain ⟨us,hu,_,_,_,_,hb⟩ := h
  exact ((origin.unit _ hu _ hb _ _ _ (.head _)).2 _ rfl).2.2.2.1.1

structure Track (H : History c S p f a) (t : S.Thread) (i : Nat) (s : State) : Prop where
  gate : Gate.Standing H t i s
  started : running s.pc → ∃ j < i, Begin H t j
  closed : Gate.region s.pc = 4 → ∃ j < i, Closing H t j
  waited : running s.pc = false → ∀ j < i, 33 ≤ j → ∀ r, (H.runs t)[j]? = some r → Load r →
    ∃ k, j < k ∧ k < i ∧ End H t k

theorem Track.advance (h : Track H t i s) (ht : t.1.val = 1)
    (next : Next (S.prog.env t) s r z) (hr : (H.runs t)[i]? = some r)
    (small : z.pc < 5309) : Track H t (i+1) z := by
  have le := Gate.limit h.gate.body H ht next
  have tr := (routing le).2 _ (decoded_step H ht next).2.2.1
  simp only [transition,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq] at tr
  rcases tr with out|⟨⟨first,last⟩,free⟩
  · omega
  refine ⟨h.gate.advance ht next hr small,?_,?_,?_⟩
  · intro hot
    rcases first with (cold|on_)|⟨start,active⟩
    · rw [cold] at hot; contradiction
    · obtain ⟨j,lt,b⟩ := h.started on_
      exact ⟨_,by omega,b⟩
    exact ⟨_,Nat.lt_succ_self i,enter h.gate ht next hr start active⟩
  · intro end_
    rcases free with (bad|past)|site
    · rw [end_] at bad; contradiction
    · obtain ⟨j,lt,c⟩ := h.closed past
      exact ⟨_,by omega,c⟩
    exact ⟨_,Nat.lt_succ_self i,close ht next hr small site⟩
  intro cold j lt low a ha load
  rcases last with (off|bad)|done
  · rcases (Nat.lt_succ_iff.mp lt).eq_or_lt with rfl|lt
    · cases Option.some.inj (hr.symm.trans ha)
      have on_ := load.active (origin H ht le next)
      rw [off] at on_
      contradiction
    obtain ⟨k,less,early,done⟩ := h.waited off j lt low _ ha load
    exact ⟨_,less,by omega,done⟩
  · rw [cold] at bad; contradiction
  obtain ⟨wait,empty⟩ := leave ht next hr done
  rcases (Nat.lt_succ_iff.mp lt).eq_or_lt with rfl|lt
  · cases Option.some.inj (hr.symm.trans ha)
    obtain ⟨us,hu,_⟩ := load
    rw [empty] at hu
    contradiction
  exact ⟨i,lt,Nat.lt_succ_self i,wait⟩

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Track.advance
