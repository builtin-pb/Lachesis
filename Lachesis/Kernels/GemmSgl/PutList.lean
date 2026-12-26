import Kernels.GemmSgl.QuarterBuffers
import Kernels.GemmSgl.AnswersList

/-! # Where on a storing thread's list it is told the numbers that it stores -/

namespace Lachesis.GemmSgl.Put
open Front Quarter

variable {k : KLaunch} {c w l W : Nat} {a : Nat → Nat} {V v q : Nat} {x : Entry}

/-- The columns of the block's 128 that lie in the result, as the text sees it. -/
def InCol (k : KLaunch) (c : Nat) (a : Nat → Nat) (v s : Nat) : Prop := Low (ownRow k c a v) (M k) ∧ Low2 s ((N k + (2 ^ 32 - firstCol k c a v)) % 2 ^ 32)

/-- Where a thread is told a number, and which of its actions count. -/
def Tells (k : KLaunch) (c w l : Nat) (a : Nat → Nat) (V : Nat) (x : Entry) : Prop := match x.act with
  | .tcld _ => ∃ v < V, ∃ q < 4, On v (ldL q) x
  | .row _ => ∃ v < V, On v 1190 x
  | .colOne _ => ∃ v < V, On v 1199 x
  | .put _ _ _ own => ∃ v < V, x.v = v + 1 ∧ own = isRow k c a v (32 * (w - 4) + l)
  | .stage _ own => ∃ v < V, x.v = v + 1 ∧ (InCol k c a v (32 * (w - 4) + l) → own = true)
  | _ => True

/-- What holds of every entry of a list that is written out, one by one. -/
local macro "each" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, List.forall_mem_map, List.mem_range, Ans.all_loop, Ans.all_ite, List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and, Tells, $ls,*]))

theorem tells_visit (hv : v < V) : ∀ x ∈ visit k c w l W a v, Tells k c w l a V x := by
  unfold visit
  split
  · unfold loading load1 reading; each []
  split
  · unfold listening hear1 reading; dsimp only; each []
  split
  · unfold asking reading; each []
  split
  · unfold multiplying mul1 reading; dsimp only; split <;> each []
  split
  · refine forall_storing (fun m => by unfold reading; each []) (fun m => ?_) (fun m => ?_) (fun q hq m => ?_) (fun q hq m x h => ?_) fun q hq m => ?_
    · unfold scaleRow; split <;> each []
      exact ⟨v, hv, rfl, rfl, rfl⟩
    · unfold scaleCol; split <;> each []
      · exact ⟨⟨v, hv, rfl, rfl, rfl⟩, v, hv, rfl⟩
      · rename_i hn; exact ⟨v, hv, rfl, fun h => (hn h).elim⟩
    · unfold taken; dsimp only; each []; exact ⟨v, hv, q, hq, rfl, rfl, rfl⟩
    · obtain ⟨n, -, rfl⟩ := List.mem_map.1 h; exact ⟨v, hv, rfl, rfl⟩
    · unfold copied; dsimp only; each []
  · each []

theorem tells (h : x ∈ acts k c w l W a V) : Tells k c w l a V x := by
  rcases Ans.parts h with h | h | ⟨v, hv, h⟩ | h
  · suffices ∀ x ∈ opening k c w l W, Tells k c w l a V x from this _ h
    unfold opening setUp initFence op; each []
  · suffices ∀ x ∈ before w, Tells k c w l a V x from this _ h
    unfold before op; split
    · each []
    split <;> each []
  · exact tells_visit hv _ h
  · suffices ∀ x ∈ closing k c w V, Tells k c w l a V x from this _ h
    unfold closing; dsimp only; split
    · each []
    split
    · each []
    split
    · split <;> each []
    · each []

/-- **What a storing thread is told in square `v`**: a quarter's sums; its row's scale, if its row is one of the result's; its column's, if that is; and the scales of a quarter's columns, four at a time. -/
theorem in_told (hv : v < V) (hw : 4 ≤ w) :
    (∀ q < 4, ∃ x ∈ acts k c w l W a V, Sits v (ldL q) (.tcld ((w - 4) * 2 ^ 21 + 128 * (v % 4) + 32 * q)) x) ∧
    (isRow k c a v (32 * (w - 4) + l) = true → ∃ x ∈ acts k c w l W a V, Sits v 1190 (.row (ownRow k c a v + (32 * (w - 4) + l))) x) ∧
    (InCol k c a v (32 * (w - 4) + l) → ∃ x ∈ acts k c w l W a V, Sits v 1199 (.colOne (firstCol k c a v + (32 * (w - 4) + l))) x) ∧
    ∀ q < 4, ∀ n < 8, ∃ x ∈ acts k c w l W a V, Sits v (scL q n) (.cols (8 * q + n)) x := by
  obtain ⟨-, hr, hc, hq⟩ := in_storing (k := k) (c := c) (w := w) (l := l) (v := v) (a := a)
  have sit {i m : Nat} {A : Act} (h : ⟨v + 1, 0, i, m, A, false⟩ ∈ storing k c w l a v) : ∃ x ∈ acts k c w l W a V, Sits v i A x := ⟨_, of_storing hv hw h, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨fun q h4 => ?_, fun h => ?_, fun h => ?_, fun q h4 n hn => ?_⟩
  · obtain ⟨⟨m, h⟩, -⟩ := hq q h4
    exact sit (h _ (List.mem_append_left _ (List.mem_append_right _ (.head _))))
  · unfold scaleRow at hr; rw [ite_eq_left h] at hr; exact sit (hr _ (.head _))
  · unfold InCol at h; unfold scaleCol at hc; rw [ite_eq_left h] at hc; exact sit (hc _ (.head _))
  · obtain ⟨⟨m, h⟩, -⟩ := hq q h4
    exact sit (h _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨n, List.mem_range.2 hn, rfl⟩)))))

end Lachesis.GemmSgl.Put
