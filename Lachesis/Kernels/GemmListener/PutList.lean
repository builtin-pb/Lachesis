import Kernels.GemmListener.QuarterBuffers
import Kernels.GemmListener.AnswersList

/-! # Where on a storing thread's list it is told the numbers that it stores -/

namespace Lachesis.GemmListener.Put
open Front Quarter

variable {k : KLaunch} {c w l W : Nat} {a : Nat → Nat} {V v q : Nat} {x : Entry}

/-- The lines at which a thread loads a quarter's sums, its row's scale and its column's. -/
def ldL (q : Nat) : Nat := [1425, 1535, 1646, 1757].getD q 0
def rowL (k : KLaunch) : Nat := if field k 1288 1 = 1 then 1353 else 1247
def colL (k : KLaunch) : Nat := if field k 1304 1 = 1 then 1365 else 1356

/-- The columns of the block's 128 that lie in the result, as the text sees it. -/
def InCol (k : KLaunch) (c : Nat) (a : Nat → Nat) (v s : Nat) : Prop := Low (ownRow k c a v) (M k) ∧ Low2 s ((N k + (2 ^ 32 - firstCol k c a v)) % 2 ^ 32)

/-- Where a thread is told a number, and which of its actions count. -/
def Tells (k : KLaunch) (c w l : Nat) (a : Nat → Nat) (V : Nat) (x : Entry) : Prop := match x.act with
  | .tcld _ => ∃ v < V, ∃ q < 4, On v (ldL q) x
  | .row _ => ∃ v < V, On v (rowL k) x
  | .colOne _ => ∃ v < V, On v (colL k) x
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
  · unfold storing scales scaled copied reading; dsimp only
    each []
    have ld {q m : Nat} {A : Act} (hq : q < 4) : ∃ v' < V, ∃ q' < 4, On v' (ldL q') ⟨v + 1, 0, ldL q, m, A, false⟩ := ⟨v, hv, q, hq, rfl, rfl, rfl⟩
    have own : ∃ v' < V, v + 1 = v' + 1 ∧ isRow k c a v (32 * (w - 4) + l) = isRow k c a v' (32 * (w - 4) + l) := ⟨v, hv, rfl, rfl⟩
    have row {m : Nat} : ∀ x ∈ scaleRow k c w l a v m, Tells k c w l a V x := by
      unfold scaleRow; split
      · split <;> each []
        exact ⟨v, hv, rfl, rfl, by simp [rowL, *]⟩
      · each []; exact ⟨v, hv, rfl, rfl, by simp [rowL, *]⟩
    have col {m : Nat} : ∀ x ∈ scaleCol k c w l a v m, Tells k c w l a V x := by
      unfold scaleCol; split
      · split <;> each []
        · exact ⟨⟨v, hv, rfl, rfl, by simp [colL, *]⟩, v, hv, rfl⟩
        · rename_i hn; exact ⟨v, hv, rfl, fun h => (hn h).elim⟩
      · each []; exact ⟨v, hv, rfl, rfl, by simp [colL, *]⟩
    and_intros
    exacts [row, col, ld (q := 0) (by decide), fun _ _ => own, ld (q := 1) (by decide), fun _ _ => own, ld (q := 2) (by decide), fun _ _ => own, ld (q := 3) (by decide), fun _ _ => own]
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

/-- Finds a part of `storing` in it. -/
local macro "here" : tactic => `(tactic| (rename_i x hx; (try simp +zetaDelta only at hx); unfold storing; simp only [List.mem_append]; simp only [hx, true_or, or_true]))

/-- **What a storing thread is told in square `v`**: a quarter's sums; its row's scale, if its row is one of the result's; its column's, if that is, or the one of all; and, if each column has its own, the scales of a quarter's columns, four at a time. -/
theorem in_told (hv : v < V) (hw : 4 ≤ w) :
    (∀ q < 4, ∃ x ∈ acts k c w l W a V, Sits v (ldL q) (.tcld ((w - 4) * 2 ^ 21 + 128 * (v % 4) + 32 * q)) x) ∧
    (Low (ownRow k c a v + (32 * (w - 4) + l)) (M k) → ∃ x ∈ acts k c w l W a V, Sits v (rowL k) (.row (if field k 1288 1 = 1 then ownRow k c a v + (32 * (w - 4) + l) else 0)) x) ∧
    (InCol k c a v (32 * (w - 4) + l) ∨ field k 1304 1 ≠ 1 → ∃ x ∈ acts k c w l W a V, Sits v (colL k) (.colOne (if field k 1304 1 = 1 then firstCol k c a v + (32 * (w - 4) + l) else 0)) x) ∧
    (field k 1304 1 = 1 → ∀ q < 4, ∀ n < 8, ∃ x ∈ acts k c w l W a V, Sits v (scL q + n) (.cols (8 * q + n)) x) := by
  let m := if field k 1304 1 = 1 then m0 w + 1 + v * meets4 k + 1 else m0 w + 1 + v * meets4 k
  have hL {q m i i' i'' : Nat} (hs : ∀ x ∈ scaled k c w l a v q m i i' i'', x ∈ storing k c w l a v) (hi : i = ldL q) : ∃ x ∈ acts k c w l W a V, Sits v (ldL q) (.tcld ((w - 4) * 2 ^ 21 + 128 * (v % 4) + 32 * q)) x := by
    unfold scaled at hs
    exact ⟨_, of_storing hv hw (hs _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (.head _)))))), rfl, rfl, hi, rfl, rfl⟩
  have hS (hf : field k 1304 1 = 1) {q m i n : Nat} (hn : n < 8) (hs : ∀ x ∈ scales k v q m i, x ∈ storing k c w l a v) (hi : i = scL q) : ∃ x ∈ acts k c w l W a V, Sits v (scL q + n) (.cols (8 * q + n)) x := by
    unfold scales at hs; rw [ite_eq_left hf] at hs
    exact ⟨_, of_storing hv hw (hs _ (List.mem_map.2 ⟨n, List.mem_range.2 hn, rfl⟩)), rfl, rfl, by rw [hi], rfl, rfl⟩
  refine ⟨fun q hq => ?_, fun h => ?_, fun h => ?_, fun hf q hq n hn => ?_⟩
  · obtain rfl | rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    · exact hL (m := m) (i := 1425) (i' := 1506) (i'' := 1513) (fun _ _ => by here) rfl
    · exact hL (m := m + 3) (i := 1535) (i' := 1616) (i'' := 1623) (fun _ _ => by here) rfl
    · exact hL (m := m + 6) (i := 1646) (i' := 1727) (i'' := 1734) (fun _ _ => by here) rfl
    · exact hL (m := m + 9) (i := 1757) (i' := 1844) (i'' := 1851) (fun _ _ => by here) rfl
  · have hs : ∀ x ∈ scaleRow k c w l a v (m0 w + 1 + v * meets4 k), x ∈ storing k c w l a v := fun _ _ => by here
    unfold scaleRow at hs
    by_cases hf : field k 1288 1 = 1
    · simp only [hf, h, ↓reduceIte, rowL] at hs ⊢; exact ⟨_, of_storing hv hw (hs _ (.head _)), rfl, rfl, rfl, rfl, rfl⟩
    · simp only [hf, ↓reduceIte, rowL] at hs ⊢; exact ⟨_, of_storing hv hw (hs _ (.head _)), rfl, rfl, rfl, rfl, rfl⟩
  · have hs : ∀ x ∈ scaleCol k c w l a v (m0 w + 1 + v * meets4 k), x ∈ storing k c w l a v := fun _ _ => by here
    unfold scaleCol at hs
    by_cases hf : field k 1304 1 = 1
    · have h := h.resolve_right (not_not_intro hf)
      unfold InCol at h
      simp only [hf, h, and_self, ↓reduceIte, colL] at hs ⊢; exact ⟨_, of_storing hv hw (hs _ (.head _)), rfl, rfl, rfl, rfl, rfl⟩
    · simp only [hf, ↓reduceIte, colL] at hs ⊢; exact ⟨_, of_storing hv hw (hs _ (.head _)), rfl, rfl, rfl, rfl, rfl⟩
  · obtain rfl | rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    · exact hS hf hn (m := m) (i := 1412) (fun _ _ => by here) rfl
    · exact hS hf hn (m := m + 3) (i := 1525) (fun _ _ => by here) rfl
    · exact hS hf hn (m := m + 6) (i := 1636) (fun _ _ => by here) rfl
    · exact hS hf hn (m := m + 9) (i := 1747) (fun _ _ => by here) rfl

end Lachesis.GemmListener.Put
