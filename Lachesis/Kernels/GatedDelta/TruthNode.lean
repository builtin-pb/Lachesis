import Kernels.GatedDelta.TruthTold
import Kernels.GatedDelta.Fair
import Kernels.GatedDelta.MeetGood

/-! # The node of a record, and what its lane has done before

A fair path that has counted every meeting has counted every publication of a map too. -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

/-- The registers of an operand that all lanes offer alike. -/
def agreedRegs (i : Instr Nat) : List Nat := match i with
  | .shfl .idx _ _ a (.imm 0) (.imm 31) _ => regsOf [a]
  | .bar b .. => regsOf [b]
  | .alloc a b | .dealloc a b => regsOf [a, b]
  | .tcLd _ _ _ a _ _ | .tcSt _ _ a _ _ _ => regsOf [a]
  | _ => []

/-- Counts that each lane of the output warp loads itself. -/
def countLines : List Nat := [6484, 6485]

theorem args_shared : (List.range Site.length).all (fun p => countLines.contains p || (agreedRegs (line p).2).all shared) = true := by decide +kernel

theorem mem_head {a b : Src Nat} {r : Nat} (h : r ∈ regsOf [a]) : r ∈ regsOf [a, b] := by
  cases a <;> simp [regsOf] at h ⊢ <;> exact .inl h
theorem mem_last {a b : Src Nat} {r : Nat} (h : r ∈ regsOf [b]) : r ∈ regsOf [a, b] := by
  cases a <;> cases b <;> simp [regsOf] at h ⊢ <;> tauto

theorem agreed_form {p : Nat} (h : Site.agreed p = true) : checkedI (line p).2 = true ∧ ∀ (h : Setup k d) (t u : Thread k) (s s' : State), wp u = wp t →
    (∀ r ∈ agreedRegs (line p).2, s.regs r = s'.regs r) → argOf (env k d t) s (line p).2 = argOf (env k d u) s' (line p).2 := by
  have key : ∀ (h : Setup k d) (t u : Thread k) (s s' : State) (a : Src Nat), (∀ r ∈ regsOf [a], s.regs r = s'.regs r) → s.val (env k d t) a = s'.val (env k d u) a := by
    intro h t u s s' a ha
    cases a with
    | reg r => exact ha r (by simp [regsOf])
    | disp r w k => simp only [TState.val]; rw [ha r (by simp [regsOf])]
    | imm n => rfl
    | shared n => simp only [TState.val]; rw [h.window t, h.window u]
  unfold Site.agreed at h
  generalize (line p).2 = i at h ⊢
  split at h
  · exact ⟨rfl, fun h t u s s' _ e => by simp only [argOf]; rw [key h t u s s' _ e]⟩
  · refine ⟨rfl, fun h t u s s' _ e => ?_⟩
    simp only [argOf, TState.barId]; rw [key h t u s s' _ e]
  · refine ⟨rfl, fun h t u s s' _ e => ?_⟩
    simp only [argOf]; rw [key h t u s s' _ (fun r hr => e r (mem_head hr)), key h t u s s' _ (fun r hr => e r (mem_last hr))]
  · refine ⟨rfl, fun h t u s s' _ e => ?_⟩
    simp only [argOf]; rw [key h t u s s' _ (fun r hr => e r (mem_head hr)), key h t u s s' _ (fun r hr => e r (mem_last hr))]
  · exact ⟨rfl, fun _ _ _ _ _ _ _ => rfl⟩
  · exact ⟨rfl, fun h t u s s' _ e => by simp only [argOf]; rw [key h t u s s' _ e]⟩
  · exact ⟨rfl, fun h t u s s' _ e => by simp only [argOf]; rw [key h t u s s' _ e]⟩
  · cases h

namespace History
variable (H : History k d) {t u : Thread k} {i j n : Nat} {r s : Rec}

theorem count_st : ∀ {i : Nat}, i ≤ (H.runs t).length → (H.st t i).meets = meetIndex ((H.runs t).take i)
  | 0, _ => by rw [(H.st_tape t).zero]; rfl
  | i + 1, h => by
    have hr := List.getElem?_eq_getElem (l := H.runs t) (i := i) (by omega)
    have h1 := (next_meets ((H.st_tape t).next hr)).1
    rw [h1, count_st (by omega), List.take_add_one, hr, meetIndex_append]
    simp only [Option.toList_some, meetIndex_cons]
    rfl

/-- A meeting that did not fail has its offer. -/
theorem fine_of (hr : (H.runs t)[i]? = some r) (hm : (line (H.st t i).pc).2.mask.isSome) (hf : r.fails = false) : ∃ l o ins, MeetR r l o ins := by
  have T := H.st_tape t
  have hcd := T.fetch H.setup hr
  have hl := line_is (T.lt H.setup hr)
  rcases T.next hr with hv | hn
  · obtain ⟨g, a, hc, F⟩ := stepFacts hv
    rw [hcd] at hc
    have e := Option.some.inj hc
    rw [e] at hm hl
    have hg : g = none := hl.bare.resolve_right (by rintro ⟨q, rfl⟩; cases hm)
    subst hg
    obtain ⟨o, ins, hx⟩ := F.fires rfl hm
    exact ⟨_, _, _, hx⟩
  · exfalso
    have := Fails.record hn
    rcases this with rfl | ⟨_, _, _, _, rfl⟩
    · cases (show true = false from hf)
    · simp [StepOut.fails, StepOut.fail] at hf

/-- Publications of maps by the first records. -/
noncomputable def turns (t : Thread k) : Nat → Nat
  | 0 => 0
  | i + 1 => turns t i + if Tree.published (H.st t i).pc then 1 else 0

variable {H}

theorem pub_meets (hr : (H.runs t)[i]? = some r) (hp : Tree.published (H.st t i).pc = true) : ∃ l o ins, MeetR r l o ins := by
  refine H.easy_meets hr ?_
  unfold Tree.published at hp
  rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hp
  rcases hp with h | h <;> rw [h] <;> rfl

theorem no_agree {p : Nat} (h : Site.agreed p = true) : Tree.published p = false := by
  by_contra hp
  unfold Tree.published at hp
  rw [Bool.not_eq_false, Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hp
  rcases hp with rfl | rfl <;> exact absurd h (by decide +kernel)

theorem meetR_record {m pc arg : Nat} {ord ok present : Bool} {tail : List (List (Ev Loc))} {u : Told} {pre : List (List (Ev Loc))} {un} :
    MeetR ⟨pre ++ (Tree.meetRecord t m pc arg ord ok tail present u).own, un⟩ (.meet t.1 (wp t) full m) ⟨pc, arg⟩ u.ins :=
  ⟨pre.length, 0, by rw [List.getElem?_append_right le_rfl, Nat.sub_self]; exact Tree.meetRecord_offer ..⟩

/-- What the node of a record says of its meeting. -/
theorem node {i' m : Nat} {a : Action} {next : Told → Pick → Tree} {x : Tree.Item} (hf : Tree.Fair t i' (.ask a next)) (hx : x.AtNode m a r) :
    (a.meets = 0 ∧ ∀ u v, Tree.Fair t i' (next u v)) ∨
    a.meets = 1 ∧ ∃ pc arg, MeetR r (.meet t.1 (wp t) full m) ⟨pc, arg⟩ x.told.ins ∧ ∀ u v, Tree.Fair t (if Tree.published pc then i' + 1 else i') (next u v) := by
  obtain ⟨xm, xa, xu, xp, xr⟩ := x
  obtain ⟨rfl, rfl, rfl, he⟩ := hx
  cases hf with
  | step alone calm sub => exact .inl ⟨alone, sub⟩
  | arg hv room sub => exact .inl ⟨rfl, fun _ _ => sub⟩
  | given ha hy sub => exact .inl ⟨rfl, fun _ _ => sub⟩
  | handle sub => exact .inl ⟨rfl, fun _ _ => sub⟩
  | seed part sub => exact .inl ⟨rfl, fun _ _ => sub⟩
  | edit task field sub => exact .inl ⟨rfl, fun _ _ => sub⟩
  | load lt task sub => exact .inl ⟨rfl, fun _ _ => sub⟩
  | send task sub => exact .inl ⟨rfl, fun _ _ => sub⟩
  | meet own agree ready safe sub =>
    exact .inr ⟨rfl, _, _, by rw [show xr = _ from he]; exact meetR_record (pre := []), sub⟩
  | transfer site ready sub =>
    exact .inr ⟨rfl, _, _, by rw [show xr = _ from he]; exact meetR_record (pre := [_]), fun u v => by rw [no_agree site]; exact sub u v⟩
  | grant site sub =>
    exact .inr ⟨rfl, _, _, by rw [show xr = _ from he.1]; exact meetR_record (pre := []), fun u v => by rw [no_agree site]; exact sub⟩

theorem fair_path {e : Env Nat Loc} : ∀ {pre rest : List Rec} {n m m' i' : Nat} {q q' : Tree} {tags}, (H.runs t).drop n = pre ++ rest →
    (Tree.plan e).Path m q pre tags m' q' → Tree.Fair t i' q → i' ≤ H.turns t n → m' ≤ m + meetIndex pre ∧
      ∃ i'' ≤ H.turns t (n + pre.length), Tree.Fair t i'' q' ∧ (m' = m + meetIndex pre → i' = H.turns t n → i'' = H.turns t (n + pre.length)) := by
  intro pre
  induction pre with
  | nil =>
    intro rest n m m' i' q q' tags _ p hf hle
    cases p with
    | nil => exact ⟨Nat.le_add_right _ _, _, hle, hf, fun _ h => h⟩
    | skip h _ => exact h.elim
  | cons r pre ih =>
    intro rest n m m' i' q q' tags hd p hf hle
    have hr : (H.runs t)[n]? = some r := by
      have : ((H.runs t).drop n)[0]? = some r := by rw [hd]; rfl
      simpa using this
    have hd' : (H.runs t).drop (n + 1) = pre ++ rest := by
      rw [← List.drop_drop, hd]; rfl
    cases p with
    | skip h _ => exact h.elim
    | @does _ _ _ tg m1 q1 _ _ _ _ h p =>
      rw [meetIndex_cons]
      have ln : n + (r :: pre).length = n + 1 + pre.length := by simp only [List.length_cons]; omega
      cases tg with
      | none =>
        obtain ⟨rfl, rfl, rfl⟩ := h
        have no : ¬∃ l o ins, MeetR (⟨[], []⟩ : Rec) l o ins := by rintro ⟨_, _, _, _, _, h⟩; simp at h
        have np : Tree.published (H.st t n).pc = false := by
          by_contra hp; exact no (pub_meets hr (by simpa using hp))
        have e : H.turns t (n + 1) = H.turns t n := by simp [turns, np]
        obtain ⟨h1, z, h5, h6, h2⟩ := ih hd' p hf (by omega)
        rw [ite_eq_right no, ln]
        exact ⟨by omega, z, h5, h6, fun h3 h4 => h2 (by omega) (by omega)⟩
      | some x =>
        obtain ⟨a, next, rfl, hx, -, rfl, rfl⟩ := h
        rcases node hf hx with ⟨h0, sub⟩ | ⟨h1, pc, arg, hm, sub⟩
        · by_cases hm : ∃ l o ins, MeetR r l o ins
          · rw [ite_eq_left hm]
            obtain ⟨h1, z, h5, h6, -⟩ := ih hd' p (sub _ _) (by rw [turns]; omega)
            rw [ln]
            exact ⟨by omega, z, h5, h6, fun h3 => by omega⟩
          · have np : Tree.published (H.st t n).pc = false := by
              by_contra hp; exact hm (pub_meets hr (by simpa using hp))
            have e : H.turns t (n + 1) = H.turns t n := by simp [turns, np]
            obtain ⟨h1, z, h5, h6, h2⟩ := ih hd' p (sub _ _) (by omega)
            rw [ite_eq_right hm, ln]
            exact ⟨by omega, z, h5, h6, fun h3 h4 => h2 (by omega) (by omega)⟩
        · have hs := (H.offer hr hm).2.1
          have e : H.turns t (n + 1) = H.turns t n + if Tree.published pc then 1 else 0 := by rw [turns, ← hs]
          rw [ite_eq_left ⟨_, _, _, hm⟩, ln]
          have sub := sub x.told x.pick
          obtain ⟨h1', z, h5, h6, h2⟩ := ih hd' p sub (by rw [e]; split <;> omega)
          exact ⟨by omega, z, h5, h6, fun h3 h4 => h2 (by omega) (by rw [e]; split <;> omega)⟩

end History
end Lachesis.GatedDelta
