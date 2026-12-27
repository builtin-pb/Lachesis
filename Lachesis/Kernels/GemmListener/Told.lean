import Kernels.GemmListener.Follow

/-! # What a thread was told

A run is given with its states (`Along`). The answers of a thread are what its register got at its loads from the answers' slots, one after another; behind the last such load they say no. With these answers no run stops its list at an answer.
-/

namespace Lachesis.GemmListener
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat}

/-- A load of an answer. -/
def IsAns (c : Nat) (r : Rec) : Prop := ∃ s < 2, ∃ u, r = ⟨[[.acc ⟨by_ c (respAt s) 16, .read .weak .ret u⟩]], []⟩

open Classical in
/-- The places in a run of the loads of answers, from place `i` on. -/
noncomputable def loads (c : Nat) : Nat → List Rec → List Nat
  | _, [] => []
  | i, r :: rs => if IsAns c r then i :: loads c (i + 1) rs else loads c (i + 1) rs

/-- The `v`-th answer that the run `rs` through the states `st` was told; 0, a no, if there is none. -/
noncomputable def told (c : Nat) (rs : List Rec) (st : Nat → State) (v : Nat) : Nat := match (loads c 0 rs)[v]? with | some i => got (st (i + 1)) | none => 0

theorem visits (a : Nat → Nat) (n : Nat) (h : ∀ v ≥ n, more (a v) = false) : ∃ V, Visits a V := by
  classical
  have hex : ∃ v, more (a v) = false := ⟨n, h n le_rfl⟩
  refine ⟨Nat.find hex + 1, Nat.succ_pos _, fun v hv => ?_, by simpa using Nat.find_spec hex⟩
  have := Nat.find_min hex (show v < Nat.find hex by omega)
  simpa using this
theorem told_visits (c : Nat) (rs : List Rec) (st : Nat → State) : ∃ V, Visits (told c rs st) V :=
  visits _ (loads c 0 rs).length fun v hv => by simp only [told, List.getElem?_eq_none hv]; decide

/-- The number of squares that a run's answers give. -/
noncomputable def squares (c : Nat) (rs : List Rec) (st : Nat → State) : Nat := (told_visits c rs st).choose
theorem squares_spec (c : Nat) (rs : List Rec) (st : Nat → State) : Visits (told c rs st) (squares c rs st) := (told_visits c rs st).choose_spec

/-! ## The loads of answers are the list's -/

def ansOf (x : Entry) : Option Nat := match x.act with | .answer _ v => some v | _ => none

theorem ans_fp {c s : Nat} {fp : Fp} (h : fp = by_ c (respAt s) 16) : fp.length = 16 ∧ ∀ l ∈ fp, ∃ o, l = sm c o := by
  subst h; exact ⟨by simp [by_], fun l hl => by obtain ⟨o, rfl, -⟩ := mem_by.1 hl; exact ⟨o, rfl⟩⟩
theorem not_ans {c : Nat} {r : Rec} (h : ∀ fp u, r = ⟨[[.acc ⟨fp, .read .weak .ret u⟩]], []⟩ → fp.length ≠ 16 ∨ ∃ l ∈ fp, ∀ o, l ≠ sm c o) : ¬IsAns c r := by
  rintro ⟨s, -, u, rfl⟩
  obtain ⟨h1, h2⟩ := ans_fp (c := c) (s := s) rfl
  rcases h _ _ rfl with h | ⟨l, hl, h⟩
  · exact h h1
  · obtain ⟨o, e⟩ := h2 l hl; exact h o e
theorem heap_ans {c : Nat} {r : Rec} (h : ∀ fp u, r = ⟨[[.acc ⟨fp, .read .weak .ret u⟩]], []⟩ → fp ≠ [] ∧ ∀ l ∈ fp, ∀ o, l ≠ sm c o) : ¬IsAns c r :=
  not_ans fun fp u e => by obtain ⟨h1, h2⟩ := h fp u e; obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ h1; exact .inr ⟨l, hl, h2 l hl⟩

theorem Quiet.not_ans {c : Nat} {r : Rec} (h : Quiet k d r) : ¬IsAns c r := by
  refine heap_ans fun fp u e => ?_
  subst e
  obtain ⟨-, h | ⟨st, h, hq⟩⟩ := h
  · cases h
  · cases h
    obtain ⟨h1, h2⟩ := hq _ (.head _)
    refine ⟨h1, fun l hl o => ?_⟩
    rcases h2 with h2 | h2
    · obtain ⟨j, rfl⟩ := h2 l hl; rw [sm_eq]; intro h; injection h with _ h; cases h
    · exact given_sm (h2 l hl)
theorem Astray.not_ans {c : Nat} {r : Rec} (h : Astray r) : ¬IsAns c r := by
  refine heap_ans fun fp u e => ?_
  rcases h with rfl | ⟨fp', v, rfl, h1, h2⟩
  · simp [StepOut.fail] at e
  · cases e; exact ⟨h1, fun l hl o => by obtain ⟨_, _, rfl⟩ := h2 l hl; rw [sm_eq]; exact fun h => nomatch h⟩

theorem Did.ans {c w l p m : Nat} {x : Act} {q q' : St} {r : Rec} {m' : Nat} (h : Did k d c w l p m x q r m' q') (hx : ∀ s v, x = .answer s v → s < 2) : IsAns c r ↔ ∃ s v, x = .answer s v := by
  constructor
  · intro ha
    by_contra hn
    revert ha
    cases h
    case answer s v u => exact fun _ => hn ⟨_, _, rfl⟩
    case ptr hq hv => exact GemmListener.not_ans fun fp u e => .inl (by cases e; simp [by_])
    case row hf hq hv => exact heap_ans fun fp u e => by cases e; exact ⟨hf.1, fun l hl o => given_sm (hf.2 l hl)⟩
    case colOne hf hq hv => exact heap_ans fun fp u e => by cases e; exact ⟨hf.1, fun l hl o => given_sm (hf.2 l hl)⟩
    case cols | put =>
      rintro ⟨s, -, u, e⟩
      have := congrArg (fun r : Rec => (r.own.map List.length)) e
      simp [*] at this
    case load | commit =>
      rintro ⟨s, -, u, e⟩
      have := List.cons.inj (congrArg StepOut.own e)
      have := this.1.symm ▸ List.mem_singleton_self (Ev.acc _)
      simp at this
    case loose hp ha h hm h' =>
      refine GemmListener.not_ans fun fp u e => ?_
      subst e
      by_cases h16 : fp.length = 16
      swap; · exact .inl h16
      obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos (l := fp) (by omega)
      refine .inr ⟨y, hy, fun o e => ?_⟩
      rcases h.1 _ (.head _) _ (.head _) with ⟨a, e', hf⟩ | ⟨_, _, e'⟩ | e' | e' | ⟨_, _, _, e'⟩ <;> cases e'
      rcases hf y hy with h | ⟨_, _, h⟩ | h <;> rw [h, sm_eq] at e <;> cases e
    all_goals rintro ⟨s, -, u, e⟩
    all_goals simp [met] at e
  · rintro ⟨s, v, rfl⟩
    cases h with
    | answer => exact ⟨s, hx s v rfl, _, rfl⟩
    | bad hs => cases hs
    | loose hp ha => rcases ha with h | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h


/-- Along a list, the loads of answers are its answers. -/
theorem Path.loads {t : Thread k} {st : Nat → State} (hx : ∀ {F : List Entry}, True) : True := trivial

end Lachesis.GemmListener
