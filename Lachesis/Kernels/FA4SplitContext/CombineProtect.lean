import Kernels.FA4SplitContext.CombineDefined

/-! # A register proof up to a given store

The property concerns any visit to the store. The parts of the control
graph that leave the address registers alone can be skipped in full,
including back edges. This needs neither progress nor a loop bound.
-/

namespace Lachesis.FA4SplitContext.Combine.Control
open Front Flow

variable {L : Type} {e : Env Reg L} {s z : State} {r : StepOut L}
  {target pc hi W : Nat} {P : State → Prop} {b b' : Regs}

def Safe (e : Env Reg L) (target : Nat) (P : State → Prop) (s : State) :=
  ∀ ⦃rs z⦄, Issues e s rs z → z.pc = target → P z

def Proves (e : Env Reg L) (target : Nat) (P : State → Prop) (pc : Nat) (b : Regs) :=
  ∀ ⦃s : State⦄, s.pc = pc → Knows s b → Has s → Safe e target P s

structure Text (e : Env Reg L) (target : Nat) (W : Nat) : Prop where
  code : OfText e combine.line 567 W
  size : e.code.length = 569
  goal : target = 322 ∨ target = 564

theorem real (h : Next e s r z) (exists_ : ∃ q y, Valid e s q y) : Valid e s r z := by
  rcases h with h|h
  · exact h
  obtain ⟨q,y,hv⟩ := exists_
  cases h with
  | error _ _ stuck | unset _ stuck => exact (stuck q y hv).elim

private theorem impossible (h : Next e s r z) (eq : s.pc = e.code.length) : False := by
  rcases h with h|h
  · simp [Valid,eq] at h
  cases h with
  | error _ line | unset line => simp [eq] at line

private noncomputable def segment (lo hi tgt : Nat) (rs : List Nat) (pc : Nat) : Bool :=
  let i := (combine.line pc).2
  supported i && !i.dsts.any (rs.contains ·) &&
    (targets pc 569 i).all (fun j => (lo ≤ j && j ≤ hi || tgt < j) && (j ≤ 566 || j = 569) &&
      (pc < 310 || 310 ≤ j))

noncomputable def zone (lo hi tgt : Nat) (rs : List Nat) :=
  decide (19 ≤ lo ∧ lo ≤ hi ∧ hi ≤ tgt) &&
    (List.range' lo (hi-lo)).all (segment lo hi tgt rs)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem escapes :
    ∀ n ∈ [322,564], (List.range' (n+1) (565-n)).all (segment (n+1) 566 n []) = true := by
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

variable (T : Text e target W)
include T

theorem after (big : target < s.pc) (legal : s.pc ≤ 566 ∨ s.pc = 569) :
    Safe e target P s := by
  intro rs
  induction rs generalizing s with
  | nil =>
    rintro z rfl h
    omega
  | cons r rs ih =>
    rintro z ⟨y,v,tail⟩ eq
    rcases legal with bound|end_
    · by_cases top : s.pc = 566
      · have line : e.code[s.pc]? = some (none,.exit) := by rw [top]; exact T.code.code rfl
        have step := real v (by
          refine ⟨⟨[[.exit]],[]⟩,{s with pc:=e.code.length},?_⟩
          unfold Valid; rw [line]; exact ⟨.all,.all,rfl⟩)
        obtain ⟨_,_,st⟩ := took line rfl step
        cases st
        exact ih (by change target < e.code.length; rw [T.size]; have := T.goal; omega) (.inr T.size) tail eq
      have check := List.all_eq_true.mp (escapes target (by simpa using T.goal)) s.pc
        (List.mem_range'_1.mpr (by have := T.goal; omega))
      simp only [segment,Bool.and_eq_true] at check
      have line := T.code.code (pc:=s.pc) (Nat.blt_eq.mpr (by omega))
      have member := (edge check.1.1 line v).1
      rw [T.size] at member
      have ok := List.all_eq_true.mp check.2 _ member
      simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
      exact ih (by omega) ok.1.2 tail eq
    exact (impossible v (end_.trans T.size.symm)).elim

omit T in
theorem has_after (hz : 310 ≤ z.pc) : Has z := by
  intro d hd
  simp [need,not_lt.mpr hz] at hd

omit T in
theorem sel (eq : Keeps b b') (next : Proves e target P pc b') : Proves e target P pc b :=
  fun _ pc' kn => next pc' fun _ _ hx => kn (eq.lookup hx)

omit T in
theorem use {d : Nat} (bit : (need pc).testBit d)
    (next : ∀ v, Proves e target P pc ((d,v)::b)) :
    Proves e target P pc b := by
  intro s eq kn has
  obtain ⟨v,hv⟩ := has d (by rw [eq]; exact bit)
  refine next v eq ?_ has
  intro x w hx
  rw [List.lookup_cons] at hx
  split at hx
  · rename_i he
    cases hx
    rwa [beq_iff_eq.mp he]
  exact kn hx

set_option maxRecDepth 10000 in
theorem skip {ds : List Nat} (key : b.map Prod.fst = ds)
    (clear : zone pc hi target ds)
    (next : Proves e target P hi b) : Proves e target P pc b := by
  obtain ⟨lim,ok⟩ := Bool.and_eq_true_iff.mp clear
  obtain ⟨bot,le,top⟩ := of_decide_eq_true lim
  have visit (s : State) (lo : pc ≤ s.pc) (up : s.pc ≤ hi) (kn : Knows s b) (has : Has s) :
      Safe e target P s := by
    intro rs
    induction rs generalizing s with
    | nil =>
      rintro z rfl end_
      exact next (s:=z) (by omega) kn has (rs:=[]) rfl end_
    | cons r rs ih =>
      intro z run at_
      rcases up.eq_or_lt with eq|lt
      · exact next eq kn has run at_
      obtain ⟨y,v,tail⟩ := run
      have check := List.all_eq_true.mp ok s.pc (List.mem_range'_1.mpr ⟨lo,by omega⟩)
      simp only [segment,Bool.and_eq_true] at check
      have line := T.code.code (pc:=s.pc) (Nat.blt_eq.mpr (by have := T.goal; omega))
      obtain ⟨member,keep⟩ := edge check.1.1 line v
      rw [T.size] at member
      have ok := List.all_eq_true.mp check.2 _ member
      simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
      rcases ok.1.1 with ⟨low,high⟩|past
      · refine ih y low high ?_ ?_ tail at_
        · intro x w hx
          rw [keep x ?_]
          · exact kn hx
          intro out
          have bad : ds.contains x := by
            rw [← key,List.contains_iff_mem]
            obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hx
            rw [eq]; simp
          have no := check.1.2
          rw [List.any_eq_true.mpr ⟨_,out,bad⟩] at no
          contradiction
        rcases ok.2 with a|a
        · exact advance T.code T.size (by omega) a has v
        exact has_after a
      exact after T past ok.1.2 tail at_
  exact fun s eq => visit s eq.ge (eq.le.trans le)

end Lachesis.FA4SplitContext.Combine.Control
