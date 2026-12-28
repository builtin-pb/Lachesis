import Kernels.FA4SplitContext.SoftNoTest

/-! # The producer, correction, and scheduler flags have distinct positions -/
namespace Lachesis.FA4SplitContext.Soft
open Front Flow Prepare Tile
open Dispatch (Location Record)
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f : Launched} {t : S.Thread}
  {e : Env Reg Location} {pc i j k m n : Nat} {fp g : List Location} {odd : Bool}
  {x : Entry Location} {D : Transcript} {B : Block c}

noncomputable def scoreAt (p f : Launched) (t : S.Thread) (B : Block c) (j : Nat) :=
  atBlock p f t B j + if j=0 then 1 else 0

private theorem wait_end (h : (stores f t D j k ++ [readFlag t m 208 n])[i]? = some x)
    (site : x=Tile.observe pc fp odd) : i+7 = width f t-1 := by
  let len := (stores f t D j k).length
  have sz : len+8=width f t := by
    by_cases won : lead f t = (S.prog.env t).lane <;>
      simp only [len,stores,give,width,won,↓reduceIte] <;> rfl
  rcases lt_or_ge i len with lt|ge
  · rw [List.getElem?_append_left lt] at h
    exact (stores_safe x (List.mem_of_getElem? h) site).elim
  rw [List.getElem?_append_right ge] at h
  have z : i-len < 1 := (List.getElem?_eq_some_iff.mp h).1
  omega

private theorem wait_turn (h : (turn f t D j)[i]? = some x)
    (site : x=Tile.observe pc fp odd) :
    (i=if j=0 then 1 else 0) ∨ (j=0 ∧ i=0) ∨ i=width f t-1 := by
  rcases lt_or_ge i 7 with lt|ge
  · cases j with
    | zero =>
      interval_cases i <;> cases Option.some.inj h
      · exact .inr (.inl ⟨rfl,rfl⟩)
      · exact .inl rfl
      · exact (NotTest.fence site).elim
      · exact (NotTest.inc rfl site).elim
      · exact (NotTest.inc rfl site).elim
      · exact (NotTest.fence site).elim
      exact (NotTest.inc rfl site).elim
    | succ j =>
      interval_cases i <;> cases Option.some.inj h
      · exact .inl rfl
      · exact (NotTest.fence site).elim
      · exact (NotTest.inc rfl site).elim
      · exact (NotTest.inc rfl site).elim
      · exact (NotTest.scalar site).elim
      · exact (NotTest.fence site).elim
      exact (NotTest.inc rfl site).elim
  have q : ((turn f t D j).drop 7)[i-7]? = some x := by
    rw [List.getElem?_drop,Nat.add_sub_of_le ge]
    exact h
  right; right
  cases j <;> simp only [turn,openBlock,moreBlock,ready,again,List.cons_append,List.nil_append,
    List.drop_succ_cons,List.drop_zero] at q <;>
    have eq := wait_end q site <;> omega

private theorem report_free (h : (report t B D)[i]?=some x) : NotTest x := by
  have lt : i < 3 := (List.getElem?_eq_some_iff.mp h).1
  interval_cases i <;> cases Option.some.inj h
  · exact NotTest.scalar
  · exact NotTest.scalar
  exact NotTest.inc rfl

theorem idle_index (h : (standby c p f t)[i]?=some (Tile.observe pc fp odd)) :
    i=(initialScan c p f t).length ∧ fp=event t 208 ∧ odd=true := by
  rcases lt_or_ge i (initialScan c p f t).length with lt|ge
  · rw [standby,List.getElem?_append_left lt] at h
    exact (initial_safe _ (List.mem_of_getElem? h) rfl).elim
  rw [standby,List.getElem?_append_right ge] at h
  have lt : i-(initialScan c p f t).length < 3 := (List.getElem?_eq_some_iff.mp h).1
  generalize eq : i-(initialScan c p f t).length=d at h lt
  interval_cases d
  · exact ⟨by omega,test_unique (Option.some.inj h)⟩
  · exact (NotTest.named (Option.some.inj h)).elim
  exact (NotTest.leave (Option.some.inj h)).elim

theorem test_at (pos : 0 < size B) (h : (trace p f t B D)[i]?=some (Tile.observe pc fp odd)) :
    (∃ j < size B, i=scoreAt p f t B j ∧ fp=event t 96 ∧ odd=Phase.odd .parity (j%2)) ∨
    (∃ j < size B+2, i=wakeAt p f t B j ∧ fp=event t 208 ∧ odd=(j%2 == 0)) ∨
    i=atBlock p f t B (size B)+3 ∧ fp=shared t.2.1.val 2368 8 ∧ odd=false := by
  have ret (j : Nat) (hj : j < size B+2) (eq : i=wakeAt p f t B j) :
      ∃ j < size B+2, i=wakeAt p f t B j ∧ fp=event t 208 ∧ odd=(j%2 == 0) := by
    rw [eq,wake_get pos hj] at h
    exact ⟨j,hj,eq,test_unique (Option.some.inj h)⟩
  rcases trace_part pos h with q|⟨j,hj,d,eq,q⟩|⟨d,eq,q⟩|⟨d,eq,q⟩
  · exact (prior_safe _ q rfl).elim
  · rcases wait_turn q rfl with rfl|⟨rfl,rfl⟩|rfl
    · change i = scoreAt p f t B j at eq
      rw [eq,scoreAt,read_input hj] at h
      exact .inl ⟨j,hj,eq,test_unique (Option.some.inj h)⟩
    · exact .inr (.inl (ret 0 (by omega) eq))
    exact .inr (.inl (ret (j+1) (by omega) (by rw [wakeAt,if_neg hj.ne]; exact eq)))
  · exact (report_free q rfl).elim
  have small : d<6 := (List.getElem?_eq_some_iff.mp q).1
  interval_cases d
  · exact .inr (.inr ⟨eq,test_unique (Option.some.inj q)⟩)
  · exact (NotTest.pair (Option.some.inj q)).elim
  · exact (NotTest.release (Option.some.inj q)).elim
  · exact .inr (.inl (ret (size B+1) (by omega) (by rw [wakeAt,if_pos rfl]; exact eq)))
  · exact (NotTest.named (Option.some.inj q)).elim
  exact (NotTest.leave (Option.some.inj q)).elim

end Lachesis.FA4SplitContext.Soft
#print axioms Lachesis.FA4SplitContext.Soft.test_at
