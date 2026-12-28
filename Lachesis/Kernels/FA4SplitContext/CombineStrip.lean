import Kernels.FA4SplitContext.CombineFull

/-! # Positions in the partially unrolled tail

The count for an operand read may be shorter than the initial three
fills. Every iteration still contributes a weight, a group commit,
and a wait. Only the prefetch and the two-word load are conditional.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare
variable {L : Type} {B : Inputs L} {n i k j : Nat} {x : Entry L}

def which (n k : Nat) : Fin 5 := if k < 4*(n/4) then ⟨k%4,by omega⟩ else 4

def step (B : Inputs L) (n k : Nat) := body B (which n k) k n

def strip (B : Inputs L) (n k : Nat) := (List.range k).flatMap (step B n)

def spot (B : Inputs L) (n k : Nat) := (strip B n k).length

def closeAt (B : Inputs L) (n k : Nat) := spot B n k + 1 + (if k+3 < n then 1 else 0)

theorem strip_next (B : Inputs L) (n k : Nat) :
    strip B n (k+1) = strip B n k ++ step B n k := by
  simp only [strip,List.range_succ,List.flatMap_append,List.flatMap_singleton]

set_option maxHeartbeats 1200000 in
theorem pipeline_eq (B : Inputs L) (hn : n ≤ 9) : pipeline B n = strip B n n := by
  have zero (n : Nat) : strip B n 0 = [] := rfl
  interval_cases n <;>
    simp only [pipeline,Nat.reduceDiv,Nat.reduceMod,groups,quad,singles,strip_next,zero,
      List.append_assoc,List.append_nil,List.nil_append] <;> rfl

theorem spot_next (B : Inputs L) (n k : Nat) :
    spot B n (k+1) = closeAt B n k + 2 + (if skipPair (B.weight k) = 0 then 1 else 0) := by
  simp only [spot,closeAt,strip_next,List.length_append,step,body,candidate,consume]
  split_ifs <;> simp <;> omega

theorem spot_strict (B : Inputs L) (n : Nat) : StrictMono (spot B n) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [spot_next,closeAt]
  omega

theorem strip_sub (B : Inputs L) (n : Nat) (h : i ≤ k) :
    strip B n i <+: strip B n k := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨[],List.append_nil _⟩
  | succ k _ ih =>
    obtain ⟨tail,eq⟩ := ih
    exact ⟨tail ++ step B n k,by rw [strip_next,← List.append_assoc,eq]⟩

theorem strip_body (hi : i < k) (hj : j < (step B n i).length) :
    (strip B n k)[spot B n i + j]? = (step B n i)[j]? := by
  obtain ⟨tail,eq⟩ := strip_sub B n hi
  rw [← eq,strip_next,List.getElem?_append_left (by rw [List.length_append]; exact Nat.add_lt_add_left hj _),
    spot,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]

theorem strip_commit (hi : i < k) :
    (strip B n k)[closeAt B n i]? = some (commit (site (which n i)).close) ∧
    (strip B n k)[closeAt B n i+1]? = some (drain ((site (which n i)).close+1) 3) := by
  let t := 1+(if i+3 < n then 1 else 0)
  have lt : t+1 < (step B n i).length := by
    simp only [t,step,body,candidate]
    split <;> simp
  have first := strip_body hi ((Nat.lt_succ_self _).trans lt)
  have second := strip_body hi lt
  rw [←Nat.add_assoc] at second
  rw [show closeAt B n i = spot B n i + t by unfold closeAt t; omega,first,second]
  unfold step body candidate t
  split <;> exact ⟨rfl,rfl⟩

theorem strip_copy (hi : i < k) (live : i+3 < n) :
    (strip B n k)[closeAt B n i-1]? =
      some (transfer ((site (which n i)).start+18) (B.src (i+3)) (B.dst (i+3))) := by
  have lt : 1 < (step B n i).length := by simp [step,body,candidate,live]
  rw [closeAt,if_pos live,Nat.add_sub_cancel,strip_body hi lt]
  simp [step,body,candidate,live]

theorem strip_find (hx : (strip B n k)[i]? = some x) :
    ∃ j < k, ∃ d < (step B n j).length, i = spot B n j+d ∧ (step B n j)[d]? = some x := by
  induction k with
  | zero => simp [strip] at hx
  | succ k ih =>
    rw [strip_next] at hx
    by_cases less : i < (strip B n k).length
    · rw [List.getElem?_append_left less] at hx
      obtain ⟨j,hj,h⟩ := ih hx
      exact ⟨j,Nat.lt_succ_of_lt hj,h⟩
    rw [List.getElem?_append_right (le_of_not_gt less)] at hx
    exact ⟨k,Nat.lt_succ_self _,_,(List.getElem?_eq_some_iff.mp hx).1,
      (Nat.add_sub_of_le (le_of_not_gt less)).symm,hx⟩

inductive StepSite (B : Inputs L) (n k i : Nat) (x : Entry L) : Prop where
  | weight (pos : i = spot B n k)
      (entry : x = Prepare.read ((site (which n k)).start+9) (B.weightBytes k) (B.weight k))
  | issue (live : k+3 < n) (pos : i+1 = closeAt B n k)
      (entry : x = transfer ((site (which n k)).start+18) (B.src (k+3)) (B.dst (k+3)))
  | commitStep (pos : i = closeAt B n k) (entry : x = commit (site (which n k)).close)
  | waitStep (pos : i = closeAt B n k+1) (entry : x = drain ((site (which n k)).close+1) 3)
  | vector (taken : skipPair (B.weight k) = 0) (pos : i = closeAt B n k+2)
      (entry : x = twins (site (which n k)).load (B.loBytes k) (B.hiBytes k) (B.lo k) (B.hi k))

theorem strip_site (hx : (strip B n k)[i]? = some x) : ∃ j < k, StepSite B n j i x := by
  obtain ⟨j,hj,d,lt,rfl,hit⟩ := strip_find hx
  refine ⟨j,hj,?_⟩
  rw [step,body] at hit lt
  cases d with
  | zero => exact .weight rfl (Option.some.inj hit).symm
  | succ d =>
    rw [List.getElem?_cons_succ,candidate] at hit
    by_cases live : j+3 < n
    · rw [if_pos live,List.singleton_append] at hit
      cases d with
      | zero => exact .issue live (by rw [closeAt,if_pos live]) (Option.some.inj hit).symm
      | succ d =>
        rw [List.getElem?_cons_succ] at hit
        cases d with
        | zero => exact .commitStep (by rw [closeAt,if_pos live]) (Option.some.inj hit).symm
        | succ d =>
          rw [List.getElem?_cons_succ] at hit
          cases d with
          | zero => exact .waitStep (by rw [closeAt,if_pos live]) (Option.some.inj hit).symm
          | succ d =>
            rw [List.getElem?_cons_succ,consume] at hit
            split at hit <;> cases d <;> simp at hit
            exact .vector (by assumption) (by rw [closeAt,if_pos live]) hit.symm
    rw [if_neg live,List.nil_append] at hit
    cases d with
    | zero => exact .commitStep (by rw [closeAt,if_neg live]) (Option.some.inj hit).symm
    | succ d =>
      rw [List.getElem?_cons_succ] at hit
      cases d with
      | zero => exact .waitStep (by rw [closeAt,if_neg live]) (Option.some.inj hit).symm
      | succ d =>
        rw [List.getElem?_cons_succ,consume] at hit
        split at hit <;> cases d <;> simp at hit
        exact .vector (by assumption) (by rw [closeAt,if_neg live]) hit.symm

end Lachesis.FA4SplitContext.Combine
