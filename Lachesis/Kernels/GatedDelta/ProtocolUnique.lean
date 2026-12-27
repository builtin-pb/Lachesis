import Kernels.GatedDelta.ProtocolTrace

/-! # A projected operation names a unique rank in its task -/

namespace Lachesis.GatedDelta.Protocol

set_option Elab.async false

/-- Forget only the scheduling rank. -/
def Tick.label (t : Tick) : Tick := {t with rank := 0}

def Unique (xs : List Tick) : Prop :=
  ∀ ⦃s t : Tick⦄, s ∈ xs → t ∈ xs → s.label = t.label → s = t

variable {xs ys : List Tick} {w lane p j n : Nat} {elect : Bool}

namespace Unique

theorem of_nodup (h : (xs.map Tick.label).Nodup) : Unique xs :=
  fun _ _ hs ht eq => List.inj_on_of_nodup_map h hs ht eq

theorem append (hx : Unique xs) (hy : Unique ys) (f : Tick → Nat) (cut : Nat)
    (lt : ∀ t ∈ xs, f t.label < cut) (ge : ∀ t ∈ ys, cut ≤ f t.label) :
    Unique (xs ++ ys) := by
  intro s t hs ht e
  have h := congrArg f e
  rcases List.mem_append.mp hs with hs | hs <;>
    rcases List.mem_append.mp ht with ht | ht
  · exact hx hs ht e
  · exact ((lt s hs).not_ge (h.symm ▸ ge t ht)).elim
  · exact ((lt t ht).not_ge (h ▸ ge s hs)).elim
  · exact hy hs ht e

theorem loop {f : Nat → List Tick} (g : Tick → Nat) (offset : Nat)
    (step : ∀ i < n, Unique (f i))
    (align : ∀ i < n, ∀ t ∈ f i, g t.label = offset + i) :
    Unique ((List.range n).flatMap f) := by
  intro s t hs ht eq
  obtain ⟨i,hi,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨j,hj,ht⟩ := List.mem_flatMap.mp ht
  have a := align i (List.mem_range.mp hi) _ hs
  have b := align j (List.mem_range.mp hj) _ ht
  rw [eq,b] at a
  obtain rfl := Nat.add_left_cancel a
  exact step _ (List.mem_range.mp hi) hs ht eq

end Unique

local macro "distinct" : tactic => `(tactic|
  (apply Unique.of_nodup <;>
    simp [Tick.label,wait,post] <;> omega))

set_option maxHeartbeats 1000000 in
theorem inverse_unique (n p : Nat) : Unique ((List.range n).flatMap fun a => inverse p (2*a)) := by
  apply Unique.loop (fun t => t.j/2) 0
  · intro i _
    unfold inverse
    distinct
  · intro i _ t ht
    simp [inverse] at ht
    repeat' rcases ht with rfl | ht
    all_goals simp [Tick.label,wait,post]
    all_goals omega

set_option maxHeartbeats 1000000 in
theorem first_unique (n : Nat) (e : Bool) :
    Unique ((List.range n).flatMap fun a => first e (2*a)) := by
  apply Unique.loop (fun t => t.j/2) 0
  · intro i _
    cases e <;> unfold first <;> distinct
  · intro i _ t ht
    cases e <;> simp [first] at ht
    all_goals repeat' rcases ht with rfl | ht
    all_goals simp [Tick.label,wait,post]
    all_goals omega

theorem load_unique (n : Nat) (e : Bool) :
    Unique ((List.range n).flatMap (load e)) := by
  apply Unique.loop Tick.j 0
  · intro i _
    cases e <;> unfold load fill <;> distinct
  · intro i _ t ht
    cases e <;> simp [load,fill] at ht
    all_goals repeat' rcases ht with rfl | ht
    all_goals simp [Tick.label,wait,post]

set_option maxHeartbeats 1000000 in
theorem second_unique (n : Nat) (e : Bool) :
    Unique ((List.range n).flatMap (second e)) := by
  apply Unique.loop Tick.j 0
  · intro i _
    cases e <;> unfold second <;> distinct
  · intro i _ t ht
    cases e <;> simp [second] at ht
    all_goals repeat' rcases ht with rfl | ht
    all_goals simp [Tick.label,wait,post]

/-- Only the initial handoff has a state return *wait* or a state
delivery *arrival* in S. -/
private def stateIndex (t : Tick) :=
  if t.channel = .state ∧ t.back = t.seat.isNone then 0 else 1+t.j

private theorem stateIndex_eq {t} (h : t ∈ state p j) : stateIndex t.label = 1+j := by
  unfold state at h
  split at h <;> simp at h
  all_goals repeat' rcases h with rfl | h
  all_goals simp [Tick.label,wait,post,stateIndex]

set_option maxHeartbeats 1000000 in
theorem state_unique (n p : Nat) :
    Unique (init p ++ (List.range n).flatMap (state p) ++ finish p n) := by
  have hi : Unique (init p) := by unfold init; split <;> distinct
  have hm : Unique ((List.range n).flatMap (state p)) := by
    apply Unique.loop stateIndex 1
    · intro i _
      unfold state
      split <;> distinct
    · exact fun _ _ _ h => stateIndex_eq h
  have hf : Unique (finish p n) := by unfold finish; distinct
  have h0 : ∀ t ∈ init p, stateIndex t.label < 1 := by
    unfold init
    split <;> simp [stateIndex,Tick.label,wait,post]
  refine Unique.append (hi.append hm stateIndex 1 h0 ?_) hf stateIndex (n+1) ?_ ?_
  · intro t ht
    obtain ⟨i,_,ht⟩ := List.mem_flatMap.mp ht
    rw [stateIndex_eq ht]; omega
  · intro t ht
    rcases List.mem_append.mp ht with h | h
    · have := h0 _ h
      omega
    obtain ⟨i,hi,ht⟩ := List.mem_flatMap.mp h
    have := List.mem_range.mp hi
    rw [stateIndex_eq ht]; omega
  · simp [finish,Tick.label,wait,post,stateIndex,Nat.add_comm]

private def storeIndex (t : Tick) := if t.channel = .output then 4+t.j else t.j

private theorem storeIndex_eq {t} (h : t ∈ store lane n j) :
    storeIndex t.label = 4+j := by
  unfold store at h
  split at h <;> simp [fetch] at h
  all_goals repeat' rcases h with rfl | h
  all_goals simp [Tick.label,wait,post,storeIndex,Nat.add_comm]

private theorem fetchIndex_eq {t} (h : t ∈ fetch lane j) : storeIndex t.label = 0+j := by
  simp [fetch] at h
  repeat' rcases h with rfl | h
  all_goals simp [Tick.label,wait,post,storeIndex]

theorem store_unique (n lane : Nat) :
    Unique ((List.range (min n 4)).flatMap (fetch lane) ++
      (List.range n).flatMap (store lane n)) := by
  apply Unique.append _ _ storeIndex 4
  · intro t ht
    obtain ⟨i,hi,ht⟩ := List.mem_flatMap.mp ht
    have := List.mem_range.mp hi
    rw [fetchIndex_eq ht]; omega
  · intro t ht
    obtain ⟨i,_,ht⟩ := List.mem_flatMap.mp ht
    rw [storeIndex_eq ht]; omega
  · apply Unique.loop storeIndex 0
    · intro i _
      unfold fetch
      distinct
    exact fun _ _ _ h => fetchIndex_eq h
  · apply Unique.loop storeIndex 4
    · intro i _
      unfold store
      split <;> (try unfold fetch) <;> distinct
    exact fun _ _ _ h => storeIndex_eq h

theorem body_unique (w lane : Nat) (elect : Bool) (n : Nat) :
    Unique (body w lane elect n) := by
  unfold body
  split_ifs
  · exact inverse_unique _ _
  · exact state_unique _ _
  · exact first_unique _ _
  · exact load_unique _ _
  · exact second_unique _ _
  · exact store_unique _ _

end Lachesis.GatedDelta.Protocol
