import Kernels.AllReduce.Poll.Result

/-! # How the evidence for a successful poll survives the reloads -/

namespace Lachesis.AllReduce.Poll
open Front Flow

variable {e : Env Reg Location} {v : Nat → Nat} {n loaded k k' q w i : Nat}
  {rs : Log} {V : Values} {r : Record}

namespace Result

theorem start (e : Env Reg Location) (n : Nat) (v : Nat → Nat) :
    Result e n v [] (fun _ _ => 0) 0 0 :=
  ⟨by simp,by simp,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩

variable (h : Result e n v rs V loaded k)

include h

/-- The branch on a full vector, or on one of its words. -/
theorem checked (yes : ∀ q < loaded, ∀ w < 4, k ≤ 4*q+w → 4*q+w < k' →
    V q w % 2^32 ≠ 2^31) : Result e n v rs V loaded k' := by
  refine ⟨h.quiet,h.actions,?_⟩
  intro mem loc q hq
  obtain ⟨i,u,c,read,val,passed⟩ := h.words loc q hq
  refine ⟨i,u,c,read,val,?_⟩
  intro w hw new
  rcases lt_or_ge (4*q+w) k with old|now
  · exact passed _ hw old
  exact ⟨i,le_rfl,.inl ⟨u,c,read,(val w hw) ▸ yes q hq w hw now new⟩⟩

theorem append (i : Nat) (quiet : Quiet r)
    (action : ∀ {mem}, Located e n v mem → Action n mem r) :
    Result e n v (rs ++ [(i,r)]) V loaded k := by
  refine ⟨?_,?_,?_⟩
  · intro j s hs
    rcases List.mem_append.mp hs with old|last
    · exact h.quiet _ _ old
    · cases List.mem_singleton.mp last
      exact quiet
  · intro mem loc j s hs
    rcases List.mem_append.mp hs with old|last
    · exact h.actions loc _ _ old
    · cases List.mem_singleton.mp last
      exact action loc
  · intro mem loc q hq
    obtain ⟨j,u,c,read,val,passed⟩ := h.words loc _ hq
    exact ⟨j,u,c,List.mem_append_left _ read,val,fun w hw wk => (passed _ hw wk).extend _ le_rfl⟩

/-- A scalar poll offers its successful wait as a new witness. The
subsequent reload will supply all four data registers. -/
theorem spin (hq : q < n) (hw : w < 4) (i : Nat)
    (step : r = .fail ⟨[],[]⟩ ∧ e.bytes (.sp .global) 4 4 ((v q + 4*w)%2^64) = none ∨
      ∃ ls u, e.bytes (.sp .global) 4 4 ((v q + 4*w)%2^64) = some ls ∧ r = spinRead ls u) :
    Result e n v (rs ++ [(i,r)]) V loaded k ∧
      ∀ {mem}, Located e n v mem → Tested mem (rs ++ [(i,r)]) q w i := by
  have valid {mem} (loc : Located e n v mem) : ∃ u, r = spinRead (mem q w) u := by
    rw [loc.scalars q hq w hw] at step
    rcases step with ⟨-,impossible⟩|⟨ls,u,eq,rfl⟩
    · contradiction
    · cases eq
      exact ⟨u,rfl⟩
  have quiet : Quiet r := by
    rcases step with ⟨rfl,-⟩|⟨ls,u,-,rfl⟩
    · exact Quiet.fail
    · exact Quiet.spin ls u
  refine ⟨h.append i quiet (fun loc => .inr ⟨q,hq,w,hw,valid loc⟩),?_⟩
  intro mem loc
  obtain ⟨u,rfl⟩ := valid loc
  exact ⟨i,le_rfl,.inr ⟨u,List.mem_append_right _ (List.mem_singleton_self _)⟩⟩

/-- Insert a vector load. The tested words in this slot are justified
by earlier records, so the load need not see a full value yet. -/
theorem load {loaded' : Nat} {U : Nat → Nat}
    (hq : q < n) (i : Nat)
    (step : r = .fail ⟨[],[]⟩ ∧ e.elems (.sp .global) 4 4 (v q % 2^64) = none ∨
      ∃ ls u c, e.elems (.sp .global) 4 4 (v q % 2^64) = some ls ∧
        r = readVec ls (.strong .relaxed .sys) u ∧ U = reply u c)
    (present : ∀ a < loaded', a ≠ q → a < loaded)
    (prior : ∀ a < loaded', a ≠ q → ∀ w < 4, 4*a+w < k' → 4*a+w < k)
    (current : ∀ {mem}, Located e n v mem → ∀ w < 4, 4*q+w < k' → Tested mem rs q w i) :
    Result e n v (rs ++ [(i,r)]) (Function.update V q U) loaded' k' := by
  have valid {mem} (loc : Located e n v mem) : ∃ u c, r = vector mem q u ∧ U = reply u c := by
    rw [loc.vectors q hq] at step
    rcases step with ⟨-,impossible⟩|⟨ls,u,c,eq,rfl,rfl⟩
    · contradiction
    · cases eq
      exact ⟨u,c,rfl,rfl⟩
  have quiet : Quiet r := by
    rcases step with ⟨rfl,-⟩|⟨ls,u,_,_,rfl,_⟩
    · exact Quiet.fail
    · exact Quiet.read ls u
  have ext := h.append i quiet (by
    intro mem loc
    obtain ⟨u,_,eq,-⟩ := valid loc
    exact .inl ⟨q,hq,u,eq⟩)
  refine ⟨ext.quiet,ext.actions,?_⟩
  intro mem loc a ha
  by_cases eq : a = q
  · subst a
    obtain ⟨u,c,eq,val⟩ := valid loc
    refine ⟨i,u,c,List.mem_append_right _ (by simp [eq]),?_,?_⟩
    · rw [Function.update_self,val]
      exact fun _ _ => rfl
    · exact fun w hw wk => (current loc _ hw wk).extend _ le_rfl
  · obtain ⟨j,u,c,read,val,passed⟩ := ext.words loc _ (present a ha eq)
    rw [Function.update_of_ne eq]
    exact ⟨j,u,c,read,val,fun w hw wk => passed w hw (prior a ha eq w hw wk)⟩

end Result
end Lachesis.AllReduce.Poll
