import Kernels.SpeculativeTree.FinePhaseRoute

/-! # Execution plans for a thread of final

Each phase starts from registers left by its predecessor. Its test of
preferred replies is used at exactly the instructions of that phase. -/

namespace Lachesis.SpeculativeTree.Fine
open Front Flow

structure Plan where
  count : Nat
  allow : Nat → Record → Prop
  events : List (Nat × Record)

def Plan.add (p : Plan) (steps : Nat) (ok : Record → Prop) (rs : List (Nat × Record)) : Plan :=
  ⟨p.count + steps,History.Route.extend p.allow p.count ok,p.events ++ History.shift p.count rs⟩

theorem Plan.mem_add {p : Plan} {steps : Nat} {ok : Record → Prop}
    {rs : List (Nat × Record)} {i : Nat} {r : Record} :
    (i,r) ∈ (p.add steps ok rs).events ↔ (i,r) ∈ p.events ∨
      ∃ k, (k,r) ∈ rs ∧ i = p.count + k := by
  simp only [add,History.shift,List.mem_append,List.mem_map,Prod.exists,Prod.mk.injEq]
  constructor
  · rintro (h|⟨k,v,h,eq,rfl⟩)
    · exact .inl h
    · exact .inr ⟨k,h,eq.symm⟩
  · rintro (h|⟨k,h,eq⟩)
    · exact .inl h
    · exact .inr ⟨k,r,h,eq.symm,rfl⟩

variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  {H : History S programs n calls} {p : Plan}
  {pc m pc' m' k : Nat} {b b' : Regs} {rs : List (Nat × Record)}

def Reached (H : History S programs n calls) (t : S.Thread) (p : Plan)
    (pc m : Nat) (b : Regs) :=
  ∃ R : H.Route t p.count p.allow, R.toTrack.Walk 0 p.count pc m b p.events

theorem Reached.next (h : Reached H t p pc m b) (ok : Record → Prop) :
    ∃ T : Track (S.prog.env t) (Follows (S:=S) t.1 ok),
      T.Walk 0 0 pc m b [] ∧
      ∀ {k pc' m' b' rs}, T.Walk 0 k pc' m' b' rs →
        Reached H t (p.add k ok rs) pc' m' b' := by
  obtain ⟨P,w⟩ := h
  obtain ⟨Q⟩ := P.nextPhase ok
  exact ⟨Q.toTrack,P.beginAt Q w,fun h => P.join Q w.path h⟩

end Lachesis.SpeculativeTree.Fine
