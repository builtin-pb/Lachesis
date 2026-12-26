import Kernels.TopkMask.RangeOverlap
import Kernels.TopkMask.Schedule

/-! # Locating a shared subevent

The first byte distinguishes the static flag, the dynamic array
and all other kinds of access. This works also on a partially
executed vector instruction. -/

namespace Lachesis.TopkMask
open Front VectorPass
set_option Elab.async false

variable {S : Launches} {t : S.Thread} {x : Ev (Option Nat × Loc)}
    {name : String} {o n pc k j b m r i phase : Nat} {xs : Actions} {z : Record}

/-- The first byte of a CTA word in the per-thread script. -/
def SharedHead (t : S.Thread) (x : Ev (Option Nat × Loc)) (name : String) (o : Nat) : Prop :=
  x.fp[0]? = some (some t.1.val, .byte name (some (t.2.1.val,none)) o)

namespace SharedHead

theorem smem_eq {op : Op Empty .thread}
    (h : SharedHead t (.acc ⟨Lane.sharedWord t n,op⟩) name o) :
    name = smem ∧ o = n := by
  have eq := (Loc.byte.inj (Prod.mk.inj (Option.some.inj h)).2)
  exact ⟨eq.1.symm,eq.2.2.symm⟩

variable (h : SharedHead t x name o)
include h

theorem meeting {p : Nat} (hm : Lane.Meeting t m p z)
    (own : (z.own[k]?).bind (·[j]?) = some x) : False := by
  rcases hm.place own (List.mem_of_getElem? h) with bad|bad
  · rw [History.meet] at bad; cases bad
  · rw [History.bar] at bad; cases bad

theorem outputs {f ld st : Nat → Nat} {u : Replies}
    (out : Outputs t r f ld st u xs) (hit : (pc,z) ∈ xs)
    (own : (z.own[k]?).bind (·[j]?) = some x) : False := by
  obtain ⟨_,get⟩ := List.mem_iff_getElem?.mp hit
  obtain ⟨_,_,_,_,⟨_,_,rfl⟩|⟨_,_,rfl⟩⟩ := out.classify get own <;> cases h

private theorem param {v : Val} {p : Var}
    (own : ((paramRecord t p v).own[k]?).bind (·[j]?) = some x) : False := by
  have hx := Lane.mem_flat own
  simp [paramRecord] at hx
  subst x
  obtain ⟨_,_,bad⟩ := List.mem_map.mp (List.mem_of_getElem? h)
  cases bad

theorem body {s : Sequence t 0} (hit : s.full[n]? = some (pc,z))
    (own : (z.own[k]?).bind (·[j]?) = some x) :
    (∃ i < s.count, ∃ a, n = s.kPos i + 1 + a ∧ (s.atRow i).actions[a]? = some (pc,z)) ∨
      (∃ a, n = s.endPos + a ∧ s.done[a]? = some (pc,z)) := by
  rcases s.position hit with entry|⟨_,_,_,arg|eq⟩|tail
  · rcases Entry.first_mem t entry with ⟨_,_,rfl⟩|⟨_,_,_,rfl⟩
    · have hx := Lane.mem_flat own
      simp at hx
      subst x
      cases h
    · exact (h.param own).elim
  · obtain ⟨_,_,_,rfl⟩ := Entry.argument_mem t arg
    exact (h.param own).elim
  · obtain ⟨_,rfl⟩ := Prod.mk.inj eq
    have hx := Lane.mem_flat own
    simp [kRecord] at hx
    subst x
    cases h
  · exact tail

private theorem signal {f p a : Nat} {y v w : Val}
    (hit : (pc,z) ∈ Signal.actions t f p a y v w)
    (own : (z.own[k]?).bind (·[j]?) = some x) : False := by
  unfold Signal.actions at hit
  split at hit
  · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
    rcases hit with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
    all_goals
      have hx := Lane.mem_flat own
      simp [Action.add,Action.waiting] at hx
    · subst x; cases h
    · subst x; cases h
    · rcases hx with rfl|rfl <;> cases h
  · cases hit

theorem selected {a : Turn} (shape : a.Correct t i r)
    (hit : (pc,z) ∈ a.actions) (own : (z.own[k]?).bind (·[j]?) = some x) :
    a.ordinary t := by
  by_contra no
  rw [Turn.Correct,ite_eq_right no] at shape
  obtain ⟨u,last,⟨y,v,w,d,c,rfl⟩,eq⟩ := shape
  rw [eq] at hit
  rcases List.mem_append.mp hit with vec|rest
  · exact h.outputs (Copy.outputs t r a.meets u) vec own
  simp only [List.mem_append] at rest
  rcases rest with ((g|g)|g)|g
  · exact h.signal g own
  · exact h.meeting (Lane.Meeting.of_item (pc := Site.copyWait) rfl g) own
  · exact h.meeting (Lane.Meeting.of_item (pc := Site.copyClear) rfl g) own
  · unfold Copy.erased at g
    split at g
    · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp g)
      have hx := Lane.mem_flat own
      simp [Action.writes] at hx
      subst x
      cases h
    · cases g

theorem setup {a : Nat} (shape : Setup.Start t a phase m xs)
    (hit : (pc,z) ∈ xs) (own : (z.own[k]?).bind (·[j]?) = some x) :
    name = smem ∧ pc = 348 ∧ (o = 2048 ∨ o = 2052) := by
  obtain ⟨u,v,b,y,w,d,c,rfl⟩ := shape
  simp only [List.mem_append] at hit
  rcases hit with (((((g|g)|g)|g)|g)|g)|g
  · exact (h.meeting (Lane.Meeting.of_item (pc := Site.keys) rfl g) own).elim
  · unfold Setup.initial at g
    split at g
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp g)
      have hx := Lane.mem_flat own
      change x ∈ (Action.writes .weak [Lane.sharedWord t 2048,Lane.sharedWord t 2052]
        [0,a]).own.flatten at hx
      simp [Action.writes] at hx
      rcases hx with rfl|rfl
      · exact ⟨h.smem_eq.1,rfl,.inl h.smem_eq.2⟩
      · exact ⟨h.smem_eq.1,rfl,.inr h.smem_eq.2⟩
    · cases g
  · exact (h.meeting (Lane.Meeting.of_item (pc := Site.seed) rfl g) own).elim
  · exact (h.signal g own).elim
  · exact (h.meeting (Lane.Meeting.of_item (pc := Site.startWait) rfl g) own).elim
  · exact (h.meeting (Lane.Meeting.of_item (pc := Site.aux) rfl g) own).elim
  · unfold Setup.aux at g
    split at g
    · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at g
      rcases g with ⟨_,rfl⟩|⟨_,rfl⟩
      all_goals
        have hx := Lane.mem_flat own
        simp [Action.writes] at hx
        subst x
        cases h
    · cases g

end SharedHead
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.SharedHead.selected
#print axioms Lachesis.TopkMask.SharedHead.setup
