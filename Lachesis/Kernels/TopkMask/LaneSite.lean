import Kernels.TopkMask.Tape
import Kernels.TopkMask.Lane
import Kernels.TopkMask.Instructions

/-! # Identifying the meetings of a thread

Only the instructions that exchange offers can leave a failure in
one of these scripts. Each such record has a meeting number, an
instruction site and one of the two shapes below. The site decides
whether the argument has to be zero.
-/

namespace Lachesis.TopkMask.Lane
open Front
variable {S : Launches} {t : S.Thread} {m pc : Nat} {r : Record}
    {xs ys : Actions} {f : Nat → Nat}

def Special (x : Ev (Option Nat × Loc)) : Prop :=
  x = .fail ∨ ∃ l o y, x = .meet l o y

def IsBar (pc : Nat) : Prop :=
  text.line pc = (none,.bar (.imm 0) (.imm 0) .sync)

inductive Meeting (t : S.Thread) (m pc : Nat) : Record → Prop where
  | bar (line : IsBar pc) (y : Told) :
      Meeting t m pc (if Bar.agrees pc y then Bar.arrival (S.prog.env t) pc m y
                       else Bar.failed (S.prog.env t) pc m y)
  | shuffle {v d r u w} (line : ¬IsBar pc) (rep : Reply (S.prog.env t) m pc v d r u w) :
      Meeting t m pc r

/-- Alignment of positions in a fragment's action list with the sites
of the warp's meetings, indexed from the start of the launch. -/
def Tagged (t : S.Thread) (f : Nat → Nat) (xs : Actions) : Prop :=
  ∀ {pc : Nat} {r : Record} {k j : Nat} {x}, (pc,r) ∈ xs →
    (r.own[k]?).bind (·[j]?) = some x → Special x → ∃ m, pc = f m ∧ Meeting t m pc r

def Quiet (r : Record) : Prop :=
  ∀ {k j : Nat} {x}, (r.own[k]?).bind (·[j]?) = some x → ¬Special x

theorem mem_flat {k j : Nat} {x} (h : (r.own[k]?).bind (·[j]?) = some x) :
    x ∈ r.own.flatten := by
  obtain ⟨st, hs, hj⟩ := Option.bind_eq_some_iff.mp h
  exact List.mem_flatten.mpr ⟨st, List.mem_of_getElem? hs, List.mem_of_getElem? hj⟩

namespace Quiet
variable {ls : List (List (Option Nat × Loc))} {fp : List (Option Nat × Loc)}

private theorem acc {a : Access (Option Nat × Loc) Empty .thread} :
    ¬ Special (.acc a) := by simp [Special]

theorem reads {y : Told} : Quiet (Action.reads ls y) := by
  intro k j x h
  have hx := mem_flat h
  simp only [Action.reads,List.flatten_cons,List.flatten_nil,List.append_nil] at hx
  obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp hx
  exact acc

theorem writes {s : Strength Wr} {vs : List Nat} : Quiet (Action.writes s ls vs) := by
  intro k j x h
  have hx := mem_flat h
  simp only [Action.writes,List.flatten_cons,List.flatten_nil,List.append_nil] at hx
  obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp hx
  exact acc

theorem add {v : Nat} {y : Val} {ret : Bool} : Quiet (Action.add fp v y ret) := by
  intro k j x h
  have hx := mem_flat h
  simp [Action.add] at hx
  subst x
  exact acc

theorem waiting {n : Nat} {x y : Val} : Quiet (Action.waiting fp n x y) := by
  intro k j z h
  have hz := mem_flat h
  simp [Action.waiting] at hz
  rcases hz with rfl|rfl <;> exact acc

theorem fence {g : Fence} : Quiet ⟨[[.fence g]],[]⟩ := by
  intro k j x h
  have hx := mem_flat h
  simp at hx
  subst x
  simp [Special]

theorem tagged (q : Quiet r) : Tagged t f [(pc,r)] := by
  intro p v k j x h hv hs
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
  exact (q hv hs).elim

end Quiet

namespace Tagged

theorem nil : Tagged t f [] := by intro _ _ _ _ _ h; cases h

theorem append (hx : Tagged t f xs) (hy : Tagged t f ys) : Tagged t f (xs ++ ys) := by
  intro p v k j x h hv hs
  rcases List.mem_append.mp h with h|h
  · exact hx h hv hs
  · exact hy h hv hs

theorem flatMap {α : Type} {us : List α} {g : α → Actions}
    (h : ∀ a ∈ us, Tagged t f (g a)) : Tagged t f (us.flatMap g) := by
  intro p v k j x hm hv hs
  obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp hm
  exact h a ha he hv hs

theorem quiet (h : ∀ pc r, (pc,r) ∈ xs → Quiet r) : Tagged t f xs := by
  intro p v k j x hm hv hs
  exact (h p v hm hv hs).elim

theorem bar {y : Told} (line : IsBar pc) (site : f m = pc) :
    Tagged t f (Bar.item t pc m y) := by
  intro p v k j x h _ _
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
  exact ⟨_,site.symm,.bar line y⟩

end Tagged

theorem Quiet.cons (q : Quiet r) (h : Tagged t f xs) : Tagged t f ((pc,r)::xs) :=
  Tagged.append (xs := [(pc,r)]) q.tagged h

theorem Meeting.offer (h : Meeting t m pc r) {k j : Nat} {l o y}
    (he : (r.own[k]?).bind (·[j]?) = some (.meet l o y)) :
    l = (S.prog.env t).meet full m ∧ o.site = pc ∧ (IsBar pc → o.arg = 0) := by
  have hr := mem_flat he
  cases h with
  | bar line v =>
    split at hr <;> simp [Bar.arrival,Bar.failed,syncEvs,meetEv,barEvs] at hr
    all_goals obtain ⟨rfl,rfl,rfl⟩ := hr; exact ⟨rfl,rfl,fun _ => rfl⟩
  | shuffle line rep =>
    cases rep <;> simp [record,StepOut.fail,syncEvs,meetEv] at hr
    all_goals obtain ⟨rfl,rfl,rfl⟩ := hr; exact ⟨rfl,rfl,fun h => (line h).elim⟩

end Lachesis.TopkMask.Lane
#print axioms Lachesis.TopkMask.Lane.Meeting.offer
