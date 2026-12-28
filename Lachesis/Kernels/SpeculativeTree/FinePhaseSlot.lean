import Kernels.SpeculativeTree.FinePhaseTrace

/-! # The scheduled meeting at one instruction of a plan

A barrier checks success alone. At a shuffle or redux the preferred
replies additionally fix the table of the 32 inputs. -/

namespace Lachesis.SpeculativeTree.Fine
open Front
variable {S : Launches} {x : Batch} {t : S.Thread}
  {p q z : Plan} {steps i pc m : Nat} {f : Option (Nat → Nat)}
  {ok : Record → Prop} {rs : List (Nat × Record)}

def receive (pc : Nat) (f : Option (Nat → Nat)) (ok : Record → Prop) :=
  ∀ r : Record, ∀ l o a, (r.own[0]?).bind (·[0]?) = some (.meet l o a) →
    o.site = pc → r.fails = false → (∀ g, f = some g → a = table pc g) → ok r

theorem receive.checked {sites : Nat → Option (Nat → Nat)}
    (h : sites pc = f) : receive pc f (checkOffers sites ok) := by
  intro r l o a hr hs hf ha
  unfold checkOffers
  cases e : r.own with
  | nil => simp [e] at hr
  | cons s xs =>
    cases s with
    | nil => simp [e] at hr
    | cons v ys =>
      simp only [e,List.getElem?_cons_zero,Option.bind_some,Option.some.injEq] at hr
      subst v
      exact ⟨hf,by rw [hs,h]; exact ha⟩

theorem receive.free : receive pc f (fun _ => True) := by intro; intros; trivial

def transmission (t : S.Thread) (m pc : Nat) (f : Option (Nat → Nat)) (a : Told) : Record :=
  match f with
  | none => Dispatch.barrier (S:=S) t m pc a
  | some g => Dispatch.ballot (S:=S) t m pc (g (t.2.2.val%32)) a

structure Slot (t : S.Thread) (p : Plan) (i m pc : Nat) (f : Option (Nat → Nat)) : Prop where
  lt : i < p.count
  at_i : ∃ a, (i,transmission (S:=S) t m pc f a) ∈ p.events
  replies : receive pc f (p.allow i)

theorem Slot.earlier (h : Slot (S:=S) t p i m pc f) :
    Slot (S:=S) t (p.add steps ok rs) i m pc f := by
  obtain ⟨hi,⟨a,hm⟩,ha⟩ := h
  exact ⟨hi.trans_le (Nat.le_add_right ..),⟨a,Plan.mem_add.mpr (.inl hm)⟩,by
    simp only [Plan.add,History.Route.extend,hi,↓reduceIte]; exact ha⟩

theorem Slot.new (hi : i < steps) (a : Told)
    (h : (i,transmission (S:=S) t m pc f a) ∈ rs) (ha : receive pc f ok) :
    Slot (S:=S) t (p.add steps ok rs) (p.count+i) m pc f := by
  refine ⟨Nat.add_lt_add_left hi _,⟨a,Plan.mem_add.mpr (.inr ⟨i,h,rfl⟩)⟩,?_⟩
  simp only [Plan.add,History.Route.extend,not_lt.mpr (Nat.le_add_right ..),↓reduceIte]
  exact ha

end Lachesis.SpeculativeTree.Fine
