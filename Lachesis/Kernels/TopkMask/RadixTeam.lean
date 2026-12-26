import Kernels.TopkMask.RadixUnits
import Kernels.TopkMask.RadixSync

/-! # The three blocks contributing to a global bin

The set of increments includes precisely the issued actions at the
publication site. The thread label determines the contributing block.
A lane contributes at most once, with its actual register operand. -/

namespace Lachesis.TopkMask.Radix
open Front
set_option Elab.async false

variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t}
  {κ : Fin S.launches.length} {g i d u a b : Nat} {E F : H.E} {x y : Ev (Option Nat × Loc)}

abbrev Team (T : ∀ t, H.Trace t) (κ : Fin S.launches.length) (g i : Nat) :=
  ∀ a : Nat, Crew T κ (3*g+a%3) i

namespace Team
variable {A : Team T κ g i}

def fp (g i d u : Nat) : List (Option Nat × Loc) :=
  (List.range 4).map fun b => (none,.heap 0 (3104*g + (4*u + 1024*((4*i+d)%3)) + b))

def Sent (A : Team T κ g i) (d u : Nat) (E : H.E) :=
  ∃ a < 3, ∃ x, Nonempty (((A a).body u).At d 2 442 E x)

theorem finite (A : Team T κ g i) (d u : Nat) : {E | A.Sent d u E}.Finite := by
  refine H.graph.finite_own ?_
  rintro E ⟨a,_,_,⟨h⟩⟩
  exact ⟨_,_,_,_,h.event⟩

noncomputable def sent (A : Team T κ g i) (d u : Nat) :=
  (A.finite d u).toFinset

theorem mem_sent : E ∈ A.sent d u ↔ A.Sent d u E := Set.Finite.mem_toFinset _

noncomputable def sender (A : Team T κ g i) (d u : Nat) (E : H.E) : Nat := by
  classical
  exact if h : A.Sent d u E then h.choose else 0

theorem sent_at (h : E ∈ A.sent d u) : A.sender d u E < 3 ∧
    ∃ x, Nonempty (((A (A.sender d u E)).body u).At d 2 442 E x) := by
  have he := mem_sent.mp h
  unfold sender
  rw [dite_eq_left he]
  exact he.choose_spec

theorem sender_eq (ha : a < 3) (hu : u < 256) (h : ((A a).body u).At d 2 442 E x) :
    A.sender d u E = a := by
  obtain ⟨hb,_,⟨k⟩⟩ := sent_at (mem_sent.mpr ⟨a,ha,x,⟨h⟩⟩ : E ∈ A.sent d u)
  have same := (Event.own.inj (h.event.symm.trans k.event)).1
  have eq : ((A a).thread u).2.1.val = ((A (A.sender d u E)).thread u).2.1.val :=
    congrArg (fun t : S.Thread => t.2.1.val) same
  rw [(A a).cta u (by omega),(A _).cta u (by omega)] at eq
  omega

noncomputable def count (A : Team T κ g i) (d u : Nat) (E : H.E) : Nat :=
  loaded ((A (A.sender d u E)).cells d u).exchange.bin 0 % 2^32

theorem once (he : E ∈ A.sent d u) (hf : F ∈ A.sent d u)
    (eq : A.sender d u E = A.sender d u F) : E = F := by
  obtain ⟨_,_,⟨h⟩⟩ := sent_at he
  have other := sent_at hf
  rw [←eq] at other
  obtain ⟨_,_,⟨k⟩⟩ := other
  obtain ⟨_,p,_,op⟩ := (((A _).body _).data d).published_only h.hit
  obtain ⟨_,q,_,_⟩ := (((A _).body _).data d).published_only k.hit
  obtain ⟨e,shape⟩ : ∃ e, h.z.own = [[e]] := by rw [op]; exact ⟨_,rfl⟩
  exact h.single k (p.trans q.symm) shape

end Team
end Lachesis.TopkMask.Radix
#print axioms Lachesis.TopkMask.Radix.Team.once
