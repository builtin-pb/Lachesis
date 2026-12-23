import Proofs.Kit.One

/-!
# Last writes at one Tensor Memory cell

A phase is one key block in the CTA's stream. In both kinds of cell
there are eight products, each reading the preceding result when it
accumulates. Then a lane may load and store the cell. The score cell
can also feed PV. A rescaling can be skipped, so the next phase can
take its carry directly from product seven. The synchronization proof
of each kernel supplies the order between these operations.
-/

namespace Lachesis.FA4.Out

variable {I : Ids} [I.One] {E : Type} {G : Exec I E}

/-- Each predicate refers to an access at the fixed cell. The two
indices on a product are the phase and the piece within that phase. -/
structure Cell (E : Type) where
  product : Nat → Nat → E → Prop
  lane : Nat → E → Prop
  feed : Nat → E → Prop

namespace Cell

variable {c : Cell E} {z y j k : Nat} {w r x : E}

def Classified (c : Cell E) (x : E) : Prop :=
  ∃ z, (∃ j, c.product z j x) ∨ c.lane z x

/-- The base causes needed to apply the model's last-writer lemma.
A read of C and a write of D within one instruction use dependency. -/
def Last (c : Cell E) (G : Exec I E) (w r : E) : Prop :=
  G.BaseCause w r ∧ ∀ x, c.Classified x → G.Writes x → x ≠ w →
    G.BaseCause x w ∨ G.BaseCause r x ∨ G.Dep r x

structure Ordered (c : Cell E) (G : Exec I E) : Prop where
  piece : ∀ {z j x}, c.product z j x → j < 8
  pipe : ∀ {z j y k w x}, c.product z j w → c.product y k x → (G.Writes w ∨ G.Writes x) →
    (z < y ∨ z = y ∧ j < k) → G.BaseCause w x
  unique : ∀ {z j w x}, c.product z j w → c.product z j x → G.Writes w → G.Writes x → w = x
  dep : ∀ {z j r x}, c.product z j r → c.product z j x → G.Reads r → G.Writes x → G.Dep r x
  publish : ∀ {z j y w x}, c.product z j w → c.lane y x → z ≤ y → G.BaseCause w x
  release : ∀ {z y k w x}, c.lane z w → c.product y k x → z < y → G.BaseCause w x
  transfer : ∀ {z y w x}, c.lane z w → c.lane y x → G.Writes x → z ≤ y →
    (G.Writes w → z < y) → G.BaseCause w x
  store : ∀ {z w x}, c.lane z w → c.lane z x → G.Writes w → G.Writes x → w = x
  pack : ∀ {z w r}, c.lane z w → G.Writes w → c.feed z r → G.BaseCause w r
  reuse : ∀ {z y k r x}, c.feed z r → c.product y k x → G.Writes x → z < y → G.BaseCause r x
  later : ∀ {z y r x}, c.feed z r → c.lane y x → z < y → G.BaseCause r x

namespace Ordered

variable (h : Ordered c G)
include h

/-- Either the next reduction piece reads this result, or the lane
loads the last one. Used for QK and PV, including the final drain. -/
theorem reduction (a : c.product z j w) (hw : G.Writes w) (hr : G.Reads r)
    (next : c.product z (j+1) r ∨ j = 7 ∧ c.lane z r)
    (disjoint : ¬G.Writes r) : c.Last G w r := by
  constructor
  · rcases next with b | ⟨-,b⟩
    · exact h.pipe a b (.inl hw) (.inr ⟨rfl,Nat.lt_succ_self _⟩)
    exact h.publish a b le_rfl
  rintro x ⟨y,⟨k,b⟩ | b⟩ hx ne
  · rcases lt_trichotomy y z with hp|rfl|hp
    · exact .inl (h.pipe b a (.inl hx) (.inl hp))
    · rcases lt_trichotomy k j with hk|rfl|hk
      · exact .inl (h.pipe b a (.inl hx) (.inr ⟨rfl,hk⟩))
      · exact (ne (h.unique b a hx hw)).elim
      rcases next with d | ⟨he,-⟩
      · rcases Nat.eq_or_lt_of_le (show j+1 ≤ k from hk) with rfl|lt
        · exact .inr (.inr (h.dep d b hr hx))
        exact .inr (.inl (h.pipe d b (.inr hx) (.inr ⟨rfl,lt⟩)))
      have := h.piece b
      omega
    · rcases next with d | ⟨-,d⟩
      · exact .inr (.inl (h.pipe d b (.inr hx) (.inl hp)))
      exact .inr (.inl (h.release d b hp))
  · rcases lt_or_ge y z with hp|hp
    · exact .inl (h.release b a hp)
    rcases next with d | ⟨-,d⟩
    · exact .inr (.inl (h.publish d b hp))
    exact .inr (.inl (h.transfer d b hx hp (fun bad => (disjoint bad).elim)))

/-- The packed P word comes after the entire QK chain. -/
theorem packed (a : c.lane z w) (hw : G.Writes w) (d : c.feed z r) :
    c.Last G w r := by
  refine ⟨h.pack a hw d,?_⟩
  rintro x ⟨y,⟨k,b⟩ | b⟩ hx ne
  · rcases le_or_gt y z with hp|hp
    · exact .inl (h.publish b a hp)
    exact .inr (.inl (h.reuse d b hx hp))
  rcases lt_trichotomy y z with hp|rfl|hp
  · exact .inl (h.transfer b a hw hp.le (fun _ => hp))
  · exact (ne (h.store b a hx hw)).elim
  exact .inr (.inl (h.later d b hp))

/-- A correction store, when present, replaces the last PV product
as the source of the next block's initial C. -/
theorem carry (src : (c.product z 7 w ∧ ∀ x, c.lane z x → G.Writes x → False) ∨ c.lane z w)
    (hw : G.Writes w) (d : c.product (z+1) 0 r) (hr : G.Reads r) :
    c.Last G w r := by
  constructor
  · rcases src with ⟨a,-⟩ | a
    · exact h.pipe a d (.inl hw) (.inl (Nat.lt_succ_self _))
    exact h.release a d (Nat.lt_succ_self _)
  rintro x ⟨y,⟨k,b⟩ | b⟩ hx ne
  · rcases le_or_gt y z with hp|hp
    · left
      rcases src with ⟨a,-⟩ | a
      · rcases hp.lt_or_eq with lt | rfl
        · exact h.pipe b a (.inl hx) (.inl lt)
        rcases (show k ≤ 7 by have := h.piece b; omega).lt_or_eq with hk|rfl
        · exact h.pipe b a (.inl hx) (.inr ⟨rfl,hk⟩)
        exact (ne (h.unique b a hx hw)).elim
      exact h.publish b a hp
    right
    rcases (show z+1 ≤ y from hp).lt_or_eq with lt|rfl
    · exact .inl (h.pipe d b (.inr hx) (.inl lt))
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · exact .inr (h.dep d b hr hx)
    exact .inl (h.pipe d b (.inr hx) (.inr ⟨rfl,hk⟩))
  rcases lt_trichotomy y z with hp|rfl|hp
  · left
    rcases src with ⟨a,-⟩ | a
    · exact h.release b a hp
    exact h.transfer b a hw hp.le (fun _ => hp)
  · rcases src with ⟨-,skip⟩ | a
    · exact (skip x b hx).elim
    exact (ne (h.store b a hx hw)).elim
  exact .inr (.inl (h.publish d b hp))

end Ordered
end Cell
end Lachesis.FA4.Out
