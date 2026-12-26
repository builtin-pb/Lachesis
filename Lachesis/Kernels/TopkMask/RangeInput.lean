import Kernels.TopkMask.RangeEvents

/-! # Input memory

Apart from the three-block protocol, a global read is a single word
of the k tensor or a single word of logits. Each is a plain weak read
in its own launch. This holds for an admitted prefix. -/

namespace Lachesis.TopkMask.History
open Front Exec VectorPass

variable {S : Launches} {t : S.Thread} {H : History S} {E : H.E}
    {n m r pc i j k : Nat} {x : Ev (Option Nat × Loc)} {z : Record}
    {l : Option Nat × Loc} {xs : Actions}

def Input (H : History S) (E : H.E) : Prop :=
  ∃ t : S.Thread, ∃ q s a o v, (a = 1 ∨ a = 2) ∧ o % 4 = 0 ∧
    o + 4 ≤ (if a = 1 then 4 * rows S.launches[t.1].ℓ
      else 4 * rows S.launches[t.1].ℓ * vocab S.launches[t.1].ℓ) ∧
    H.X.ev E = .own t q s (.acc ⟨(List.range 4).map
      (fun b => (some t.1.val, .heap a (o+b))), .read .weak .ret v⟩)

namespace Input

theorem logits {v : Val} {a b : Nat}
    (hr : r < rows S.launches[t.1].ℓ) (ha : a < count t) (hb : b < 4)
    (he : H.X.ev E = .own t (t,n) k (.acc ⟨heapWord t r a b 2,.read .weak .ret v⟩)) :
    H.Input E := by
  obtain ⟨_,hc⟩ := H.call t.1
  exact ⟨t,_,k,2,offset S.launches[t.1].ℓ r (col t a b),v,.inr rfl,by simp [offset],
    (hc.word_bounds hr (col_bound H ha hb)).2.2,he⟩

theorem no_write (h : H.Input E) : ¬H.X.Writes E := by
  obtain ⟨_,_,_,_,_,_,_,_,_,he⟩ := h
  simp [Writes,acc?,he,Op.writes]

end Input

/-- A global access is classified once, without a premise on whether
the public caller wants its read, write, or both halves of an atomic. -/
inductive Global (H : History S) (E : H.E) (t : S.Thread) : Prop
  | state : H.StateAccess E t → Global H E t
  | input : H.Input E → Global H E t
  | output (r c : Nat) : r < rows S.launches[t.1].ℓ → c < vocab S.launches[t.1].ℓ →
      H.Word E t 3 (offset S.launches[t.1].ℓ r c) → ¬H.X.Reads E → Global H E t

end Lachesis.TopkMask.History
