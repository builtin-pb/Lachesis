import Kernels.TopkMask.RadixPositions

/-! # Positions of the increments in the two histograms

The first global operation can only be an add of the full shared
count. Omitting a zero add can move the clear one position earlier,
but never gives it the instruction label of the increment. -/

namespace Lachesis.TopkMask.Radix
open Front

variable {S : Launches} {t : S.Thread} {i phase d j k u : Nat} {z : Record}

namespace PassData
variable (x : PassData)

theorem zero_get (i phase d : Nat) (hu : t.2.2.val < 256) :
    (x.segment t i phase d 0)[1]? =
      some (381,Action.writes .weak [Lane.sharedWord t (4*t.2.2.val)] [0]) := by
  rw [segment,initial,ite_eq_left hu]
  rfl

theorem bin_get (i phase d : Nat) (hu : t.2.2.val < 256) :
    (x.segment t i phase d 2)[0]? =
      some (439,Action.reads [Lane.sharedWord t (4*t.2.2.val)] x.exchange.bin.1) := by
  dsimp only [segment,Exchange.sent]
  rw [ite_eq_left hu]
  rfl

theorem clear_get (i phase d : Nat) (hc : t.2.1.val % 3 = 0) (hu : t.2.2.val < 256) :
    (x.segment t i phase d 2)[(Exchange.sent t ((4*i+d)%3) x.exchange.bin x.exchange.old).length]? =
      some (452,Action.writes .weak [stateWord t (Scan.offset t ((4*i+d+1)%3))] [0]) := by
  rw [segment,List.getElem?_append_right (le_refl _),Nat.sub_self,Exchange.cleared,
    ite_eq_left ⟨hc,hu⟩]
  rfl

/-- A global increment must have been issued by a histogram lane at
position one. Its operand is the exact reply to that lane's load. -/
theorem published_only (h : (x.segment t i phase d 2)[k]? = some (442,z)) :
    t.2.2.val < 256 ∧ k = 1 ∧
    AluOp.apply (.setp .eq 32 true) [loaded x.exchange.bin 0,0] = 0 ∧
    z = Action.add (stateWord t (Scan.offset t ((4*i+d)%3))) (loaded x.exchange.bin 0)
      x.exchange.old true := by
  let sent := Exchange.sent t ((4*i+d)%3) x.exchange.bin x.exchange.old
  rw [segment] at h
  have pos : k < sent.length := by
    by_contra! late
    rw [List.getElem?_append_right late] at h
    have wrong := List.mem_of_getElem? h
    unfold Exchange.cleared at wrong
    split at wrong <;> simp at wrong
  rw [List.getElem?_append_left pos] at h
  dsimp only [sent,Exchange.sent] at h
  split at h
  · rename_i hu
    cases k with
    | zero => simp at h
    | succ k =>
      split at h
      · rename_i yes
        cases k with
        | zero => exact ⟨hu,rfl,yes,(Prod.mk.inj (Option.some.inj h.symm)).2⟩
        | succ k => simp at h
      · simp at h
  · simp at h

theorem published_get {g : Launched} {n c : Nat} {row : Nat → Nat} {p : Nat}
    (i phase d : Nat) (hu : t.2.2.val < 256) (hc : c < 3)
    (call : Call n j g)
    (bin : loaded x.exchange.bin 0 = blockCount g.ℓ row d p t.2.2.val c)
    (positive : blockCount g.ℓ row d p t.2.2.val c ≠ 0) :
    (x.segment t i phase d 2)[1]? =
      some (442,Action.add (stateWord t (Scan.offset t ((4*i+d)%3)))
        (blockCount g.ℓ row d p t.2.2.val c) x.exchange.old true) := by
  dsimp only [segment,Exchange.sent]
  rw [ite_eq_left hu,bin,ite_eq_left ((blockCount_publishes call hc).mpr positive)]
  rfl

end PassData

end Lachesis.TopkMask.Radix
#print axioms Lachesis.TopkMask.Radix.PassData.published_only
#print axioms Lachesis.TopkMask.Radix.PassData.published_get
