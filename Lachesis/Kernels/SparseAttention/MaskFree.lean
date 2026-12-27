import Kernels.SparseAttention.MaskTrail

/-! # A mask byte cannot be written again until the return wait

The next use of the same byte is three tiles later. The induction
allows a row boundary or even termination before then. -/

namespace Lachesis.SparseAttention.MaskRole
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i r p s j n I : Nat} {q : Tree} {jobs : List Nat}

def byteRec (t : Thread k) (I n : Nat) : Rec :=
  ⟨[[.acc ⟨[sm t.1 (229376+8*(I%3)+ln t)],.write .weak n⟩]],[]⟩

def writing (r : Rec) : Bool :=
  (r.own[0]?.bind (·[0]?)).any fun e => match e with
    | .acc ⟨_, .write ..⟩ => true
    | _ => false

theorem noWrite {I n : Nat} {r : Rec} (h : writing r = false) : byteRec t I n ≠ r := by
  rintro rfl
  cases h

def Freed (H : History k d) (t : Thread k) (I i : Nat) : Prop :=
  ∀ j, i ≤ j → ∀ n, (H.runs t)[j]? = some (byteRec t I n) →
    ∃ w < j, H.AtTick t w (.wait (229600+8*(I%3)) (I/3+1))

theorem bypass {a : Action} (tr : Trail H t i (.ask a fun _ _ => q))
    (other : ∀ m u v n, ¬a.effect m u v (byteRec t I n))
    (more : ∀ j, Trail H t j q → Freed H t I j) : Freed H t I i := by
  cases tr with
  | @ask _ j m _ _ x lo gap hit node tick tail =>
    intro l le n hw
    rcases lt_trichotomy l j with lt|rfl|lt
    · rw [gap l le lt] at hw
      cases hw
    · have h := node.2.2.2
      rw [Option.some.inj (hit.symm.trans hw)] at h
      exact (other _ _ _ _ h).elim
    · exact more _ tail _ lt _ hw

private theorem leave (tr : Trail H t i Tree.exit) : Freed H t I i := by
  refine bypass tr (by intro _ _ _ _; exact noWrite rfl) ?_
  intro j last
  cases last with
  | done empty =>
    intro l le n hw
    cases empty _ le _ hw

theorem reply {raw : Nat}
    (tr : Trail H t i (Tree.response t.1 p (257+ln t) raw q))
    (more : ∀ j, Trail H t j q → Freed H t I j) : Freed H t I i := by
  refine bypass tr (by intro _ _ _ _; exact noWrite rfl) fun _ tr => ?_
  refine bypass tr (by intro _ _ _ _; exact noWrite rfl) fun _ tr => ?_
  exact bypass tr (by intro _ _ _ _; exact noWrite rfl) more

private theorem reached (tr : Trail H t i (Tree.wait t.1 (229600+8*(I%3)) (I/3+1) q)) :
    Freed H t I i := by
  cases tr with
  | @ask _ j m _ _ x lo gap hit node tick tail =>
    intro l le n hw
    rcases lt_trichotomy l j with lt|rfl|lt
    · rw [gap l le lt] at hw
      cases hw
    · have h := node.2.2.2
      rw [Option.some.inj (hit.symm.trans hw)] at h
      exact (noWrite (by rfl) h).elim
    · exact ⟨_,lt,tick _ rfl⟩

theorem forward (lt : I < s) (tr : Trail H t i (Tree.maskTiles t r q s j n))
    (more : ∀ j, s+n ≤ I+3 → Trail H t j q → Freed H t I j) (near : s ≤ I+3) :
    Freed H t I i := by
  induction n generalizing i s j with
  | zero => exact more _ near tr
  | succ n ih =>
    rw [Tree.maskTiles,Tree.emitMask] at tr
    refine bypass tr (by intro _ _ _ _; exact noWrite rfl) fun _ tr => ?_
    rcases near.eq_or_lt with eq|same
    · have h₁ : s%3 = I%3 := by omega
      have h₂ : s/3 = I/3+1 := by omega
      -- Only the wait is needed in this case.
      rw [h₁,h₂] at tr
      exact reached tr
    · refine bypass tr (by intro _ _ _ _; exact noWrite rfl) fun _ tr => ?_
      refine bypass tr ?_ fun _ tr => ?_
      · intro m u v x he
        change byteRec t I x = byteRec t s (maskByte k r (64*j+8*ln t)%2^8) at he
        have hn : I%3 ≠ s%3 := by omega
        simp [byteRec,sm,hn] at he
      refine bypass tr (by intro _ _ _ _; exact noWrite rfl) fun _ tr => ?_
      exact ih (by omega) tr (fun j b => more j (by omega)) (by omega)

theorem freedRows (lt : I < s) (near : s ≤ I+3)
    (tr : Trail H t i (Tree.maskRows t r p s jobs)) : Freed H t I i := by
  induction jobs generalizing s i p r with
  | nil => exact leave tr
  | cons x xs ih =>
    rw [Tree.maskRows] at tr
    refine bypass tr (by intro _ _ _ _; exact noWrite rfl) fun _ tr => ?_
    exact forward lt tr (fun _ bound q => reply q (fun _ tail => ih (by omega) bound tail)) near

end Lachesis.SparseAttention.MaskRole
#print axioms Lachesis.SparseAttention.MaskRole.freedRows
