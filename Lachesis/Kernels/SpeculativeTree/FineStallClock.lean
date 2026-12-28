import Kernels.SpeculativeTree.FineStallPending

/-! # Progress with different meeting counts in different warps

First minimize the number of completed CTA barriers. A pending warp
wait at this number would have a least meeting number. All lanes have
entered that meeting, since a preceding CTA wait would belong to an
earlier barrier. Thus each thread at this number is already waiting at
the CTA stage, and all threads have posted its arrival. -/

namespace Lachesis.SpeculativeTree.Stall
open Front Exec

def ticks (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m+1 => ticks f m + (f m).toNat

theorem ticks_mono (f : Nat → Bool) : Monotone (ticks f) :=
  monotone_nat_of_le_succ (fun i => by rw [ticks]; omega)

theorem ticks_step {f : Nat → Bool} {m j : Nat} (bar : f m) (lt : m < j) :
    ticks f m < ticks f j := by
  have a := ticks_mono f (show m+1 ≤ j from lt)
  rw [ticks,bar,Bool.toNat_true] at a
  exact a

variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  (σ : Stall S n calls) (t : S.Thread) (m : Nat)

def Offered : Prop :=
  ∃ a q k s v, σ.H.X.ev a = .own t q k
    (.acc ⟨[(S.prog.env t).meet full m],.rmw s .rendezvousArrive none v⟩)

def Arrived : Prop :=
  ∃ j a pc v, (σ.runs t)[j]? = some (Dispatch.barrier (S:=S) t a pc v) ∧
    σ.H.Posted t j 2 ∧ σ.H.barIndex t j = m

def WarpWait : Prop :=
  ∃ b, σ.Waiting t b ∧ ∃ i v, σ.X.ev b = .own t (t,i) 1
    (.acc ⟨[(S.prog.env t).meet full m],.read .weak
      (.wait (.reached ((S.prog.env t).peers full))) v⟩)

def CtaWait : Prop :=
  ∃ b, σ.Waiting t b ∧ ∃ i a pc v x, (σ.runs t)[i]? = some (Dispatch.barrier (S:=S) t a pc v) ∧
    σ.X.ev b = .own t (t,i) 3 x ∧ σ.H.barIndex t i = m

/-- 'm' meetings have completed. The next one has at least posted its offer. -/
structure Position (N : Nat) (f : Nat → Bool) : Prop where
  offered : ∀ j ≤ m, j < N → σ.Offered t j
  arrived : ∀ p < ticks f m, σ.Arrived t p
  now : (m = N ∧ σ.Finished t) ∨
    m < N ∧ (σ.WarpWait t m ∨ (f m ∧ σ.CtaWait t (ticks f m)))

variable {σ t m}

theorem CtaWait.arrived (w : σ.CtaWait t m) : σ.Arrived t m := by
  obtain ⟨b,wait,i,a,pc,v,x,rec,ev,ord⟩ := w
  exact ⟨i,a,pc,v,rec,σ.before wait.1 ev (.inr ⟨rfl,by decide⟩),ord⟩

theorem WarpWait.blocked {k : Nat} (round : σ.Round k) (ht : t.1.val = k)
    (w : σ.WarpWait t m) (all : ∀ u : S.Thread, u.1 = t.1 → u.2.1.val = t.2.1.val →
      u.2.2.val/32 = t.2.2.val/32 → σ.Offered u m) : False := by
  obtain ⟨b,wait,_,_,ev⟩ := w
  exact σ.meet_answer (round.blocked _ ht _ wait) ev all

theorem CtaWait.blocked {k : Nat} (round : σ.Round k) (ht : t.1.val = k)
    (w : σ.CtaWait t m) (all : ∀ u : S.Thread, u.1 = t.1 → u.2.1.val = t.2.1.val →
      σ.Arrived u m) : False := by
  obtain ⟨b,wait,i,a,pc,v,x,rec,ev,ord⟩ := w
  subst m
  exact σ.bar_answer (round.blocked _ ht _ wait) wait.1 rec ev all

end Lachesis.SpeculativeTree.Stall
