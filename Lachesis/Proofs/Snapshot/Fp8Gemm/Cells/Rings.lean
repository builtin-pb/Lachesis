import Proofs.Snapshot.Fp8Gemm.Visit
import Proofs.Snapshot.Fp8Gemm.Grant.Address
import Proofs.Snapshot.Fp8Gemm.Iterations.Workers

/-! # What the accumulator ring's waits have seen

The interface between the counting of the accumulator words and the order of Tensor Memory's accesses: which event of
which thread, at which line and visit, each returned wait has observed. -/
namespace Lachesis.Gemm.Cells
open Front Project Flow Reader Prologue

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}

/-- Two CTAs of one pair. -/
def Paired (ℓ : KLaunch) (u w : Fin ℓ.nctas) : Prop := w = u ∨ w.val = Grant.mate ℓ u

/-- A lane of the MMA warp of the leading CTA of `u`'s pair. -/
structure Leads (ℓ : KLaunch) (u : Fin ℓ.nctas) (t : Thread ℓ) : Prop where
  pair : Paired ℓ u t.1
  lead : ℓ.clusters.rank t.1 % 2 = 0
  warp : t.2.val/32 = 0

/-- `e` is what thread `t` does first, or as a wait's query, at line `p` of visit `i`. -/
structure Event (v : View h runs G) (t : Thread ℓ) (p i k : Nat) : Prop where
  visit : v.Within t i k
  live : k < (runs t).length
  line : ((v.run t).st k).pc = p

/-- The four waits for the last uses of the accumulators, after the last visit. -/
def tail (n : Nat) : Nat := 1033 + 9*n

/-- `win` names each warp's elected lane, one for all elections (`Warp.Elections`). -/
structure Rings (v : View h runs G) (win : Nat → Nat → Fin 32) : Prop where
  /-- An epilogue lane's wait for its CTA's accumulator has seen the elected lane's commit of that visit. -/
  full : ∀ {t : Thread ℓ} {i k : Nat} {q : E}, 4 ≤ t.2.val/32 → Event v t 1401 i k → v.name q = .own t k 1 0 →
    ∃ m j s g fp w, Leads ℓ t.1 m ∧ Prologue.won win m = true ∧ Event v m 1013 i j ∧ v.name s = .unit m j (ℓ.clusters.rank t.1 % 2) 0 ∧
      G.ev s = .unit g (.signal fp (.mb 1 0) w) ∧ G.ev g = .own m (m,j) 0 (.issue .commit) ∧ G.Obs s q ∧ G.Sync s q
  /-- The MMA warp's wait before a visit has seen every epilogue lane of the pair give back the accumulator at each
  earlier visit that used it. -/
  empty : ∀ {t : Thread ℓ} {i i' k : Nat} {q : E}, Leads ℓ t.1 t → Event v t 887 i k → v.name q = .own t k 1 0 →
    i' < i → i' % 4 = i % 4 → ∀ x : Thread ℓ, Paired ℓ t.1 x.1 → 4 ≤ x.2.val/32 →
    ∃ j e, Event v x 1740 i' j ∧ v.name e = .own x j 0 0 ∧ G.Obs e q
  /-- So have the four waits after the last visit, together, for every visit. -/
  drained : ∀ {t : Thread ℓ} {i' n k : Nat} {q : E}, Leads ℓ t.1 t → k < (runs t).length → n < 4 →
    ((v.run t).st k).pc = tail n → v.name q = .own t k 1 0 → i' ≤ (v.book t).last → i' % 4 = ((v.book t).last+1+n) % 4 →
    ∀ x : Thread ℓ, Paired ℓ t.1 x.1 → 4 ≤ x.2.val/32 →
    ∃ j e, Event v x 1740 i' j ∧ v.name e = .own x j 0 0 ∧ G.Obs e q
  /-- The last wait of an MMA warp has seen every lane of the other CTA's arrive. -/
  close : ∀ {t : Thread ℓ} {k : Nat} {q : E}, t.2.val/32 = 0 → k < (runs t).length → ((v.run t).st k).pc = 1071 →
    v.name q = .own t k 1 0 → ∀ x : Thread ℓ, x.1.val = Grant.mate ℓ t.1 → x.2.val/32 = 0 →
    ∃ j e, j < (runs x).length ∧ ((v.run x).st j).pc = (if ℓ.clusters.rank x.1 % 2 = 0 then 1078 else 1065) ∧
      v.name e = .own x j 0 0 ∧ G.Obs e q

end Lachesis.Gemm.Cells
