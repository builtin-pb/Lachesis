import Kernels.FA4Backward.Main.ForwardRestricted

/-! # Recording the signal, multicast and complete-tx of a passed action -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Exec

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j n k m r p c : Nat} {b : Bool}

variable {f : List Place} {wr : Wr} {sc : Scope}

open private signal_visible from Kernels.FA4Backward.Main.ForwardPeer in
theorem fired (ready : Indexed σ D t (pos t) i)
    (hit : (actions D t)[i]? = some (.signal f sc wr k)) :
    ∃ v a, (σ.H.runs t)[pos t i]? = some (signalRecord f sc wr k v) ∧
      σ.H.X.ev a = .own t (t,pos t i) 0
        (.acc ⟨f,.rmw (.strong (.relaxed,wr) sc) (.mb 1 k) (some .ret) (v.own 0)⟩) := by
  obtain ⟨_,_,hr,⟨⟨v,rfl⟩,_⟩,cov⟩ := ready _ hit (fun _ _ sh => signal_visible sh)
  obtain ⟨a,ev⟩ := cov (k:=0) (j:=0)
    (y:=.acc ⟨f,.rmw (.strong (.relaxed,wr) sc) (.mb 1 k) (some .ret) (v.own 0)⟩)
    (by rw [ownAt,hr]; rfl)
  exact ⟨v,a,hr,ev⟩

theorem bothRanks (before : σ.Earlier 1) (h : Active D t)
    (ready : Indexed σ D t (pos t) i) (hit : (actions D t)[i]? = some (.commitBoth t p))
    (rank : k < 2) :
    ∃ v o a, (σ.H.runs t)[pos t i]? = some (reported t p v) ∧
      σ.H.X.ev o = .own t (t,pos t i) 0 (.issue .commit) ∧
      σ.H.X.ev a = .unit o (.signal (sharedBytes (block t+k) p 8) (.mb 1 0) (v.unit k 0)) := by
  obtain ⟨_,_,hr,⟨⟨v,rfl⟩,_⟩,cov⟩ := ready _ hit (by
    rintro _ _ ⟨⟨_,rfl⟩,_⟩ hid
    cases hid.1)
  obtain ⟨o,a,issue,sig⟩ := completed (k:=k) (j:=0) (op:=.commit)
    (f:=sharedBytes (block t+k) p 8) (upd:=.mb 1 0) (v:=v.unit k 0)
    before h hr cov (by interval_cases k <;> rfl) (by interval_cases k <;> rfl)
  exact ⟨v,o,a,hr,issue,sig⟩

theorem copied (before : σ.Earlier 1) (h : Active D t)
    {ls ld lf : List Place} {x y : Told → Val} {z : Act}
    (ready : Indexed σ D t (pos t) i) (hit : (actions D t)[i]? = some z)
    (kind : ∀ ⦃m r⦄, shape t z m r →
      ∃ v, r = tileRec ls ld f lf k (x v) (y v)) :
    ∃ v o a, (σ.H.runs t)[pos t i]? = some (tileRec ls ld f lf k (x v) (y v)) ∧
      σ.H.X.ev o = .own t (t,pos t i) 0 (.issue .bulkMb) ∧
      σ.H.X.ev a = .unit o (.signal f (.mb 0 (-k)) (y v)) := by
  obtain ⟨_,_,hr,s,cov⟩ := ready _ hit (by
    intro _ _ sh hid
    obtain ⟨_,rfl⟩ := kind sh
    cases hid.1)
  obtain ⟨v,rfl⟩ := kind s
  obtain ⟨o,a,issue,sig⟩ := completed (k:=0) (j:=2) (op:=.bulkMb) (f:=f)
    (upd:=.mb 0 (-k)) (v:=y v) before h hr cov rfl rfl
  exact ⟨v,o,a,hr,issue,sig⟩

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.copied
#print axioms Lachesis.Backward.Main.Forward.bothRanks
