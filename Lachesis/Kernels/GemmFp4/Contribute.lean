import Kernels.GemmFp4.Signals
import Kernels.GemmFp4.BoxRecord
import Kernels.GemmFp4.LedgerLabel

/-! # Each contributor issues its prescribed update -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec
open Flow (State Took)
set_option maxRecDepth 30000
set_option maxHeartbeats 2200000

variable {ℓ : KLaunch} {w : Word} {n : Nat} {q : Seat} {t : Thread ℓ} {c : Slot} {f : Ref}

def Ref.issue : Ref → Nat | .own _ j => j | .unit j _ => j

def Ref.posts (f : Ref) (r : StepOut Loc) (fp : List Loc) (u : Upd) : Prop :=
  (∃ o sc y, f = .own 0 0 ∧ (r.own[0]?).bind (·[0]?) = some
    (.acc ⟨fp,.rmw (.strong (.relaxed,o) sc) u (some .ret) y⟩)) ∨
  ∃ i j op y, f = .unit i j ∧ (r.own[0]?).bind (·[i]?) = some (.issue op) ∧
    (r.unit[i]?).bind (·[j]?) = some (.signal fp u y)

theorem Pays.record (h : Contract ℓ text.program) (real : w.Real ℓ)
    (due : q ∈ due w) (pay : Pays ℓ w n q t c.spot f) (made : Made t (wins ℓ t) c.spot)
    {r : StepOut Loc} {s z : State}
    (run : Took ((ℓ.prog text.program).env t) s (callAt t c.spot (data s)) r z) :
    f.posts r w.fp (w.mode.upd (w.position q)) := by
  obtain ⟨line,fits,_⟩ := pay.line due
  have g := gives (x := data s) h made line
  generalize callAt t c.spot (data s) = i at g run
  cases g with
  | arrive real' due' names pay' tx =>
    obtain rfl := fits.first (pay'.line due').2.1
    obtain ⟨rfl,rfl,rfl⟩ := pay.label real real' due due' pay'
    obtain ⟨_,rfl⟩ := arrival_record (h.mbar names real.off.1 real.off.2) tx.2 run
    rw [tx.1]
    exact .inl ⟨_,_,_,rfl,rfl⟩
  | commit all =>
    obtain ⟨_,_,_,_,due',_,_,pay',_⟩ := all 0 (by decide)
    obtain ⟨i,two,rfl⟩ := pay.twin (fits.second (pay'.line due').2.1)
    obtain ⟨_,_,_,real',due',home,rfl,pay',upd⟩ := all i two
    obtain ⟨rfl,rfl,rfl⟩ := pay.label real real' due due' pay'
    obtain ⟨_,_,rfl⟩ := h.commit_record real.off.1 real.off.2 run
    rw [upd,Word.fp,home]
    interval_cases i <;> exact .inr ⟨_,_,_,_,rfl,rfl,rfl⟩
  | load hi big pay' brings into placed box =>
    rename_i g _ _ _ _ _ _ _
    obtain ⟨due',upd⟩ := brings_due (rank_lt t) brings (z := pair t) (g := g)
    obtain rfl := fits.third (pay'.line due').2.1
    obtain ⟨rfl,rfl,rfl⟩ := pay.label (w' := .full (pair t) g) real ⟨big,hi⟩ due due' pay'
    obtain ⟨_,_,_,_,_,rfl,_⟩ := h.box_record hi into placed box run
    rw [upd]
    exact .inr ⟨_,_,_,_,rfl,rfl,rfl⟩

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Pays.record
