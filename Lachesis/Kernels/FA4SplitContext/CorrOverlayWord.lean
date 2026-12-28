import Kernels.FA4SplitContext.CorrOverlayTrace
import Kernels.FA4SplitContext.CorrOverlayOrder
import Kernels.FA4SplitContext.OverlayRead
import Kernels.FA4SplitContext.W15Mb

/-! # From a visible output store back to the final matrix publication

Even a truncated graph that reaches a store must contain the publishing
commit. The final word has capacity one, hence its entire first phase
is present once the wait succeeds. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Overlay
open Front Flow Prepare Tile Exec Classical
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {x u v : Nat} {t : S.Thread} {w : H.E}

def FinalWord (H : History c S p f a) (x u : Nat) (A : Finset H.E) (i : H.E) :=
  H.X.MbWord A i ⟨1,by decide⟩ ∧ H.X.fp i = shared x (160+8*u) 8 ∧ A.card ≤ 1 ∧
    ∀ e ∈ A, ∃ j raw, Posted H x u j ∧
      H.X.ev e = .unit j (.signal (shared x (160+8*u) 8) (.mb 1 0) raw)

theorem FinalWord.witness {A : Finset H.E} {i r : H.E} {k : Nat} {z : Val}
    (word : FinalWord H x u A i)
    (arrived : H.X.ev r = .own t (t,k) 1 (.acc ⟨shared x (160+8*u) 8,
      .read (.strong .acquire .cta) (.wait (.parity false)) z⟩)) :
    H.X.SameFp r i ∧
    ∃ e ∈ A, ∃ j raw, Posted H x u j ∧
      H.X.ev e = .unit j (.signal (shared x (160+8*u) 8) (.mb 1 0) raw) := by
  have at_ : H.X.SameFp r i := by intro l; rw [In,In,W15.shared_fp arrived,word.2.1]
  have eq := (commit_phase H.ok word.1 word.2.2.1 arrived at_).1
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < A.card by rw [eq]; decide)
  exact ⟨at_,e,he,word.2.2.2 _ he⟩

/-- The transaction history at Q[stage]. The possible fifth contribution
is a rearm after the observation of the first completed phase. -/
def QueryWord (H : History c S p f a) (x stage : Nat) (C : Finset H.E) :=
  ∃ (D : Finset H.E) (i : H.E) (da : H.E → Nat) (dt : H.E → Int),
    H.X.MbObj D i ⟨1,by decide⟩ ∧ H.X.fp i = shared x (8*stage) 8 ∧
    (∀ a ∈ D, H.X.Reads a ∧ H.X.Writes a ∧ ¬H.X.IsInit a ∧ H.X.SameFp a i ∧
      H.X.wv a = (Upd.mbStep (da a) (dt a) (H.X.rv a)).getD (H.X.rv a)) ∧
    (∀ a ∈ C, dt a = 65536 * (da a : Int) - 16384) ∧ C.card ≤ 4 ∧ C.sum da ≤ 1 ∧
    (D = C ∨ ∃ z d td rd kd fd vd,
      D = insert z C ∧ da z = 1 ∧ dt z = 49152 ∧
      H.X.ev d = .own td rd kd (.acc ⟨fd, .read (.strong .acquire .cta)
        (.wait (.parity false)) vd⟩) ∧ H.X.SameFp d i ∧ H.X.po d z)

def QueryFill (H : History c S p f a) (x : Nat) (e : H.E) :=
  ∃ stage < 2, ∃ (C : Finset H.E), QueryWord H x stage C ∧
    ∃ (t : S.Thread) (k d : Nat) (j z : H.E) (raw : Val) (fp : List Location) (op : Op H.E .unit),
      H.X.ev j = .own t (t,k) d (.issue .bulkMb) ∧
      H.X.ev e = .unit j ⟨fp,op⟩ ∧ ((∃ src, op = .copy src) ∨ op = .write .weak 0) ∧
      (∀ l ∈ fp, ∃ k, l = (some 1,.byte "__dynamic_shmem__0" (some (x,none)) k)) ∧
      H.X.ev z = .unit j (.signal (shared x (8*stage) 8) (.mb 0 (-16384)) raw) ∧ z ∈ C

end Lachesis.FA4SplitContext.Corr.Fix.Overlay

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Overlay.FinalWord.witness
