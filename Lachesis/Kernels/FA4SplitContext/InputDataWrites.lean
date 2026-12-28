import Kernels.FA4SplitContext.InputFills
import Kernels.FA4SplitContext.InputBottomData
import Kernels.FA4SplitContext.FProtectedGraph

/-! # Data writers in forward shared memory

The loader contributes either a clipped strip or its zero tail. The
strip copies the source value. Its read cannot return leftover contents,
and the value argument along the source chain excludes object states. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Payload
open Front Flow Exec Corr.Fix
open Dispatch (Location)
open Output (atByte used)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x j i k : Nat}
  {w d z : H.E} {b : Access Location H.E .unit} {y : Ev Location}

theorem unit_origin (ht : t.1.val=1) (hx : t.2.1.val=x)
    (ev : H.X.ev w=.unit z b) (issue : H.X.ev z=.own t (t,i) k y) :
    H.X.originCta w=H.X.home (atByte x j) := by
  rw [Bottom.home,originCta,ev]
  simp only [ctaOf,thOf,issue,H.cta_location,ht,hx]

private theorem copied (num : (H.X.rv d).obj=false) : ∃ n, H.X.rv d=.num n := by
  have clear : H.X.rv d≠.leftover := by
    by_cases rd : H.X.Reads d
    · exact H.ok.rv_ne_leftover rd
    unfold Exec.Reads at rd
    unfold rv
    cases acc : H.X.acc? d with
    | none => simp
    | some op =>
      rw [acc] at rd
      simp only [Option.any_some,Op.reads] at rd
      change op.2.rv?.getD (.num 0) ≠ .leftover
      cases val : op.2.rv? with
      | none => decide
      | some v => rw [val] at rd; exact (rd rfl).elim
  cases v : H.X.rv d <;> simp [v,Val.obj] at num clear ⊢

private theorem strip {B : Block c} {A : Loader.Runner H B t}
    (event : A.StripWrite i w) (num : (H.X.wv w).obj=false) :
    H.X.Data w ∧ ¬H.X.Reads w ∧ ∃ n, H.X.wv w=.num n := by
  obtain ⟨_,_,_,_,_,⟨d,ev⟩|ev⟩ := event
  · refine ⟨.copy ev,by simp [Exec.Reads,acc?,ev,Op.reads],?_⟩
    rw [wv,acc?,ev] at num ⊢
    exact copied (H:=H) (d:=d) num
  exact ⟨.unit_write ev,by simp [Exec.Reads,acc?,ev,Op.reads],
    0,by rw [wv,acc?,ev]⟩

theorem sender (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (U : H.Units)
    (hj : used j) (wr : H.X.Writes w) (ni : ¬H.X.IsInit w) (hit : H.X.In w (atByte x j)) :
    H.X.originCta w=H.X.home (atByte x j) ∧ H.X.Data w ∧ ¬H.X.Reads w ∧
      ∃ n, H.X.wv w=.num n := by
  rcases output_owner F hj wr ni hit with ⟨_,_,_,_,v,ht,hx,_,ev⟩|⟨lo,z,b,ev⟩
  · exact ⟨Bottom.origin ht hx ev,.write ev,by simp [Exec.Reads,acc?,ev,Op.reads,Op.mapR],
      v,by rw [wv,acc?,ev]; rfl⟩
  obtain ⟨t,i,y,mk,eq⟩ := Overlay.Query.from_unit F ev wr hit (.inr lo)
  obtain rfl := eq lo
  have who : H.X.thOf w=some t := by simp [thOf,ev,mk.ev]
  obtain ⟨B,⟨A⟩⟩ := Async.elected F D G R mk.ht mk.warp (Async.issued ev who)
  refine ⟨unit_origin mk.ht rfl ev mk.ev,?_⟩
  have num := Numeric.source (Numeric.links F) wr hit (.shared _ _ hj.1 (.inr (by omega)))
  rcases A.writer U lo ev hit wr with
    ⟨_,_,_,_,g⟩|⟨_,_,_,_,g⟩|⟨_,_,_,_,g⟩ <;> exact strip g num

end Lachesis.FA4SplitContext.Tile.Input.Payload
#print axioms Lachesis.FA4SplitContext.Tile.Input.Payload.sender
