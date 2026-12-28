import Kernels.FA4SplitContext.CorrNoUnits
import Kernels.FA4SplitContext.CorrColumns

/-! # Every correction unit belongs to an executed slice or a final load

The index includes entry into the loop, the ballot-dependent length of
all preceding sweeps and the conditional transposed stores between halves. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile
open Tile.Loader (Quiet NoCopy)
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {t : S.Thread} {i j r u d k g : Nat}
  {xs ys : List (Entry Location)} {x : Entry Location}

inductive AccessAt (H : History c S p f a) (B : Block c) (t : S.Thread) : Nat → Prop where
  | load {j u g : Nat} (hj : j<turns c B.b B.s) (hu : u<2) (hg : g<8)
      (run : (factors H B t (turns c B.b B.s-(j+1)) u).mask u ≠ 0) :
      AccessAt H B t (sliceAt H B t j u g)
  | store {j u g : Nat} (hj : j<turns c B.b B.s) (hu : u<2) (hg : g<8)
      (run : (factors H B t (turns c B.b B.s-(j+1)) u).mask u ≠ 0) :
      AccessAt H B t (sliceAt H B t j u g+1)
  | final {u g : Nat} (hu : u<2) (hg : g<16) : AccessAt H B t (finalAt H B t u g)

def UnitsAt (H : History c S p f a) (B : Block c) (t : S.Thread) (i : Nat)
    (xs : List (Entry Location)) :=
  ∀ ⦃d x⦄, xs[d]? = some x → ¬NoCopy x → AccessAt H B t (i+d)

theorem UnitsAt.quiet (h : Quiet xs) : UnitsAt H B t i xs := by
  intro d x get noise
  exact (noise (h x (List.mem_of_getElem? get))).elim

theorem UnitsAt.append (a : UnitsAt H B t i xs) (b : UnitsAt H B t (i+xs.length) ys) :
    UnitsAt H B t i (xs++ys) := by
  intro d x get noise
  by_cases lt : d<xs.length
  · rw [List.getElem?_append_left lt] at get
    exact a get noise
  rw [List.getElem?_append_right (by omega)] at get
  rw [show i+d=i+xs.length+(d-xs.length) by omega]
  exact b get noise

theorem UnitsAt.skip (h : NoCopy x) (b : UnitsAt H B t (i+1) xs) :
    UnitsAt H B t i (x::xs) :=
  append (xs:=[x]) (.quiet (Quiet.cons.mpr ⟨h,Quiet.nil⟩)) b

variable (H B t)

theorem units_one (lt : r<turns c B.b B.s) (hu : u<2) :
    UnitsAt H B t (cursor H B (B.roundIndex r u) t) (one t (factors H B t r) u) := by
  let j := turns c B.b B.s-1-r
  have hj : j < turns c B.b B.s := by unfold j; omega
  apply UnitsAt.append
  · refine .skip Unissued.named (.skip .load (.skip .meeting ?_))
    split
    · exact .quiet Quiet.nil
    rename_i run
    have back : turns c B.b B.s-(j+1)=r := by unfold j; omega
    rw [sweep]
    refine .skip .fence (.append ?_ (.quiet (Quiet.cons.mpr ⟨Unissued.wait,Quiet.cons.mpr
      ⟨Unissued.wait,Quiet.cons.mpr ⟨.fence,Quiet.nil⟩⟩⟩)))
    intro d x get _
    have rng : d<16 := (List.getElem?_eq_some_iff.mp get).1
    have firing : (factors H B t (turns c B.b B.s-(j+1)) u).mask u ≠ 0 := by rwa [back]
    have ix : B.roundIndex r u = 2*j+u := rfl
    by_cases even : d%2=0
    · convert AccessAt.load hj hu (g:=d/2) (by omega) firing using 1
      unfold sliceAt; rw [ix]; omega
    convert AccessAt.store hj hu (g:=d/2) (by omega) firing using 1
    unfold sliceAt; rw [ix]; omega
  exact .quiet (Quiet.cons.mpr ⟨.arrive,Quiet.cons.mpr ⟨.arrive,Quiet.nil⟩⟩)

theorem units_series (le : j ≤ turns c B.b B.s) :
    UnitsAt H B t (cursor H B (2*(turns c B.b B.s-j)) t) (series t (factors H B t) j) := by
  induction j with
  | zero => exact .quiet Quiet.nil
  | succ j ih =>
    have lt : j < turns c B.b B.s := le
    have at0 : B.roundIndex j 0 = 2*(turns c B.b B.s-(j+1)) := by unfold roundIndex; omega
    have at1 : B.roundIndex j 1 = B.roundIndex j 0+1 := rfl
    have at2 : 2*(turns c B.b B.s-j) = B.roundIndex j 1+1 := by unfold roundIndex; omega
    rw [series,← at0]
    refine .append (units_one H B t lt (by decide)) ?_
    rw [← advance H B t _ (by decide),← at1]
    refine .append (units_one H B t lt (by decide)) ?_
    rw [← advance H B t _ (by decide),← at2]
    exact ih lt.le

end Lachesis.FA4SplitContext.Corr.Fix.Block
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.units_series
