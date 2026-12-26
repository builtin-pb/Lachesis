import Kernels.GemmFp4.CellsUse
import Kernels.GemmFp4.Refill
/-! # Calls needed at the ends of a turn -/
namespace Lachesis.GemmFp4.Cells
open Front Static Warp Exec Stall
open Flow (Took State)
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {nm : E → Name (Thread ℓ) Loc}
  (adm : ℓ.Admits text.program) (h : Contract ℓ text.program)
  (hr : (ℓ.prog text.program).Runs runs) (hx : (ℓ.prog text.program).Executes runs G) (ad : G.Admitted)
  (key : ∀ e, (ℓ.prog text.program).evAt runs (nm e) = some ((G.ev e).mapE nm))
  (inj : Function.Injective nm)
  (total : ∀ v, ((ℓ.prog text.program).evAt runs v).isSome → ∃ e, nm e = v)
  {s t t' : Thread ℓ} {i i' k k' q q' j j' n n' m m' u a b : Nat} {p p' : Spot}
  {e f g g' x y w : E} {o o' : AsyncOp} {X Y : Access Loc E .unit} {r r' : StepOut Loc}

variable {win : Bool}
/-- A place of a turn is one of the launch's. -/
theorem _root_.Lachesis.GemmFp4.Did.inside {b q : Nat} (a : Did runs t ⟨1,i,b,k,q⟩ m r) : i < turns ℓ (pair t) := by
  rcases made_legs.mp a.made with ⟨h,_⟩ | ⟨i',hi,⟨h,_⟩ | ⟨_,_,h,_⟩ | ⟨h,_⟩⟩ | ⟨h,_⟩ <;> injection h
  all_goals omega


theorem lead_one (a : Lead t (wins ℓ t)) (b : Lead s (wins ℓ s)) (same : pair t = pair s) : t = s :=
  picks_one (by rw [← home_even a.first,← home_even b.first,same]) (by decide) a.warp b.warp a.won b.won

theorem lane_zero (h : t.2.val = 0) : kind t = 0 := by unfold kind; rw [h]; rfl

theorem mem_ctas (h : Contract ℓ text.program) (t : Thread ℓ) : t.1.val < 2 * crowd ℓ := t.1.isLt.trans_eq h.ctas


theorem made_epilogue (low : kind t < 4) (hi : i < turns ℓ (pair t)) : Made t win ⟨1,i,0,0,724⟩ ∧ Made t win ⟨1,i,0,0,725⟩ ∧ Made t win ⟨1,i,1,1,753⟩ ∧
    Made t win ⟨1,i,1,1,754⟩ ∧ Made t win ⟨1,i,1,1,757⟩ := by
  have w : kind t ≠ 4 ∧ kind t ≠ 5 := by omega
  have turn {q : Nat} (line : q = 724 ∨ q = 725) : Made t win ⟨1,i,0,0,q⟩ :=
    (calls_opening (by rcases line with rfl | rfl <;> decide)).mpr ⟨hi,by simpa [Role.inOpening,role,w] using line⟩
  have strip {q : Nat} (line : q ∈ [753,754,757]) : Made t win ⟨1,i,1,1,q⟩ :=
    (calls_strip low ((by decide : ∀ q ∈ [753,754,757], q ∈ control) _ line)).mpr ⟨hi,by decide,by simp [Role.inStep,role,w]; exact .inr (by simpa using line)⟩
  exact ⟨turn (.inl rfl),turn (.inr rfl),strip (by decide),strip (by decide),strip (by decide)⟩

theorem made_leave (low : kind t < 4) : Made t win (farewell t 869) ∧ Made t win (farewell t 870) := by
  have w : kind t ≠ 4 ∧ kind t ≠ 5 := by omega
  exact ⟨(made_iff (by decide : 869 ∈ control)).mpr (.inr (.inr ⟨rfl,by simp [Role.inTail,role,w,farewell]⟩)),
    (made_iff (by decide : 870 ∈ control)).mpr (.inr (.inr ⟨rfl,by simp [Role.inTail,role,w,farewell]⟩))⟩

/-- What the leading MMA warp calls in every turn; its elected lane also copies and multiplies. -/
theorem made_mma (warp : kind t = 4) (first : rank t = 0) (hi : i < turns ℓ (pair t)) : Made t win ⟨1,i,0,0,455⟩ ∧
    ∀ k < steps ℓ, Made t win ⟨1,i,1,k,467⟩ ∧ (win = true → ∀ n ∈ fills ++ sums, Made t win ⟨1,i,1,k,n⟩) := by
  refine ⟨(calls_opening (by decide)).mpr ⟨hi,by simp [Role.inOpening,role,warp,first]⟩,fun k hk => ?_⟩
  constructor
  · rw [made_iff (by decide : 467 ∈ control)]
    exact .inr (.inl ⟨i,hi,.inr (.inl ⟨k,by rw [bodies_steps warp.ge];exact hk,rfl,
      by simp [Role.inStep,role,warp,first]⟩)⟩)
  intro won n hn
  exact (feeds_iff (p := ⟨1,i,1,k,n⟩) hn).mpr ⟨⟨warp,first,won⟩,hi,hk,rfl⟩
end Lachesis.GemmFp4.Cells
