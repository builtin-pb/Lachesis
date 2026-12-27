import Kernels.SparseAttention.SoftScale
import Kernels.SparseAttention.SoftExchange
import Kernels.SparseAttention.SoftPower

/-! # One iteration of the softmax loop

The choice of rescaling changes the number of aligned meetings.
The next iteration is proved for every initial meeting number. -/

namespace Lachesis.SparseAttention
open Front Lachesis.Flow Soft
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

namespace Tree

def handoff (t : Thread k) (i j factor : Nat) (moves : Bool) (f : Nat → Nat) (q : Tree) :=
  previousPV t.1 i j <| publishP t f <| continuePV t j factor moves <|
    fence (.proxy (.sp .shared)) <| arrive t.1 229552 i t.2 0 q

def softTile (t : Thread k) (_r i j top total center : Nat)
    (next : Nat → Nat → Nat → Tree) : Tree :=
  exchangeScores t i fun score =>
    softPeak t score fun peak =>
      softCenter t top center peak fun hi c a moves =>
        softPower k score c total a fun y f =>
          handoff t i j a moves f (next hi y c)

end Tree

def Soft.updated (t : Thread k) (r p i j top total center : Nat) : Regs :=
  (210,t.2.val)::(528,4*t.2.val)::(532,other t)::atStage t r p i j top total center

namespace Walk
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option pp.maxSteps 140

variable {n m r p i j x y z top total center a : Nat} {q : Tree}

theorem handoff (h : Setup k d) {moves : Bool} {f : Nat → Nat}
    (hw : wp t < 4) (hi : i < 2^28) (hj : j ≤ i)
    (cont : ∀ m', Walk (env k d t) n 1110 m' (updated t r p i j top total center) q) :
    Walk (env k d t) (n+455) 655 m
      (powerRegs t top center a moves total f ++ frame t r p i j x y z)
      (Tree.handoff t i j a moves f q) := by
  have hu : ∀ l < 16, (powerRegs t top center a moves total f ++ frame t r p i j x y z).lookup
      (pairReg l) = some (f l) := by intro l hl; interval_cases l <;> rfl
  refine previousPV h hi hj rfl rfl (low rfl) ?_
  refine publishP h hw rfl hu ?_
  refine continuePV h hw (j := j) (by omega) rfl rfl rfl rfl (low rfl) fun m' => ?_
  refine fence h rfl rfl ?_
  iterate 2 refine Go.alu (h.ofText t) rfl rfl rfl rfl rfl rfl ?_
  refine arrive h rfl rfl (.inl rfl) rfl rfl rfl (by decide) fun _ => ?_
  refine Go.sel ?_ (cont m')
  repeat' first | refine And.intro rfl ?_ | exact True.intro

theorem softTile (h : Setup k d) (hw : wp t < 4) (hi : i < 2^28) (hj : j ≤ i)
    {next : Nat → Nat → Nat → Tree}
    (cont : ∀ x' y' z' m', Walk (env k d t) n 1110 m'
      (updated t r p i j x' y' z') (next x' y' z')) :
    Walk (env k d t) (n+932) 174 m (loop t r p i j x y z)
      (Tree.softTile t r i j x y z next) := by
  refine exchangeScores h hw hi fun score => ?_
  have live : ∀ u v, (frame t r p i j x y z).lookup u = some v → u < 228 := low rfl
  refine softPeak h hw live rfl rfl rfl fun peak => ?_
  refine softCenter h hw live rfl rfl rfl fun x' z' f moves => ?_
  refine softPower h live rfl fun y' probs => ?_
  exact handoff h hw hi hj (cont x' y' z')

#print axioms softTile
end Walk
end Lachesis.SparseAttention
