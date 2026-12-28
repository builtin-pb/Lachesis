import Kernels.FA4SplitContext.CorrPositions
import Kernels.FA4SplitContext.SoftWords
import Kernels.FA4SplitContext.CombineForecast

/-! # The proposed correction replies come from the issued records
Each row group has a separate ballot. Its operands are the preceding
reads at the other lanes' own record indices. Only a nonzero ballot
advances the cursor across the extra sixteen tensor instructions. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {t u : S.Thread}

def laneIn (t : S.Thread) (j : Nat) : S.Thread :=
  let n := S.launches[t.1].ℓ.nthreads
  ⟨t.1,t.2.1,⟨(t.2.2.val/32*32+j)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt t.2.2.isLt)⟩⟩

theorem laneIn_self (t : S.Thread) : laneIn t (S.prog.env t).lane = t := by
  refine Combine.same_thread (t:=laneIn t (S.prog.env t).lane) (u:=t) rfl rfl ?_
  change (t.2.2.val/32*32+(S.prog.env t).lane.val)%_ = t.2.2.val
  rw [Tile.lane,show t.2.2.val/32*32+t.2.2.val%32=t.2.2.val by omega]
  exact Nat.mod_eq_of_lt t.2.2.isLt

theorem laneIn_same (hk : t.1.val=u.1.val) (hx : t.2.1.val=u.2.1.val)
    (hw : t.2.2.val/32=u.2.2.val/32) : laneIn t = laneIn u := by
  funext j
  refine Combine.same_thread (t:=laneIn t j) (u:=laneIn u j) hk hx ?_
  change (t.2.2.val/32*32+j)%S.launches[t.1].ℓ.nthreads =
    (u.2.2.val/32*32+j)%S.launches[u.1].ℓ.nthreads
  rw [hw]
  exact congrArg (fun κ : Fin S.launches.length => (u.2.2.val/32*32+j)%S.launches[κ].ℓ.nthreads) (Fin.ext hk)

variable (H : History c S p f a)

noncomputable def readFactors (offset : S.Thread → Nat) (t : S.Thread) : Factors where
  factor j :=
    let lane := laneIn t j
    readWord (recordAt (H.runs lane) (offset lane+1)) 0 % 2^32
  previous i d := readCell (recordAt (H.runs t) (offset t+4+2*i)) d
  small _ _ := Nat.mod_lt _ (by decide)
  fit _ _ _ _ := readCell_small _ _

theorem readFactors_local (offset : S.Thread → Nat) :
    (readFactors H offset t).factor (S.prog.env t).lane =
      readWord (recordAt (H.runs t) (offset t+1)) 0 % 2^32 := by
  simp only [readFactors,laneIn_self]

theorem readFactors_common {off : S.Thread → Nat}
    (hk : t.1.val=u.1.val) (hx : t.2.1.val=u.2.1.val)
    (hw : t.2.2.val/32=u.2.2.val/32) :
    (readFactors H off t).factor = (readFactors H off u).factor := by
  simp only [readFactors,laneIn_same hk hx hw]

noncomputable def readFinal (t : S.Thread) (start : Nat) : Final where
  total := readWord (recordAt (H.runs t) (start+2)) 0 % 2^32
  ref := readWord (recordAt (H.runs t) (start+3)) 0 % 2^32
  accum j i := readCell (recordAt (H.runs t) (start+8+3*j)) i
  fit := Nat.mod_lt _ (by decide)
  bound := Nat.mod_lt _ (by decide)
  small _ _ _ _ := readCell_small _ _

def pickIndex (j v : Nat) :=
  if j=0 then 28+(3-v) else 7*v+(j-1)

noncomputable def readPacked (t : S.Thread) (start : Nat) : Packed :=
  fun j v d => readWord (recordAt (H.runs t) (start+60+pickIndex j v)) d

namespace Block
variable (B : Block c)

noncomputable def cursor : Nat → S.Thread → Nat
  | 0, t => (startup c f t (t.2.2.val/32)).length + (cue c p t B.b).length
  | j+1,t =>
    let atJ := cursor j
    let F := readFactors H atJ t
    atJ t + (one t (fun _ => F) (j%2)).length

def roundIndex (r u : Nat) := 2*(turns c B.b B.s - 1 - r)+u

noncomputable def factors (t : S.Thread) (r u : Nat) :=
  readFactors H (cursor H B (B.roundIndex r u)) t

noncomputable def outIndex (t : S.Thread) (u : Nat) :=
  let k := (B.earlyActions p f t (factors H B t)).length
  if u=0 then k else k+(B.stageOut p.ℓ t 0 (readFinal H t k) (readPacked H t k)).length

noncomputable def finals (t : S.Thread) (u : Nat) :=
  readFinal H t (outIndex H B t u)

noncomputable def packed (t : S.Thread) (u : Nat) :=
  readPacked H t (outIndex H B t u)

noncomputable def itinerary (t : S.Thread) :=
  B.trace p f t (factors H B t) (finals H B t) (packed H B t)

end Block
end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.readFactors_common
