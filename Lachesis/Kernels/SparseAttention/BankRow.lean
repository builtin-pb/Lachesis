import Kernels.SparseAttention.BankPulse

/-! # A tick belongs to a single scheduled job -/

namespace Lachesis.SparseAttention.Progress
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {m I i j rank : Nat} {z : Job} {op : MbOp} {zs : List Job}

def row (t : Thread k) (z : Job) : List Point :=
  let e := z.endTile k
  if wp t < 4 then
    give (time z.I+75) 229560 z.p t.2 ::
    (List.range (tiles k z.r)).flatMap
      (fun j => beforeScale t (z.I+j) j ++ [afterScale t (z.I+j)]) ++
    [wait (time e+15) 229568 (z.p+1), wait (time e+18) (229464+8*((e-1)%3)) ((e-1)/3+1)] ++
    reply k t.2 z
  else other t [z]

private theorem absent {ps : List Point} (empty : ops ps = []) :
    (⟨rank,.tick op⟩ : Point) ∉ ps := by
  intro h
  have : op ∈ ops ps := List.mem_filterMap.mpr ⟨_,h,rfl⟩
  rw [empty] at this
  contradiction

private theorem inLoop (js : List Nat) :
    (⟨rank,.tick op⟩ : Point) ∈ loop H t I js m ↔
      (⟨rank,.tick op⟩ : Point) ∈ js.flatMap
        (fun j => beforeScale t (I+j) j ++ [afterScale t (I+j)]) := by
  induction js generalizing m with
  | nil => simp [loop]
  | cons j js ih =>
    simp only [loop,List.flatMap_cons,tile,List.mem_append,absent (ops_scale _),ih,
      or_false]

private theorem noBatch {w e : Nat} {live : Bool} :
    (⟨rank,.tick op⟩ : Point) ∉ (List.range 4).flatMap (batch w e live) := by
  apply absent
  rw [ops_flatMap]
  by_cases h : w < 2 <;> cases live <;>
    simp only [batch,h,↓reduceIte,Bool.false_eq_true] <;> rfl

private theorem inSoft (hw : wp t < 4) :
    (⟨rank,.tick op⟩ : Point) ∈ soft H t zs m I ↔
    ∃ z ∈ zs, (⟨rank,.tick op⟩ : Point) ∈ row t z := by
  induction zs generalizing m I with
  | nil => rw [soft]; split <;> simp [call]
  | cons z zs ih =>
    rw [soft,List.mem_append,ih]
    simp only [softJob,finish,List.mem_cons,List.mem_append,inLoop,noBatch,List.not_mem_nil,
      row,hw,↓reduceIte,exists_eq_or_imp,or_false,false_or,or_assoc]
    simp [bar,call,or_assoc]

theorem inRow :
    (⟨rank,.tick op⟩ : Point) ∈ itinerary H t ↔
      ∃ z ∈ work k H.runs t.1, (⟨rank,.tick op⟩ : Point) ∈ row t z := by
  rw [itinerary,List.mem_append,or_iff_right (absent (ops_opening _))]
  split
  · exact inSoft (by assumption)
  · rename_i hw
    unfold row other
    split_ifs <;> simp [call,List.mem_flatMap]

end Lachesis.SparseAttention.Progress
