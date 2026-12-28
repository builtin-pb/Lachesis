import Kernels.FA4SplitContext.CorrCompletePath
import Kernels.FA4SplitContext.PreparePositions

/-! # Unique script indices through the ordered suffix
PCs repeat in the rescale loop. The first ordinary store is after that
loop, so comparing suffix indices suffices to identify a store. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile
open Dispatch (Location Record)
variable {S : Launches} {t : S.Thread} {p f g : Launched} {c : FA4SplitContext.Call}
  {B : Block c} {H : History c S p f g} {A : Nat → Nat → Factors}
  {F : Nat → Final} {z : Nat → Packed} {st : State} {n i j q : Nat}
  {a b : Entry Location}

noncomputable def earlyActions (B : Block c) (p f : Launched) (t : S.Thread)
    (A : Nat → Nat → Factors) :=
  startup c f t (t.2.2.val/32) ++ (cue c p t B.b ++ series t A (turns c B.b B.s))

theorem separate :
    B.trace p f t A F z = B.earlyActions p f t A ++ B.ending p f t F z := by
  simp only [trace,script,earlyActions,List.append_assoc]

theorem early_free (warp : t.2.2.val/128 = 2) (h : a ∈ B.earlyActions p f t A) :
    Passive a := by
  simp only [earlyActions,List.mem_append] at h
  rcases h with x | x | x
  · exact startup_free warp x
  · exact cue_free x
  exact series_free x

theorem store_position (warp : t.2.2.val/128 = 2) (hx : (B.trace p f t A F z)[i]? = some a)
    (writes : ¬ StoreFree a) :
    B.Site p.ℓ t F z a ∧ ∃ j, i = (B.earlyActions p f t A).length + j ∧
      (B.ending p f t F z)[j]? = some a := by
  have mem := List.mem_of_getElem? hx
  rw [trace,List.mem_append] at mem
  have tail := mem.resolve_left (fun h => writes (startup_free warp h).free)
  have kind := (store_shape tail).resolve_left (fun h => writes h.free)
  refine ⟨kind.resolve_left ?_,?_⟩
  · rintro ⟨_,_,rfl⟩
    exact writes .bar
  rw [separate] at hx
  by_cases early : i < (B.earlyActions p f t A).length
  · rw [List.getElem?_append_left early] at hx
    exact (writes (early_free warp (List.mem_of_getElem? hx)).free).elim
  rw [List.getElem?_append_right (le_of_not_gt early)] at hx
  exact ⟨_,by omega,hx⟩

variable {P : Combine.Path H t (B.trace p f t A F z) st n}

def Here (P : Combine.Path H t (B.trace p f t A F z) st n) (i : Nat) (a : Entry Location) : Prop :=
  ∃ j, (B.ending p f t F z)[j]? = some a ∧ Combine.Point P i ((B.earlyActions p f t A).length+j)

theorem Here.order (ha : Here P i a) (hb : Here P j b) : i < j ↔ a.pc < b.pc := by
  obtain ⟨u,hu,iu⟩ := ha
  obtain ⟨v,hv,jv⟩ := hb
  rw [iu.order jv,Nat.add_lt_add_iff_left,Prepare.pc_lt (ending_order B t F z) hu hv]

theorem Here.only (ha : Here P i a) (hb : Here P j b) (site : a.pc = b.pc) : i = j := by
  have ab := ha.order hb
  have ba := hb.order ha
  omega

theorem at_store (warp : t.2.2.val/128 = 2) (h : Combine.Point P i q)
    (hx : (B.trace p f t A F z)[q]? = some a) (wr : ¬ StoreFree a) :
    B.Site p.ℓ t F z a ∧ Here P i a := by
  obtain ⟨yes,j,rfl,mem⟩ := store_position warp hx wr
  exact ⟨yes,j,mem,h⟩

private theorem in_trace (hx : (B.ending p f t F z)[j]? = some a) :
    (B.trace p f t A F z)[(B.earlyActions p f t A).length+j]? = some a := by
  rw [separate,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  exact hx

theorem Here.prior (ha : Here P i a) (mem : b ∈ B.ending p f t F z) (earlier : b.pc < a.pc) :
    ∃ j < i, Here P j b ∧ ∃ r m, (H.runs t)[j]? = some r ∧ b.shape m r ∧ b.reply r := by
  obtain ⟨u,hu⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨v,hv,pt⟩ := ha
  have lt := Nat.add_lt_add_left ((Prepare.pc_lt (ending_order B t F z) hu hv).mpr earlier)
    (B.earlyActions p f t A).length
  obtain ⟨small,r,hr,shape,reply⟩ := pt.prior lt (in_trace hu)
  refine ⟨_,small,⟨u,hu,.inl ⟨?_,rfl⟩⟩,r,_,hr,shape,reply⟩
  unfold Combine.Point at pt
  omega

theorem done_action (P : Combine.Path H t (B.trace p f t A F z) st n)
    (done : P.done = B.trace p f t A F z) (mem : a ∈ B.ending p f t F z) :
    ∃ i, Here P i a ∧ ∃ r m, (H.runs t)[i]? = some r ∧ a.shape m r ∧ a.reply r := by
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
  have hx := in_trace (A:=A) hj
  have small : (B.earlyActions p f t A).length+j < P.done.length := by
    rw [done]; exact (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨r,hr,_,shape,reply⟩ := Combine.ran P small hx
  exact ⟨_,⟨j,hj,.inl ⟨small,rfl⟩⟩,r,_,hr,shape,reply⟩

end Lachesis.FA4SplitContext.Corr.Fix.Block

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.Here.prior
