import Kernels.FA4SplitContext.CorrFeedIndex

/-! # Locating each of the 128 correction credits for a probability word -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  (H : History c S p f a) (B : Block c) (t : S.Thread) {j u : Nat}

theorem lower_get (hj : j<turns c B.b B.s+2) (hu : u<2) :
    ∃ pc, (itinerary H B t)[lowerAt H B t u j]? =
      some (release pc (shared t.2.1.val (112+8*u) 8)) := by
  rw [lowerAt]
  by_cases first : j=0
  · rw [if_pos first,firstAt,Nat.add_assoc,itinerary,trace,← List.getElem?_drop,List.drop_left]
    interval_cases u
    · exact ⟨3325,rfl⟩
    exact ⟨3326,rfl⟩
  rw [if_neg first]
  by_cases lt : j≤turns c B.b B.s
  · rw [if_pos lt]
    let r := turns c B.b B.s-1-(j-1)
    obtain ⟨tail,h⟩ := phase_drop H B t (j:=j-1) (by omega) hu
    have move := advance H B t r hu
    rw [show B.roundIndex r u = 2*(j-1)+u by unfold roundIndex r; omega] at move
    let st := stage (S.prog.env t) (shared t.2.1.val) t.2.1.val t.2.2.val u (factors H B t r u)
    have len : (one t (factors H B t r) u).length=st.length+2 := by
      rw [one,List.length_append]
      rfl
    rw [move,len,← Nat.add_assoc,Nat.add_sub_cancel,← List.getElem?_drop,h,one,List.append_assoc]
    change ∃ pc, (st ++ (signal t.2.1.val u ++ tail))[st.length]? = _
    rw [← Nat.add_zero st.length,← List.getElem?_drop,List.drop_left]
    exact ⟨3794+232*u,rfl⟩
  rw [if_neg lt,lastAt]
  obtain ⟨tail,drop⟩ := out_drop H B t (u:=1) (by decide)
  interval_cases u
  · rw [if_pos rfl,← Nat.add_zero (outIndex H B t 1),← List.getElem?_drop,drop]
    exact ⟨4641,rfl⟩
  rw [if_neg (by decide),itinerary,separate]
  let low := B.stageOut p.ℓ t 0 (finals H B t 0) (packed H B t 0)
  let hi := B.stageOut p.ℓ t 1 (finals H B t 1) (packed H B t 1)
  rw [show outIndex H B t 1 =
      (B.earlyActions p f t (factors H B t)).length+low.length from rfl,
    Nat.add_assoc,← List.getElem?_drop,List.drop_left,ending,← List.getElem?_drop,List.drop_left]
  exact ⟨5242,by rw [← Nat.add_zero hi.length,← List.getElem?_drop,List.drop_left]; rfl⟩

theorem final_wait_get (hu : u<2) :
    (itinerary H B t)[outIndex H B t u+5]? =
      some (observe (4044+609*u) (shared t.2.1.val (160+8*u) 8) false) := by
  obtain ⟨tail,h⟩ := out_drop H B t hu
  rw [← List.getElem?_drop,h]
  rfl

end Lachesis.FA4SplitContext.Corr.Fix.Block
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.lower_get
