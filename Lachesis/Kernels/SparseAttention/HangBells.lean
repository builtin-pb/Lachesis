import Kernels.SparseAttention.HangMeetings

/-! # Named barriers agree across every participating warp -/

namespace Lachesis.SparseAttention.Progress
open Front Named

def sees (b : Bar) (x : Point) := decide (x.kind.bar = some b)
def bells (b : Bar) (ps : List Point) := ps.filter (sees b)

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t s : Thread k}
  {b c : Bar} {n i j I m a e w : Nat} {zs : List Job} {z : Job} {ps qs : List Point}
  {moving live : Bool}

private theorem after_meetings : bells b (meetings ps) = bells b ps := by
  induction ps with
  | nil => rfl
  | cons x xs ih =>
    rw [meetings,List.filter_cons]
    split
    · change bells b (x :: meetings xs) = _
      simp only [bells,List.filter_cons] at ih ⊢
      rw [ih]
    · rename_i h
      have miss : sees b x = false := by
        cases x with
        | mk _ kind => cases kind <;> first | rfl | contradiction
      simp only [bells,meetings,List.filter_cons,miss,Bool.false_eq_true,↓reduceIte] at ih ⊢
      exact ih

theorem bells_append (b : Bar) (ps qs : List Point) :
    bells b (ps ++ qs) = bells b ps ++ bells b qs := List.filter_append _ _

private theorem flat {α : Type} (xs : List α) (f : α → List Point) :
    bells b (xs.flatMap f) = xs.flatMap (fun x => bells b (f x)) := List.filter_flatMap

private theorem no_other : bells b (other t zs) = [] := by
  rw [← after_meetings,meetings_other]
  split_ifs <;> simp [bells,List.filter_flatMap,sees,call,Kind.bar]

private theorem opening_bells : bells b (opening w) = if b = .start then [bar 6 b] else [] := by
  unfold opening
  cases b <;> split_ifs <;> first | rfl | contradiction

private theorem pass {p : Nat} : bells b (give i j n p :: ps) = bells b ps := rfl

private theorem before : bells b (beforeScale t i j) =
    (if Soft.sync (wp t) = b then [bar (time i+200) b,bar (time i+207) b] else []) ++
    if b = .all then [bar (time i+209) b] else [] := by
  unfold beforeScale
  by_cases hb : Soft.sync (wp t) = b
  · rw [hb]
    cases b <;> split_ifs <;> first | rfl | contradiction
  · have hb' := Ne.symm hb
    split_ifs <;> simp_all [bells,sees,bar,wait,give,call,Kind.bar] <;> exact Ne.symm (by assumption)

private theorem no_scale : bells b (scale i j moving) = [] := by
  unfold scale
  split
  · simp [flat,show ∀ u, bells b (strip i u) = [] from fun _ => rfl]
  · rfl

private theorem tile_bells :
    bells b (tile H t i j m) = bells b (beforeScale t i j) := by
  simp only [tile,bells_append,no_scale,afterScale,pass,show bells b [] = [] by rfl,List.append_nil]

private theorem loop_bells {js : List Nat} :
    bells b (loop H t I js m) = js.flatMap (fun j => bells b (beforeScale t (I+j) j)) := by
  induction js generalizing m with
  | nil => rfl
  | cons j js ih => rw [loop,List.flatMap_cons,bells_append,tile_bells,ih]

private theorem batch_bells :
    bells b (batch w e live j) = if b = .all then [bar (time e+19+4*j+2) b] else [] := by
  unfold batch
  cases b <;> split_ifs <;> first | rfl | contradiction

private theorem row_bells :
    bells b (softJob H t z m) =
      (List.range (tiles k z.r)).flatMap (fun j => bells b (beforeScale t (z.I+j) j)) ++
      ((if b = .all then [bar (time (z.endTile k)+16) b] else []) ++
      (List.range 4).flatMap (fun j =>
        if b = .all then [bar (time (z.endTile k)+19+4*j+2) b] else [])) := by
  simp only [softJob,pass,bells_append,loop_bells,finish,flat,batch_bells,
    show bells b (reply k t.2 z) = [] by rfl,List.append_nil]
  cases b <;> rfl

private theorem soft_bells :
    bells b (soft H t zs m I) = zs.flatMap (fun z => bells b (softJob H t z 0)) := by
  induction zs generalizing m I with
  | nil => rw [soft]; split <;> rfl
  | cons z zs ih =>
    rw [soft,List.flatMap_cons,bells_append,ih,row_bells,row_bells]

private theorem no_start : bells .start (soft H t zs m I) = [] := by
  have ne (w : Nat) : Soft.sync w ≠ .start := by unfold Soft.sync; split <;> decide
  simp [soft_bells,row_bells,before,ne]

private theorem at_start (H : History k d) (t : Thread k) :
    bells .start (itinerary H t) = [bar 6 .start] := by
  unfold itinerary
  split <;> simp [bells_append,opening_bells,no_start,no_other]

theorem participate (H : History k d) (hc : t.1 = s.1) (x : Member t b) (y : Member s b) :
    bells b (itinerary H t) = bells b (itinerary H s) := by
  by_cases hs : b = .start
  · rw [hs,at_start,at_start]
  have low : wp t < 4 ∧ wp s < 4 := by
    cases b <;> simp [Member,wp] at * <;> omega
  have eq : (Soft.sync (wp t) = b) = (Soft.sync (wp s) = b) := by
    cases b with
    | start => contradiction
    | all => unfold Soft.sync; split_ifs <;> simp
    | even => simp [Soft.sync,x.2,y.2]
    | odd => simp [Soft.sync,x.2,y.2]
  simp only [itinerary,hc,bells_append,opening_bells,low.1,low.2,↓reduceIte,
    soft_bells,row_bells,before,eq]

end Lachesis.SparseAttention.Progress
#print axioms Lachesis.SparseAttention.Progress.participate
