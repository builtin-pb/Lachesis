import Kernels.FA4Backward.Main.ForwardSectors

/-! # Cuts for the eight compute warps

The early prefix includes probabilities, before the dS free test.
In the epilogue its replacement is the final staged credit. The
number of CTA visits, even across warps of different ranks within
a warpgroup, depends only on the turn. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Load

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {i j : Nat} {first : Bool}

def Staff (D : Setup S) (i : Nat) (t : S.Thread) :=
  (4 ≤ warp t ∧ warp t < 12) ∧ i ≤ work D t

def statEnd (D : Setup S) (first : Bool) (i : Nat) (t : S.Thread) :=
  if i = work D t then Final.release D t else
  if first then Compute.probabilities D t i else Compute.iteration D t i

theorem stat_part (D : Setup S) (t : S.Thread) (i : Nat) (first : Bool) (hi : i < work D t) :
    List.IsPrefix (statEnd D first i t) (Compute.iteration D t i) := by
  rw [statEnd,ite_eq_right hi.ne]
  split
  · refine ⟨Compute.lowActs t i ++ Compute.highActs t i ++ Compute.returned D t ++
      Compute.writes t 132096 ++ Compute.send t,?_⟩
    simp only [Compute.iteration,List.append_assoc]
  exact ⟨[],List.append_nil _⟩

theorem staffPath (D : Setup S) (h : 4 ≤ warp t ∧ warp t < 12) :
    Main.actions D t = (statBook D t).pre ++ (statBook D t).page (work D t) ++ Final.program D t := by
  simp only [Main.actions,role,ite_eq_right (not_lt.mpr h.1),ite_eq_left h.2,Compute.program,
    Compute.iterations,statBook,Book.page,lead,List.append_assoc,List.cons_append,List.nil_append]

theorem stat_path (D : Setup S) (w : Staff D i t) (first : Bool) :
    List.IsPrefix (through (statBook D t) i (statEnd D first i t)) (Main.actions D t) := by
  rcases w.2.lt_or_eq with hi|rfl
  · exact through_cut (stat_exact D w.1) hi (stat_part D _ _ _ hi)
  let tail := Final.ready t 112 ++ Final.burst t 2769 .v 0 ++ Final.v0 D t ++
    Final.burst t 2800 .v 1 ++ Final.v1 D t ++ Final.burst t 2828 .k 0 ++ Final.k0 D t ++
    Final.burst t 2852 .k 1 ++ Final.k1 D t ++ [fixed Script.exitRecord]
  refine ⟨tail,?_⟩
  rw [staffPath D w.1,statEnd,ite_eq_left rfl]
  simp only [Final.program,Final.path,Final.opening,through,tail,List.append_assoc]

private theorem stat_bound (D : Setup S) (w : Staff D i t) (first : Bool) :
    edgeAt (statBook D) i (statEnd D first i) t ≤ atClose D t := by
  have ne : warp t ≠ 12 := w.1.2.ne
  have tail : (Final.release D t).length + 2 ≤ (Final.program D t).length := by
    simp only [Final.program,Final.path,Final.opening,Final.ready,List.length_append,
      List.length_cons,List.length_nil]
    omega
  rw [atClose,ite_eq_right ne,staffPath D w.1,List.length_append,List.length_append,
    ← Book.baseAt,edgeAt]
  rcases w.2.lt_or_eq with hi|rfl
  · have le := reached_limit (b:=statBook D t) (i:=i) (stat_part D t i first hi) hi
    change _ ≤ (statBook D t).baseAt (work D t) at le
    omega
  rw [statEnd,ite_eq_left rfl]
  omega

open private Marks.turn3 Marks.scores from Kernels.FA4Backward.Main.ForwardTurns in
private theorem stat_counts (D : Setup S) (w : Staff D i t) (first : Bool) :
    (marks D t (edgeAt (statBook D) i (statEnd D first i) t)).length =
    5*i + (if i = work D t then 0 else if first then 2 else 5) := by
  have head : Marks t (Compute.before t) [] :=
    Marks.push rfl (Marks.push rfl (Marks.push rfl Marks.nil))
  have body := Marks.loop (n:=5) (x:=3) (Marks.turn3 D w.1) (List.range' 0 i)
  have head0 : ((statBook D t).pre.filterMap mark) = [] :=
    ((Marks.common D t).cat head).ids
  have part : (((statBook D t).page i).filterMap mark).length = 5*i := by
    rw [Book.page,show (statBook D t).turn = Compute.iteration D t from rfl,body.ids,
      List.length_replicate,List.length_range']
  rw [edgeAt,counts (stat_path D w first),List.filterMap_append,head0,List.nil_append,part]
  unfold statEnd
  split
  · have credit : Marks t (Final.release D t) [] := Marks.pick (Marks.push rfl Marks.nil)
    rw [credit.ids]; rfl
  split
  · rw [(Marks.scores (D:=D) (i:=i) w.1).ids]; rfl
  rw [(Marks.turn3 D w.1 i).ids,List.length_replicate]

open private Compute.entry_points Compute.read_points Compute.prior_points Compute.prob_points
  Compute.notify_points from Kernels.FA4Backward.Main.ComputeAgreeTurn in
private theorem stat_votes (D : Setup S) (sw : SameWarp t u) (first : Bool) (i : Nat) :
    (statEnd D first i t).filterMap point = (statEnd D first i u).filterMap point := by
  unfold statEnd
  rw [work_eq D sw.2.1]
  split
  · simp only [Final.release,picked,List.filterMap_cons,List.filterMap_nil,
      gate_points,Act.signal,elect,together]
      <;> simp only [point,ite_self]
  split
  · simp only [Compute.probabilities,List.filterMap_append,Compute.entry_points,Compute.read_points,
      Compute.prior_points,Compute.prob_points,Compute.notify_points,Reduce.address,
      Compute.readCol,Compute.writeCol,Final.group,sw.2.2]
  exact Compute.iteration_agree D sw i

theorem stat_band (D : Setup S) (first : Bool) (i : Nat) :
    Band D (Staff D i) (edgeAt (statBook D) i (statEnd D first i)) where
  bound {t} _ w _ lt := ⟨fun hw => (w.1.2.ne hw).elim,fun _ => lt.trans_le (stat_bound D w first)⟩
  lanes {t u} _ w _ sw := by
    have wu : Staff D i u := ⟨by rw [← sw.2.2]; exact w.1,(work_eq D sw.2.1) ▸ w.2⟩
    refine ⟨wu,?_⟩
    rw [edgeAt,edgeAt,votes (stat_path D w first),votes (stat_path D wu first),
      stat_votes D sw first i]
    exact congrArg (· + _) (base_meter D sw .log false i)
  joint {t u b} _ w _ hc st su small := by
    obtain ⟨_,hu⟩ := (together_roles st su small).resolve_left (fun h => (not_lt.mpr w.1.1) h.1)
    have wu : Staff D i u := ⟨hu,by rw [work_eq D hc]; exact w.2⟩
    exact ⟨wu,by rw [stat_counts D w first,stat_counts D wu first,work_eq D hc]⟩

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.stat_band
