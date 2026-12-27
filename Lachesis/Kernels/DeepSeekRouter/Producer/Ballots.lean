import Kernels.DeepSeekRouter.Producer.Rounds
import Kernels.DeepSeekRouter.Producer.Weights
import Kernels.DeepSeekRouter.Producer.Best

/-! # All warp tables at a row

For the score sums choose the trace of the elected lane. Every other
lane in its group has the same input tables. Similarly, for the two
final selections, every lane in warp zero sees the tables of lane zero.
-/

namespace Lachesis.Router.Producer.Token
open Front Flow

variable {g : Gate} {k : KLaunch} {r : Nat} {S : Launches}
  {W : Token g k S r} {sums : Nat → Nat}

def pairs (W : Token g k S r) (j : Nat) :=
  [(W.d (32*j)).phase.fst.tables,(W.d (32*j)).phase.snd.tables]

def groups (W : Token g k S r) := (W.choice 0 (by decide)).groups.tables
def experts (W : Token g k S r) := (W.choice 0 (by decide)).tables

namespace Received

variable (R : W.Received sums)
include R

private theorem same {i j m : Nat} (hi : i < 256) (hj : j < 256)
    (hg : i/32 = j/32) (hm : m < 7) :
    ((W.d i).told m).ins = ((W.d j).told m).ins := by
  funext q
  rw [R.joined i hi _ (by unfold rounds; split <;> omega),
    R.joined j hj _ (by unfold rounds; split <;> omega),hg]

private theorem pair_eq {i j : Nat} (hi : i < 256) (hg : i/32 = j) :
    W.pairs j = [(W.d i).phase.fst.tables,(W.d i).phase.snd.tables] := by
  change [(((W.d (32*j)).told 1).ins,((W.d (32*j)).told 2).ins),
    (((W.d (32*j)).told 3).ins,((W.d (32*j)).told 4).ins)] = _
  have eq := fun m hm => R.same (i:=32*j) (by omega) hi (by omega) (m:=m) hm
  rw [eq 1 (by decide),eq 2 (by decide),eq 3 (by decide),eq 4 (by decide)]
  rfl

theorem pair_rounds (j : Nat) (hj : j < 8) :
    Key.PairRounds W.score j (W.pairs j) ∧
      (AluOp.flt .add Float.f32 1 .rn true false).gives
        ((W.pairs j).map fun x => Key.unscore (reduxOf (.max 32 false) 0 x.1)) (sums j) := by
  constructor
  · refine ⟨rfl,all_rounds ?_⟩
    intro q
    let i := 32*j+q.val
    have hi : i < 256 := by unfold i; omega
    have hg : i/32 = j := by unfold i; omega
    have ho (m : Nat) (hm : m < 7) :
        ((W.d i).told m).ins q = some ⟨site g m,(W.d i).offer m⟩ := by
      have h := R.joined i hi m (by unfold rounds; split <;> omega) q
      rwa [show i/32*32+q.val = i by unfold i; omega] at h
    have t := W.thread i hi
    have hp : LaneRounds q (Key.reset (Key.index (tid (W.lane i))))
        [Key.encode (W.d i).phase.scores.score (tid (W.lane i))]
        [(W.d i).phase.fst.tables,(W.d i).phase.snd.tables] := by
      refine ⟨⟨_,_,ho 1 (by decide),ho 2 (by decide),rfl,rfl⟩,?_⟩
      rw [Key.shift_one]
      exact ⟨⟨_,_,ho 3 (by decide),ho 4 (by decide),rfl,rfl⟩,trivial⟩
    rw [t,← R.pair_eq hi hg] at hp
    exact hp
  · obtain ⟨i,hi,hg,e,hs⟩ := R.elected j hj
    rw [R.pair_eq hi hg,← hs]
    exact (W.d i).phase.plus e

theorem sum_lt (j : Nat) (hj : j < 8) : sums j < 2^32 := by
  obtain ⟨i,_,_,e,h⟩ := R.elected j hj
  rw [← h]
  exact AluOp.gives_f32_lt ((W.d i).phase.plus e)

set_option maxHeartbeats 900000 in
private theorem tables {i : Nat} (hi : i < 32) :
    (W.choice i hi).groups.tables = W.groups ∧ (W.choice i hi).tables = W.experts := by
  have eq (n : Nat) (hn : n < 12) : (W.d i).answers n = (W.d 0).answers n := by
    apply Prod.ext <;> funext q
    · exact (R.warp hi (show 7+2*n < 36 by omega) q).trans
        (R.warp (by decide : 0 < 32) (by omega : 7+2*n < 36) q).symm
    · exact (R.warp hi (show 8+2*n < 36 by omega) q).trans
        (R.warp (by decide : 0 < 32) (by omega : 8+2*n < 36) q).symm
  obtain ⟨a,b⟩ := (W.d i).table_eq (W.zero i hi)
  obtain ⟨c,d⟩ := (W.d 0).table_eq (W.zero 0 (by decide))
  unfold groups experts choice
  rw [a,b,c,d]
  simp only [eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),eq 3 (by decide),
    eq 4 (by decide),eq 5 (by decide),eq 6 (by decide),eq 7 (by decide),
    eq 8 (by decide),eq 9 (by decide),eq 10 (by decide),eq 11 (by decide),and_true]

theorem group_rounds : Key.GroupRounds sums W.groups := by
  refine ⟨rfl,all_rounds ?_⟩
  intro q
  let z := W.choice q.val q.isLt
  have h := ((W.d q.val).laneRounds (W.zero q q.isLt) q (fun i hi => R.warp q.isLt hi q)).1
  have hs : z.groups.sum = if q.val < 8 then sums q.val else 4286578688 := by
    have l := z.groups.load
    rw [W.lane_index q.isLt] at l
    by_cases hq : q.val < 8
    · have he : z.groups.reply = .num (sums q.val) := R.group q hq
      rw [ite_eq_left hq,he] at l
      rw [ite_eq_left hq]
      exact Eq.trans l (Nat.mod_eq_of_lt (R.sum_lt _ hq))
    · rw [ite_eq_right hq] at l ⊢; assumption
  change LaneRounds q (Key.reset (groupTag (W.lane q.val)))
    [groupKey (W.lane q.val) z.groups.sum] z.groups.tables at h
  have ht : z.groups.tables = W.groups := (R.tables q.isLt).1
  unfold groupKey groupTag at h
  rw [W.lane_index q.isLt,hs,ht] at h
  exact h

omit R in
private theorem candidate {q : Fin 32} {p : Pair} {z : Member p}
    (hm : W.member q.val p z) :
    z.key (W.lane q.val) = Key.candidate W.score p.value q := by
  have he := z.valid
  have hv : z.score = if p.value < 8 then W.score (32*p.value+q.val) else 4286578688 := by
    by_cases h : p.value < 8
    · rw [ite_eq_left h,hm h] at he
      rw [ite_eq_left h]
      exact Eq.trans he (Nat.mod_eq_of_lt (W.d _).phase.scores.scoreBound)
    · rw [ite_eq_right h] at he ⊢; assumption
  rw [Member.key,memberId,W.lane_index q.isLt,hv]
  rfl

set_option maxHeartbeats 900000 in
theorem expert_rounds : Key.ExpertRounds W.score (Key.indices W.groups) W.experts := by
  let s := (W.choice 0 (by decide)).groups
  refine ⟨rfl,s.a.value,s.b.value,s.c.value,s.d.value,rfl,all_rounds ?_⟩
  intro q
  let z := W.choice q.val q.isLt
  have h := ((W.d q.val).laneRounds (W.zero q q.isLt) q (fun i hi => R.warp q.isLt hi q)).2
  have eq := R.tables q.isLt
  have hidx : [z.groups.a.value,z.groups.b.value,z.groups.c.value,z.groups.d.value] =
      [s.a.value,s.b.value,s.c.value,s.d.value] := congrArg Key.indices eq.1
  simp only [List.cons.injEq,and_true] at hidx
  have he : z.tables = W.experts := eq.2
  obtain ⟨a,b,c,d⟩ := R.members q.val q.isLt
  change LaneRounds q (Key.reset (Key.index (memberId (W.lane q.val) z.groups.d)))
    (Key.order4 (z.members.u.key (W.lane q.val)) (z.members.v.key (W.lane q.val))
      (z.members.w.key (W.lane q.val)) (z.members.x.key (W.lane q.val))) z.tables at h
  rw [candidate (q:=q) (z:=z.members.u) a,candidate (q:=q) (z:=z.members.v) b,
    candidate (q:=q) (z:=z.members.w) c,candidate (q:=q) (z:=z.members.x) d,he,
    memberId,W.lane_index q.isLt,hidx.1,hidx.2.1,hidx.2.2.1,hidx.2.2.2] at h
  exact h

theorem winner_ids : Key.indices W.experts = (List.range 8).map W.expert := by
  let z := W.choice 0 (by decide)
  change (List.range 8).map (stored z) = _
  apply List.map_congr_left
  intro i hi
  have hl := List.mem_range.mp hi
  have h32 : i < 32 := by omega
  rw [expert,dite_eq_left hl,R.saved i hl]
  have e : (List.range 8).map (stored (W.choice i h32)) =
      (List.range 8).map (stored z) := congrArg Key.indices (R.tables h32).2
  have hi' := congrArg (fun ys => ys[i]?) e.symm
  simpa [List.getElem?_map,List.getElem?_range hl] using hi'

theorem padding : (∀ i < 8, W.expert i < 256) ∨ (∀ i < 8, W.expert i = 256) := by
  rcases Key.padding R.group_rounds R.expert_rounds R.sum_lt with ⟨_,_,h⟩ | ⟨_,_,h⟩
  · left
    intro i hi
    rw [R.winner_ids] at h
    exact h _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
  · right
    intro i hi
    rw [R.winner_ids] at h
    have hi' : W.expert i ∈ (List.range 8).map W.expert := List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
    rw [h] at hi'
    exact (List.mem_replicate.mp hi').2

end Received
end Lachesis.Router.Producer.Token
