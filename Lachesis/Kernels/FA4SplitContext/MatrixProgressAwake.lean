import Kernels.FA4SplitContext.MatrixProgressDrive

/-! # If all earlier polls are answered, no lane can be held before the threshold -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Corr.Fix (Block turns)
open Soft.Feed (MatrixLane UnitAt Commit Port)
open Index (takeKV giveKV)
open Leader (base)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a} {t u l : S.Thread} {B : Block c}
  {i j k m n x d h a' pc off : Nat} {y : Entry Location}
  {xs ys : List (Entry Location)} {e : Env Reg Location} {winner : Fin 32}
  {r : Record} {b : σ.E}

namespace Drive
variable (A : Drive σ B t)
include A

theorem behind (clear : Clear σ t B m) (limit : m ≤ cursor (Soft.size B-1)+12)
    (lane : MatrixLane t.2.1.val u) (pend : Pending σ u (working c p f u B.b) j)
    (early_ : meetings ((working c p f u B.b).take j) < shift c B.b + m) :
    W15.Joined σ.H u (meetings ((working c p f u B.b).take j)) ∧
      Soft.Missing σ.H u (meetings ((working c p f u B.b).take j)) := by
  have no (pc fp odd) : (working c p f u B.b)[j]?≠some (Tile.observe pc fp odd) :=
    fun g => early_.not_ge (clear lane pend g)
  obtain ⟨mid,eq,pulse⟩ := A.course lane
  have size := A.length lane
  rw [eq] at pend no size early_ ⊢
  obtain ⟨after_,_,_,_,_,_,b,wait,_,y,get,r,hs,hr,k,l,o,ev,hit,held⟩ := pend
  have full := allocated A.bank.round A.bank.soft A.bank.corr lane.1
  have low := Finish.beyond A.bank.round lane.1 lane.2.2 full wait hr get after_ hs ev hit held
  rcases Finish.past pulse low get with reg|⟨rfl,_⟩
  · obtain ⟨st,hs',hb⟩ := Option.bind_eq_some_iff.mp hit
    have block := A.bank.round.blocked _ lane.1 _ wait
    cases reg.delay hs hs' _ (List.mem_of_getElem? hb) held with
    | peer sent _ => exact ⟨Soft.posted wait sent hr ev,Soft.peer_missing lane.1 block ev⟩
    | group site =>
      subst y
      exact (Gate.opening_lacks σ.frame lane.1 wait.1 block rfl hs hr ev hit full).elim
    | test site => exact (no _ _ _ (get.trans (congrArg some site))).elim
  have mark := Finish.gate_count (c:=c) (t:=u) (xs:=mid)
  omega

theorem awake (clear : Clear σ t B m) (limit : m ≤ cursor (Soft.size B-1)+12) :
    Awake σ t B m := by
  intro u j lane pend
  by_contra! early_
  generalize eq : meetings ((working c p f u B.b).take j)=n
  induction n using Nat.strong_induction_on generalizing u j with
  | ind n ih =>
    obtain ⟨met,v,hv,vx,vw,miss⟩ := A.behind clear limit lane pend early_
    have other := A.team.warp lane hv vx vw
    have low := (A.late lane pend).1
    rcases A.team.lanes other with ⟨fin,_⟩|⟨d,wait⟩
    · obtain ⟨_,run⟩ := A.team.paths other
      have pre := Soft.finished_prefix run fin
      obtain ⟨mid,work,pulse⟩ := A.course other
      have front : (beforeRead c v).length ≤ (Finish.cmds c v mid).length := by
        simp [Finish.cmds]
      have len := A.length other
      rw [work] at pre len
      have yes := Finish.progress pulse hv front pre
      rw [List.take_length,len] at yes
      exact miss (yes _ low (by omega))
    have le : meetings ((working c p f v B.b).take d) ≤ meetings ((working c p f u B.b).take j) :=
      le_of_not_gt (fun lt => miss ((A.late other wait).2 _ low lt))
    have earlier := le.trans_lt early_
    have lt := lt_of_le_of_ne le (by
      intro same
      apply miss
      rw [←same]
      exact (A.behind clear limit other wait earlier).1)
    exact ih _ (lt.trans_eq eq) other wait earlier rfl

end Drive
end Lachesis.FA4SplitContext.Tile.Matrix.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Progress.Drive.awake
