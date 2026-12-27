import Kernels.SparseAttention.SafetyInputsSite

/-! # Position of each rotary copy relative to the free-stage wait -/

namespace Lachesis.SparseAttention.Memory.Input
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i j r p I b m n z c g : Nat} {e x : H.E} {S : Cursor} {op : AsyncOp}
open Rotary

private def start (j : Nat) := Tree.offset width j + (8 + if j = 0 then 1 else 0)
private def first (p I j : Nat) :=
  if j = 0 then MbOp.wait 229424 (p+1) else MbOp.wait 229456 (I+j)

private theorem dry {R : Rec} (own : R.own = [[.issue .cpAsync]]) : Dry R := by
  intro c a tag
  cases tag <;> simp [Shield.waitRec,Shield.arriveRec,tileRec,Shield.askRec] at own

private theorem rotMark : Marked (rotaryBlock p I j g) false := by
  unfold rotaryBlock
  split <;> exact ⟨rfl,rfl,_,rfl,by simp [Bank.Cell,MbOp.offset]⟩

variable (w : Rotary.Profile t (H.runs t) r p I)
    (st : Tree.Stamped (H.AtTick t) w.items w.pos)
    (hj : j < tiles k r)
include st hj

private theorem initial :
    Span H t (w.pos (start j+1) + 1) (first p I j) 0 := by
  have wait : H.AtTick t (w.pos (start j)) (first p I j) := by
    by_cases j0 : j = 0
    · subst j
      have site : Soft.Site w.items (Tree.offset width 0+9) w.m
          (Tree.wait t.1 229424 (p+1) .done) :=
        w.sites _ hj 9 (by decide) _ (fun _ => rfl)
      exact Mma.tagged st site rfl
    · rw [start,first,ite_eq_right j0,ite_eq_right j0]
      exact Mma.tagged st (Rotary.wait w hj) rfl
  apply (Span.initial wait).fence (f := .proxy (.sp .shared)) (m := w.m) w.placed
  rw [start,Nat.add_assoc]
  refine w.sites _ hj _ (by unfold width; split <;> decide) _ ?_
  intro tail
  unfold Tree.rotaryTile
  split <;> rfl

private theorem position (hg : g < 8) :
    Span H t (w.pos (atCopy j g)) (first p I j) g := by
  have fit : atCopy j g < w.items.length := by
    obtain ⟨_,hx,_⟩ := (Rotary.copy w hj hg).record w.placed
    exact (List.getElem?_eq_some_iff.mp hx).1
  induction g with
  | zero =>
    have eq : atCopy j 0 = start j+1+1 := by unfold atCopy start;omega
    rw [eq] at fit ⊢
    exact (initial w st hj).move w.placed fit
  | succ g ih =>
    have eq : atCopy j (g+1) = atCopy j g + 1 := by unfold atCopy;omega
    obtain ⟨_,_,hr,obs,_⟩ := (Rotary.copy w hj (show g < 8 by omega)).record w.placed
    rw [obs.effect] at hr
    rw [eq] at fit ⊢
    exact ((ih (by omega) (by omega)).advance hr (dry rfl) rfl).move w.placed fit

private theorem rotary_lane (clock : Bank.Clock H) : 10 ≤ wp t := by
  have tick := Mma.tagged st (Rotary.wait w hj) rfl
  obtain ⟨_,rank⟩ := clock.ranked tick (show Bank.Cell 229456 by unfold Bank.Cell;decide)
  obtain ⟨_,_,site⟩ := rank.when_
  have who {o a q : Nat} {u : Job} (p : Pulse t u (Progress.wait q o a))
      (eq : o = 229456) : 10 ≤ wp t := by
    cases p with
    | rotaryFree hw => exact hw
    | _ => omega
  exact who site rfl

theorem rfill (clock : Bank.Clock H) (he : (k.prog d).Executes H.runs H.X)
    (vis : Visit k t.1 0 0 (tasks k H.runs t.1) r p I)
    (hg : g < 8) (hz : z < 204800)
    (head : H.X.ev x = .own t (t,w.pos (atCopy j g)) 0 (.issue .cpAsync))
    (iss : H.X.issueOf e = some x) (hit : H.X.In e (sm c z)) :
    Use H c z e (8*(I+j)+2) := by
  have hw := rotary_lane w st hj clock
  have idx : AtIssue H t (w.pos (atCopy j g)) (rotaryBlock p I j g) := by
    refine ⟨first p I j,?_,?_⟩
    · unfold rotaryBlock first; split <;> rfl
    · have a := position w st hj hg
      unfold rotaryBlock
      split <;> exact a

  obtain ⟨R,T,tick,h⟩ := actualIssue clock hz head iss hit
  have lane : Copied H.runs t T tick R := by
    rcases h.site with ⟨hi,_⟩|⟨_,hi,_⟩|ok|⟨hi,_⟩
    · omega
    · omega
    · exact ok
    · omega
  obtain ⟨_,hl,_,_,_,_,_,_,_,_,_,rfl,_⟩ := lane
  obtain eq := rotMark.eq rotMark clock idx h.prior
  rw [← eq] at h
  obtain ⟨_,_,hr,obs,_⟩ := (Rotary.copy w hj hg).record w.placed
  cases Option.some.inj (hr.symm.trans h.recd)
  exact .rope (rope (s := slot k r (Rotary.index j (t.2.val-320) g))
    he h hit hw hl vis hj hg ⟨rfl,w.m,_,_,obs.effect⟩)

end Lachesis.SparseAttention.Memory.Input
#print axioms Lachesis.SparseAttention.Memory.Input.rfill
