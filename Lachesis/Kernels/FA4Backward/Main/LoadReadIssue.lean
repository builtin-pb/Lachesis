import Kernels.FA4Backward.Main.LoadReadArr
import Kernels.FA4Backward.Main.LoadReadMulticast

/-! # Real record events at the labelled send positions -/

namespace Lachesis.Backward.Main.Load.Feed.Ticket
open Front Setup Exec

set_option maxHeartbeats 1200000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {H : History S} {pos : S.Thread → Nat → Nat}
  {z : Feed} {t : S.Thread} {a o : H.E} {v : Val} {u : Told}
  {n c i k b : Nat} {x : Ev Place}

theorem arm (h : z.Ticket true D t c i 0)
    (atIndex : n = pos t (z.sendAt true D t i 0))
    (hr : (H.runs t)[n]? = some (signalRecord (sharedBytes c z.ready 8)
      .cta .release (parts z.ready i).sum u))
    (ev : H.X.ev a = .own t (t,n) 0 x) :
    Arr D H pos (.mb c z.ready) i 0 a := by
  obtain ⟨marked,eff⟩ := Stamp.arm (w:=.mb c z.ready) hr ev
  refine ⟨t,z,true,c,h,rfl,?_,?_⟩
  · simp only [postAt,extra_zero,Bool.true_and,Bool.false_eq_true,↓reduceIte,← atIndex,stamp,eq_self,true_or]
    exact marked
  simp only [postAt,extra_zero,Bool.true_and,Bool.false_eq_true,↓reduceIte,← atIndex]
  rw [Word.mode_full (p:=z.ready) (by cases z <;> decide),(full_arm _ _ _).2]
  exact eff

theorem completion {ls ld lf : List Place} {r s : Val}
    (h : z.Ticket true D t c i (nFull c z.ready+k))
    (atIndex : n = pos t (z.sendAt true D t i (nFull c z.ready+k)))
    (credit : (parts z.ready i)[k]? = some b)
    (hr : (H.runs t)[n]? = some (tileRec ls ld (sharedBytes c z.ready 8) lf b r s))
    (own : H.X.ev o = .own t (t,n) 0 (.issue .bulkMb))
    (ev : H.X.ev a = .unit o (.signal (sharedBytes c z.ready 8) (.mb 0 (-b)) v)) :
    Arr D H pos (.mb c z.ready) i (nFull c z.ready+k) a := by
  refine ⟨t,z,true,c,h,rfl,?_,?_⟩
  · have ne : nFull c z.ready + k ≠ 0 := by have := full_pos c z.ready; omega
    simp only [postAt,stamp,extra_part,ne,or_false,Bool.true_and,Bool.false_eq_true,
       ↓reduceIte,← atIndex]
    exact Stamp.copy (w:=.mb c z.ready) hr own ev
  simp only [postAt,extra_part,Bool.true_and,Bool.false_eq_true,↓reduceIte,← atIndex]
  rw [Word.mode_full (p:=z.ready) (by cases z <;> decide),(full_part c credit).2]
  exact .unit _ _ _ own ev

theorem vote (h : z.Ticket true D t c i 1) (peer : z.extra c 1)
    (atIndex : n = pos t (z.voteAt D t i))
    (hr : (H.runs t)[n]? = some (signalRecord (sharedBytes c z.ready 8)
      .cluster .relaxed 0 u))
    (ev : H.X.ev a = .own t (t,n) 0 x) :
    Arr D H pos (.mb c z.ready) i 1 a := by
  obtain ⟨marked,whereAt⟩ := Stamp.ownRmw (w:=.mb c z.ready) hr ev
  have place := (h.odd peer).1
  have pv := (extra_eq.mp peer).1
  refine ⟨t,z,true,c,h,rfl,?_,?_⟩
  · simp only [postAt,stamp,peer,or_true,Bool.true_and,↓reduceIte,← atIndex]
    exact marked
  simp only [postAt,peer,Bool.true_and,↓reduceIte,← atIndex]
  rw [Word.mode_full (p:=z.ready) (by cases z <;> decide),fullMode,pv]
  exact .remote c z.ready (by omega) rfl _ whereAt

theorem return_update (h : z.Ticket false D t c i k) :
    (Word.mode (.mb c (z.ready+8)) i).upd k = .mb 1 0 := by
  have ne : z ≠ .kt := fun kt => Bool.noConfusion (h.kt kt).1
  have mem : z.ready+8 ∈ [8,24,40,56,312] := by
    cases z <;> first | decide | contradiction
  rw [Word.mode_empty mem]
  exact (empty_part (p:=z.ready+8) (k:=k) (by cases z <;> exact h.limit)).2

theorem release (h : z.Ticket false D t c i k) (stat : z.localWord = true)
    (atIndex : n = pos t (z.sendAt false D t i k))
    (hr : (H.runs t)[n]? = some (signalRecord (sharedBytes c (z.ready+8) 8)
      .cta .release 0 u))
    (ev : H.X.ev a = .own t (t,n) 0 x) :
    Arr D H pos (.mb c (z.ready+8)) i k a := by
  obtain ⟨marked,eff⟩ := Stamp.arm (w:=.mb c (z.ready+8)) hr ev
  refine ⟨t,z,false,c,h,rfl,?_,?_⟩
  · rw [show z.postAt false D t c i k = z.sendAt false D t i k from rfl,← atIndex,stamp,ite_eq_right (by decide : ¬false=true),ite_eq_left stat]
    exact marked
  simp only [postAt,Bool.false_and,Bool.false_eq_true,↓reduceIte,← atIndex,h.return_update]
  exact eff

theorem multicast (h : z.Ticket false D t c i k) (tile : z.localWord = false)
    (atIndex : n = pos t (z.sendAt false D t i k))
    (hr : (H.runs t)[n]? = some (reported t (z.ready+8) u))
    (own : H.X.ev o = .own t (t,n) 0 (.issue .commit))
    (ev : H.X.ev a = .unit o (.signal (sharedBytes c (z.ready+8) 8) (.mb 1 0) v)) :
    Arr D H pos (.mb c (z.ready+8)) i k a := by
  have even := h.even tile
  refine ⟨t,z,false,c,h,rfl,?_,?_⟩
  · simp only [postAt,Bool.false_and,← atIndex,stamp,tile,Bool.false_eq_true,↓reduceIte]
    exact Stamp.multicast even hr own ev
  simp only [postAt,Bool.false_and,Bool.false_eq_true,↓reduceIte,← atIndex,h.return_update]
  exact .unit _ _ _ own ev

end Lachesis.Backward.Main.Load.Feed.Ticket
#print axioms Lachesis.Backward.Main.Load.Feed.Ticket.completion
#print axioms Lachesis.Backward.Main.Load.Feed.Ticket.multicast
