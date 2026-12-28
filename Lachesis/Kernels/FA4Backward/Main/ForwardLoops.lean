import Kernels.FA4Backward.Main.ForwardSectors
import Kernels.FA4Backward.Main.ForwardEdges

/-! # A whole number of relay or dQ intervals -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Load

set_option maxRecDepth 16384
set_option maxHeartbeats 1250000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {i j : Nat} {b : Book}

def Reducers (D : Setup S) (i : Nat) (t : S.Thread) :=
  warp t < 4 ∧ i ≤ work D t

def Relays (D : Setup S) (i : Nat) (t : S.Thread) :=
  warp t = 14 ∧ i ≤ work D t

theorem through_all (book : b.Exact (Main.actions D t)) (hi : i ≤ b.count) :
    List.IsPrefix (through b i []) (Main.actions D t) := by
  obtain ⟨xs,eq⟩ := book
  obtain ⟨ys,ey⟩ := pages b hi
  refine ⟨ys++xs,?_⟩
  rw [eq,← ey]
  simp only [through,List.append_nil,List.append_assoc]

theorem relay_band (D : Setup S) (i : Nat) :
    Band D (Relays D i) (edgeAt (Pulse.relayBook D) i (fun _ => [])) where
  bound {_} _ w _ _ := ⟨by have := w.1; omega,by have := w.1; omega⟩
  joint {_ _ _} _ w _ _ st _ small := (isolated st small (by rw [w.1]; decide)).elim
  lanes {t u} h w hu sw := by
    have wu : Relays D i u := ⟨sw.2.2.symm.trans w.1,(work_eq D sw.2.1) ▸ w.2⟩
    refine ⟨wu,?_⟩
    rw [edgeAt,edgeAt,votes (through_all (Pulse.relay_exact D w.1) w.2),
      votes (through_all (Pulse.relay_exact D wu.1) wu.2)]
    exact congrArg (· + _) (relay_meter D sw i)

def front14 (D : Setup S) (i : Nat) (t : S.Thread) :=
  Act.poll (sharedBytes (block t) 344 8) .cluster (Phase.odd .parity (i%2)) ::
    picked D t 173 [fixed residentRelease,Relay.notifyPeer t]

theorem front14_path (D : Setup S) (hw : warp t = 14) (hi : i < work D t) :
    List.IsPrefix (through (Pulse.relayBook D t) i (front14 D i t)) (Main.actions D t) := by
  refine through_cut (Pulse.relay_exact D hw) hi ?_
  change List.IsPrefix _ (Relay.step D t i)
  refine ⟨gate (i+1 < work D t) (picked D t 179 [Relay.giveBack t]) ++
    [Act.poll (sharedBytes (block t) 336 8) .cluster (Phase.odd .parity (i%2))] ++
    gate (i+1 < work D t) (picked D t 185 [fixed Relay.proxy,Relay.giveLocal t]),?_⟩
  simp only [front14,List.cons_append,Relay.step,List.append_assoc]

theorem front14_band (D : Setup S) (i : Nat) :
    Band D (Relays D (i+1)) (edgeAt (Pulse.relayBook D) i (front14 D i)) where
  bound {_} _ w _ _ := ⟨by have := w.1; omega,by have := w.1; omega⟩
  joint {_ _ _} _ w _ _ st _ small := (isolated st small (by rw [w.1]; decide)).elim
  lanes {t u} _ w _ sw := by
    have wu : Relays D (i+1) u := ⟨sw.2.2.symm.trans w.1,(work_eq D sw.2.1) ▸ w.2⟩
    refine ⟨wu,?_⟩
    rw [edgeAt,edgeAt,votes (front14_path D w.1 w.2),votes (front14_path D wu.1 wu.2),
      relay_meter D sw i]
    simp only [front14,picked,gate_points,List.filterMap_cons,List.filterMap_nil,
      Relay.notifyPeer,Act.poll,Act.signal,fixed,elect,together,point,ite_self]

theorem reduce_total (D : Setup S) (hw : warp t < 4) :
    Main.actions D t = (Pulse.reduceBook D t).pre ++ (Pulse.reduceBook D t).page (work D t)
      ++ Reduce.trailer t := by
  simp only [Main.actions,role,ite_eq_left hw,Reduce.program,Reduce.iterations,
    Pulse.reduceBook,Book.page,lead,List.append_assoc,List.cons_append,List.nil_append]

open private Marks.turn4 from Kernels.FA4Backward.Main.ForwardTurns in
private theorem reduce_counts (D : Setup S) (w : Reducers D i t) :
    (marks D t (edgeAt (Pulse.reduceBook D) i (fun _ => []) t)).length = 16*i := by
  have head : Marks t (Reduce.start t) [] := Marks.push rfl (Marks.push rfl (Marks.push rfl Marks.nil))
  have body := Marks.loop (n:=16) (x:=4) (Marks.turn4 D w.1) (List.range' 0 i)
  have pre : ((Pulse.reduceBook D t).pre.filterMap mark) = [] := ((Marks.common D t).cat head).ids
  rw [edgeAt,counts (through_all (Pulse.reduce_exact D w.1) w.2),List.filterMap_append,
    pre,List.nil_append]
  rw [Book.page,show (Pulse.reduceBook D t).turn = Reduce.iteration D t from rfl,
    body.ids,List.length_replicate,List.length_range']
  rfl

open private Reduce.initial_agree Reduce.cycles from Kernels.FA4Backward.Main.Reduce in
theorem reduce_band (D : Setup S) (i : Nat) :
    Band D (Reducers D i) (edgeAt (Pulse.reduceBook D) i (fun _ => [])) where
  bound {t} _ w _ lt := by
    have hw := w.1
    have last : 2 ≤ (Reduce.trailer t).length := by
      simp only [Reduce.trailer,List.length_append,List.length_cons,List.length_nil]
      omega
    have end_ := base_le (Pulse.reduceBook D t) w.2
    refine ⟨by omega,fun _ => ?_⟩
    rw [atClose,ite_eq_right (by omega),reduce_total D hw,List.length_append,List.length_append,
      ← Book.baseAt]
    simp only [edgeAt,List.length_nil] at lt
    omega
  lanes {t u} _ w _ sw := by
    have wu : Reducers D i u := ⟨by rw [← sw.2.2]; exact w.1,(work_eq D sw.2.1) ▸ w.2⟩
    refine ⟨wu,?_⟩
    rw [edgeAt,edgeAt,votes (through_all (Pulse.reduce_exact D w.1) w.2),
      votes (through_all (Pulse.reduce_exact D wu.1) wu.2)]
    have seq : ((Pulse.reduceBook D t).page i).filterMap point =
        ((Pulse.reduceBook D u).page i).filterMap point := Reduce.cycles D sw i i rfl
    simp only [List.filterMap_append,seq]
    have pre : (Pulse.reduceBook D t).pre.filterMap point =
        (Pulse.reduceBook D u).pre.filterMap point := Load.both (lead_meter D sw) (Reduce.initial_agree sw)
    rw [pre]
  joint {t u b} _ w _ hc st su small := by
    obtain ⟨_,hu⟩ := (together_roles st su small).resolve_right (fun h => (not_lt.mpr h.1.1) w.1)
    have wu : Reducers D i u := ⟨hu,by rw [work_eq D hc]; exact w.2⟩
    exact ⟨wu,by rw [reduce_counts D w,reduce_counts D wu]⟩

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.reduce_band
#print axioms Lachesis.Backward.Main.Forward.relay_band
