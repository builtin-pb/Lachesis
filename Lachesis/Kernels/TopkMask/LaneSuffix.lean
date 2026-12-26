import Kernels.TopkMask.LaneTailMap
import Kernels.TopkMask.RangeTouch

/-! # Recovering flag and counter positions from an actual event -/

namespace Lachesis.TopkMask.History.Trace.Finish
open Front Exec
variable {S : Launches} {H : History S} {t : S.Thread} {T : H.Trace t}
    {e : H.E} {i j k pc n : Nat} {r : Record} {op : Op Empty .thread}
    (F : T.Finish)

private theorem flag_ne_state (t : S.Thread) (o : Nat) : Reset.flag t ≠ stateWord t o := by
  intro eq
  have head := congrArg (fun ls => ls[0]?) eq
  simp [Reset.flag,stateWord] at head

theorem flag_cases (he : H.X.ev e = .own t (t,n) k (.acc ⟨Reset.flag t,op⟩)) :
    k = 0 ∧
    ((t.2.2.val = 0 ∧ n = T.path.pos (T.seq.endPos+3) ∧ T.seq.endPos+3 < T.path.count ∧
      op = .write .weak F.value) ∨
      (n = T.path.pos (T.seq.endPos+F.flagPos) ∧ T.seq.endPos+F.flagPos < T.path.count ∧
        op = .read .weak .ret (F.reply.1.own 0))) := by
  obtain ⟨j,_,_,_,hn,hit,own,live⟩ := T.flag_end he
  obtain ⟨hk,h⟩ := F.touch hit own rfl
  refine ⟨hk,?_⟩
  rw [Nat.zero_add] at h
  generalize eq : Reset.flag t = ls at h
  cases h with
  | store lead => exact .inl ⟨lead,hn,live,rfl⟩
  | read => exact .inr ⟨hn,live,rfl⟩
  | _ => exact (flag_ne_state _ _ eq).elim

theorem counter_cases (hit : T.seq.done[j]? = some (pc,r))
    (own : (r.own[k]?).bind (·[i]?) = some (.acc ⟨stateWord t 3080,op⟩)) :
    k = 0 ∧ t.2.2.val = 0 ∧
    ((j = 2 ∧ op = .rmw (.strong (.relaxed,.relaxed) .gpu)
      (.atom (.alu (.add 32)) [1] 4) (some .ret) (F.ticket.1.own 0)) ∨
      (j = 12 ∧ Reset.clears F.reply ∧ op = .write (.strong .release .gpu) 0)) := by
  obtain ⟨hk,h⟩ := F.touch hit own rfl
  refine ⟨hk,?_⟩
  rw [Nat.zero_add] at h
  generalize eq : stateWord t 3080 = ls at h
  cases h with
  | mark lead => exact ⟨lead,.inl ⟨rfl,rfl⟩⟩
  | release clear lead => exact ⟨lead,.inr ⟨rfl,clear,rfl⟩⟩
  | bin clear lane hd =>
    have head := congrArg (fun ls => ls[0]?) eq
    simp [stateWord] at head
    omega
  | _ => exact (flag_ne_state _ _ eq.symm).elim

end Lachesis.TopkMask.History.Trace.Finish
#print axioms Lachesis.TopkMask.History.Trace.Finish.flag_cases
#print axioms Lachesis.TopkMask.History.Trace.Finish.counter_cases
