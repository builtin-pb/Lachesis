import Kernels.TopkMask.LaneWhole
import Kernels.TopkMask.RangeCounter
import Kernels.TopkMask.RangeTest

/-! # Locating a stopped counter poll

The test is already in the admitted graph. Its address identifies
the counter and its form excludes the increments and release store.
The record then gives the threshold of the following wait.
-/

namespace Lachesis.TopkMask
open Front Exec
set_option Elab.async false
variable {S : Launches} {H : History S} {t : S.Thread} {i j u n k : Nat}
    {e : H.E} {x : Ev (Option Nat × Loc)}

namespace History.Trace

theorem test_pos (T : H.Trace t) (F : T.Finish) {addr sem c v}
    (he : H.X.ev e = .own t (t,n) 0 (.acc ⟨addr,.read sem (.test c) v⟩)) :
    ∃ i u, ∃ a : T.Post i u, n = T.path.pos (a.index+2) := by
  obtain rfl := test_address he
  obtain ⟨lead,⟨i,u,a,⟨rfl,_⟩|⟨eq,_⟩⟩|⟨_,⟨rfl,_⟩|⟨_,_,bad⟩⟩⟩ := T.counter_pos F he
  · cases (a.mark_at he).2
  · exact ⟨i,u,a,eq⟩
  · have bad := (T.exact_at he (T.reset_get (F.mark_get lead))
      (y := F.markEvent) rfl).2
    cases bad
  · cases bad

theorem Post.wait_at {T : H.Trace t} (a : T.Post i u)
    (seen : a.index+2 < T.path.count) (pos : 0 < k)
    (ho : ownAt H.runs t (T.path.pos (a.index+2)) k j = some x) :
    k = 1 ∧ x = a.pollEvent := by
  rw [ownAt,T.get seen a.third,Option.bind_some] at ho
  rcases k with _|_|k
  · omega
  · change [a.pollEvent][j]? = some x at ho
    exact ⟨rfl,List.mem_singleton.mp (List.mem_of_getElem? ho)⟩
  · simp [Action.waiting] at ho

end History.Trace

namespace Lane
variable {E : Type} {D : E → Prop} {R : Nat × Nat → Prop}
    {X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E}
    {G : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) {e // D e}}
    {runs : S.Thread → List Record} {b : E}
    (hc : Contract S [text.program]) (ha : S.Admits [text.program])
    (hi : S.prog.Runs runs) (hx : S.prog.Executes runs X)
    (hang : X.HangAt D R) (hp : X.RestrictsTo D G) (ok : G.Admitted)

theorem locate {T : (History.done hc ha hi hx hang hp ok).Trace t}
    (F : T.Finish) (wait : X.WaitsAt D b) (hb : X.ev b = .own t (t,n) k x)
    (np : ¬Posted runs t n) :
    ∃ i u, ∃ a : T.Post i u, n = T.path.pos (a.index+2) ∧
      X.ev b = .own t (t,T.path.pos (a.index+2)) 1 a.pollEvent ∧
      ∃ e y, G.ev e = .own t (t,T.path.pos (a.index+2)) 0 y := by
  let H := History.done hc ha hi hx hang hp ok
  obtain ⟨_,_,_,hn,_⟩ := hx.upTo
  obtain ⟨m,j,eq,_,ho⟩ := Prog.own_name hn hb
  obtain rfl : n = m := congrArg Prod.snd eq
  obtain ⟨pos,y,hy,⟨l,o,z,rfl⟩|⟨addr,sem,c,v,rfl⟩⟩ := H.stage_zero hb ho wait.2.1
  · exact (np ⟨l,o,z,hy⟩).elim
  obtain ⟨e,he⟩ := at_wait hx hp wait hb pos hy
  obtain ⟨i,u,a,rfl⟩ := T.test_pos F he
  obtain ⟨rfl,rfl⟩ := a.wait_at (a.test_at he).1 pos ho
  exact ⟨i,u,a,rfl,hb,e,_,he⟩

end Lane
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.Lane.locate
