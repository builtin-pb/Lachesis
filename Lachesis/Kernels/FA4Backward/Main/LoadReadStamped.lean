import Kernels.FA4Backward.Main.LoadReadEffect

/-! # Recovering a unit issue from an acquired notification -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 460000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h : Nat} {z : Feed} {b : Bool} {x y q f : H.E}
  {a : Tile.Plane} {v : Val} {op : AsyncOp}


theorem Evidence.stamped (path : Evidence D H pos) {a : Act}
    (ht : Active D t)
    (mark : ∀ name : H.E → Name S.Thread Place,
      (∀ e, S.prog.evAt H.runs (name e) = some ((H.X.ev e).mapE name)) →
      name x = .unit t (pos t i) k j)
    (hit : (Main.actions D t)[i]? = some a) :
    ∃ r m, (H.runs t)[pos t i]? = some r ∧ shape t a m r := by
  obtain ⟨name,_,_,named,_⟩ := H.graph
  have src : name x = .unit t (pos t i) k j := mark name named
  have seen := named x
  rw [src] at seen
  cases hx : H.X.ev x with
  | init l v => simp [hx,Prog.evAt,Event.mapE,Option.bind_eq_some_iff] at seen
  | own t' r' m' ev => simp [hx,Prog.evAt,Event.mapE,Option.bind_eq_some_iff] at seen
  | unit o y =>
    obtain ⟨t',n,r,ev,hr,ne,own⟩ := path.runs.unit_issuer hx
    obtain ⟨v,z,w,_,_,_,eq,_,_,root,_⟩ := Prog.unit_name named hx
    rw [src] at eq
    obtain ⟨rfl,rfl,rfl,_⟩ := Name.unit.inj eq
    obtain ⟨n',z',ab,no,_⟩ := Prog.own_name named own
    obtain rfl : n' = n := (Prod.mk.inj ab).2.symm
    rw [root] at no
    obtain ⟨rfl,rfl,_,_⟩ := Name.own.inj no
    rcases (path.emb ht).observed hr ⟨_,_,_,own⟩ with hidden|⟨l,c,m,get,same,form⟩
    · rcases hidden with rfl|⟨empty,_⟩
      · exact (ne rfl).elim
      exact (ne empty).elim
    obtain rfl := (path.emb ht).mono.injective same
    obtain rfl := Option.some.inj (get.symm.trans hit)
    exact ⟨r,m,hr,form.1⟩

theorem Evidence.acquired {a : Act} {p c : Nat}
    (path : Evidence D H pos) (s : Pulse.Ticket D t p c i 0)
    (dest : p ∈ [64,80,112,120,144,336])
    (hit : (Main.actions D t)[Pulse.sendAt D t p i 0]? = some a)
    (ask : (plan D H pos).wait (.mb c p) (i+1) q) :
    ∃ r m, (H.runs t)[pos t (Pulse.sendAt D t p i 0)]? = some r ∧ shape t a m r := by
  have bound : 0 < (Word.mode (.mb c p) i).slots := by
    rw [Word.mode_internal s.port]
    exact s.limit
  obtain ⟨e,pay,_⟩ := ((path.proto.good H.ok q).wait ask).reached i
    (Nat.lt_succ_self _) 0 bound
  obtain ⟨u,b,d,w,eq,mark,_⟩ := plan.pulse s.port pay
  obtain ⟨rfl,rfl⟩ := Word.mb.inj eq
  obtain rfl := s.toSeat.unique w.toSeat
  have ne : p ≠ 344 := by rintro rfl; simp at dest
  rw [Pulse.stamp,ite_eq_right ne,ite_eq_left dest] at mark
  exact path.stamped (k:=_) (j:=0) s.active mark hit

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Evidence.acquired
