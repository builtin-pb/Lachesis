import Kernels.TopkMask.LanePending
import Kernels.TopkMask.LaneOrdinal
import Proofs.Kit.One

/-! # Ordering stopped threads by their next meeting

A polling read precedes the first warp wait at its meeting number.
At a CTA barrier the second wait also requires the warp wait to have
passed. The done graph contains the first stage of every such record.
-/

namespace Lachesis.TopkMask.Lane
open Front Exec Classical
variable {S : Launches} {E : Type} {D : E → Prop}
    {X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E}
    {G : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) {e // D e}}
    {t : S.Thread} {b : E}

theorem stage (H : History S) (hx : S.prog.Executes H.runs X)
    (hp : X.RestrictsTo D G) (wait : X.WaitsAt D b) (ht : X.thOf b = some t) :
    ∃ i k j x y a, X.ev b = .own t (t,i) k x ∧ ownAt H.runs t i k j = some x ∧
      ownAt H.runs t i 0 0 = some y ∧ G.ev a = .own t (t,i) 0 y := by
  obtain ⟨u,q,k,x,hb⟩ := blocks_thread wait.2.1
  obtain rfl : u = t := by simpa [thOf,hb] using ht
  obtain ⟨_,_,_,hn,ro,_⟩ := hx.upTo
  obtain ⟨i,j,rfl,_,ho⟩ := Prog.own_name hn hb
  obtain ⟨lt,y,hy,_⟩ := H.stage_zero hb ho wait.2.1
  obtain ⟨a,ha⟩ := hx.own_event hy
  have da := wait.2.2 a (Prog.po_own ro ha hb (.inr ⟨rfl,lt⟩))
  exact ⟨_,_,_,_,_,⟨a,da⟩,hb,ho,hy,hp.own ha⟩

def Posted (runs : S.Thread → List Record) (t : S.Thread) (i : Nat) : Prop :=
  ∃ l o y, ownAt runs t i 0 0 = some (.meet l o y)

noncomputable def rank (runs : S.Thread → List Record)
    (X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E)
    (b : E) : Nat :=
  match X.ev b with
  | .own t (_,i) k _ =>
    3 * count (runs t) i + if Posted runs t i then (if k = 1 then 1 else 2) else 0
  | _ => 0

theorem rank_of {i k} {x} {runs : S.Thread → List Record}
    (he : X.ev b = .own t (t,i) k x) :
    rank runs X b = 3 * count (runs t) i +
      if Posted runs t i then (if k = 1 then 1 else 2) else 0 := by
  rw [rank,he]

end Lachesis.TopkMask.Lane
#print axioms Lachesis.TopkMask.Lane.stage
