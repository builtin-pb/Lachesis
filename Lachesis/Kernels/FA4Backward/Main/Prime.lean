import Kernels.FA4Backward.Main.Seeded

/-! # One initialization as seen by later accesses from either block -/

namespace Lachesis.Backward.Main.Init
open Front Setup Script Exec Cluster

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {p i j c n : Nat} {x y z : H.E} {pos : S.Thread → Nat → Nat}

private theorem line {name : H.E → Name S.Thread Place}
    (hn : ∀ e, S.prog.evAt H.runs (name e) = some ((H.X.ev e).mapE name))
    {v : Ev Place} {b : MbCount}
    (hr : (H.runs t)[i]? = some (seed t p b))
    (ev : H.X.ev z = .own t (t,i) 0 v) :
    name z = .own t i 0 0 := by
  obtain ⟨m,k,eq,hk,atK⟩ := Prog.own_name hn ev
  obtain rfl : i = m := congrArg Prod.snd eq
  cases k with
  | zero => exact hk
  | succ k =>
    rw [ownAt,hr] at atK
    change none = some v at atK
    cases atK

theorem Seeded.eq (a : Seeded D H pos c p x) (b : Seeded D H pos c p y) : x = y := by
  obtain ⟨t,h,bt,i,_,hi,hr,ex⟩ := a
  obtain ⟨u,g,bu,j,_,hj,gr,ey⟩ := b
  obtain ⟨rfl,rfl,rfl⟩ := Init.unique h g (bt.trans bu.symm) hi hj
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  exact inj ((line hn hr ex).trans (line hn gr ey).symm)

theorem before {v : Ev Place}
    (emb : ∀ s, Active D s →
      (schedule (actions D) (finish D) s).Embedding H s (actions D s) (pos s))
    (ev : Events H (Cluster.sites D pos) t 0)
    (h : Active D t) (hc : c-c%2 = block t-block t%2) (hp : p ∈ offsets)
    (later : H.X.ev y = .own t (t,i) n v) (lt : (pair D pos t 0).wait < i)
    (fences : H.X.tcgen05 y = true → ∃ f, (pair D pos t 0).wait < f ∧ f < i ∧
      (H.runs t)[f]? = some ⟨[[.fence .tcAfter]],[]⟩) :
    ∃ z, Seeded D H pos c p z ∧ H.X.BaseCause z y ∧
      ∀ s, H.X.issueOf s = some y → H.X.obj s → H.X.Cause z s := by
  obtain ⟨u,hu,same,rfl,j,b,hj⟩ := possible h hc hp
  have inside : (prior D u)[(headerActs u ++ loader u).length+j]? =
      some (fixed (seed u p b)) := by
    rw [prior,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,hj]
  obtain ⟨record,z,he,prior,all⟩ := installed emb ev h same inside later lt fences
  exact ⟨z,⟨u,hu,rfl,j,b,hj,record,he⟩,prior,all⟩

end Lachesis.Backward.Main.Init
#print axioms Lachesis.Backward.Main.Init.Seeded.eq
#print axioms Lachesis.Backward.Main.Init.before
