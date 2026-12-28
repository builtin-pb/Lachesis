import Kernels.FA4SplitContext.SoftRaised
import Kernels.FA4SplitContext.InitUse

/-! # The first ready event of every ordinary barrier user -/
namespace Lachesis.FA4SplitContext.Tile.Low
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {i j k x o : Nat} {d b : H.E}
  {op : Op Empty .thread} {cap : MbCount}

def Initial (H : History c S p f a) (x o : Nat) (d : H.E) :=
  ∃ t : S.Thread, ∃ i, t.1.val=1 ∧ t.2.1.val=x ∧
    H.X.ev d = .own t (t,i) 0 (.acc ⟨shared x o 8,.fresh (site o).2⟩)

theorem initial (F : Frame H) (ht : t.1.val=1)
    (ev : H.X.ev d = .own t (t,i) 0 (.acc ⟨shared t.2.1.val o 8,.fresh cap⟩)) :
    Initial H t.2.1.val o d := by
  obtain ⟨_,⟨P⟩⟩ := setupPath H ht
  exact ⟨_,_,ht,rfl,by rw [← (mark_fresh F P ht ev).2.1]; exact ev⟩

theorem unique (F : Frame H) (a : Initial H x o d) (b' : Initial H x o b) : d=b := by
  obtain ⟨t,i,ht,rfl,ev⟩ := a
  obtain ⟨u,j,hu,ux,ew⟩ := b'
  obtain ⟨_,⟨P⟩⟩ := setupPath H ht
  obtain ⟨_,⟨Q⟩⟩ := setupPath H hu
  obtain ⟨leader,_,m,hr⟩ := mark_fresh F P ht ev
  have lead := (mark_fresh F Q hu (d:=b) (o:=o) (cap:=(site o).2) (by rw [ux]; exact ew)).1
  have same := lead.2
  rw [ux] at same
  have lanes := congrArg Fin.val (leader.2.symm.trans same)
  rw [Tile.lane,Tile.lane] at lanes
  have tu : t = u := AllReduce.thread_ext (ht.trans hu.symm) ux.symm
    (by have := leader.1; have := lead.1; omega)
  subst u
  have m' := (mark_fresh F P hu ew).2.2.1
  have pos := W15.positions m m' (startup_order ..)
  have pos' := W15.positions m' m (startup_order ..)
  have ij : i = j := by omega
  subst j
  exact H.singleton hr ev ew

theorem ready (F : Frame H) (G : H.Barriers (secondIndex H)) (ok : slot o)
    (ht : t.1.val=1)
    (ev : H.X.ev d = .own t (t,i) k (.acc ⟨shared t.2.1.val o 8,op⟩))
    (use : barrierUse op) :
    ∃ z, Initial H t.2.1.val o z ∧ H.X.Cause z d := by
  have ord := after_use F ht ev use (off:=o) (x:=t.2.1.val) rfl
  have ordinary : H.X.tcgen05 d = false ∧ H.X.proxy d = .generic := by
    rw [tcgen05,proxy,ev]
    cases op <;> try first | contradiction | exact ⟨rfl,rfl⟩
    rename_i sem upd dest value
    cases upd <;> first | contradiction | exact ⟨rfl,rfl⟩
  obtain ⟨u,_,_,lead⟩ := leader H ht
  obtain ⟨w,j,b,hw,hc,_,hb,ca⟩ := create (fp:=shared t.2.1.val o 8)
    (cap:=(site o).2) F G ht ev ord ordinary.1
    ordinary.2 (by rw [address,ev]; rfl)
    (fun w _ he l => by rw [← he]; exact (mounted c ok l).1) (mounted c ok lead).2
  exact ⟨b,⟨w,j,hw,hc,hb⟩,ca⟩

end Lachesis.FA4SplitContext.Tile.Low
#print axioms Lachesis.FA4SplitContext.Tile.Low.unique
#print axioms Lachesis.FA4SplitContext.Tile.Low.ready
