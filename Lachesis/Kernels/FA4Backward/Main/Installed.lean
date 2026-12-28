import Kernels.FA4Backward.Main.Seeds
import Kernels.FA4Backward.Main.Publish

/-! # Every installed word uses the last publication fence

The same fence covers all previous seeds. The final common send
and receive then precede every instruction in the role program. -/

namespace Lachesis.Backward.Main.Init
open Front Setup Script Exec Cluster

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
    {i j : Nat} {a : Act} {pos : S.Thread → Nat → Nat}

def prior (D : Setup S) (t : S.Thread) := headerActs t ++ loader t ++ init D t

theorem cut (D : Setup S) (t : S.Thread) :
    actions D t = prior D t ++
      (fixed initFence :: emit t 0 :: take t 0 :: firstAction t :: role D t) := by
  rw [actions,divided,List.append_assoc]
  rfl

open private Cluster.selected Cluster.pair_in from Kernels.FA4Backward.Main.NamedIndex in
theorem last_emit (D : Setup S) (t : S.Thread) :
    (prior D t).length + 1 = actionIndex D t (emit t 0) := by
  have atE : (actions D t)[(prior D t).length + 1]? = some (emit t 0) := by
    rw [cut,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    rfl
  exact (Cluster.selected (p:=129) (by decide) atE rfl
    (Cluster.pair_in D t (by decide : 0 < 1)).1 rfl).1

open private Cluster.selected Cluster.pair_in from Kernels.FA4Backward.Main.NamedIndex in
theorem last_take (D : Setup S) (t : S.Thread) :
    (prior D t).length + 2 = actionIndex D t (take t 0) := by
  have atE : (actions D t)[(prior D t).length + 2]? = some (take t 0) := by
    rw [cut,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    rfl
  exact (Cluster.selected (p:=130) (by decide) atE rfl
    (Cluster.pair_in D t (by decide : 0 < 1)).2 rfl).1

theorem last_fence (D : Setup S) (t : S.Thread) :
    (actions D t)[(prior D t).length]? = some (fixed initFence) := by
  rw [cut,List.getElem?_append_right (by omega),Nat.sub_self]
  rfl

theorem take_lt : actionIndex D t (take t 0) < (prologue D t).length := by
  rw [← last_take,divided,List.length_append]
  exact Nat.lt_succ_self _

theorem passed_last (emb :
    (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (there : H.Present t i) (lt : (pair D pos t 0).wait < i) :
    Passed H t (pair D pos t 0).wait (recv t 0) := by
  obtain ⟨_,m,hr,⟨⟨⟨v,rfl⟩,_⟩,_⟩,reply⟩ :=
    emb.prior there lt (pair_present D t (by decide : 0 < 1)).2
  exact ⟨m,_,v,hr,reply (.check _ 0) rfl⟩

theorem installed {p : Nat} {count : MbCount} {y : H.E} {n : Nat} {x : Ev Place}
    (emb : ∀ s, Active D s →
      (schedule (actions D) (finish D) s).Embedding H s (actions D s) (pos s))
    (ev : Events H (Cluster.sites D pos) t 0) (h : Active D t) (same : Same t u)
    (entry : (prior D u)[j]? = some (fixed (seed u p count)))
    (later : H.X.ev y = .own t (t,i) n x) (lt : (pair D pos t 0).wait < i)
    (fences : H.X.tcgen05 y = true → ∃ f, (pair D pos t 0).wait < f ∧ f < i ∧
      (H.runs t)[f]? = some ⟨[[.fence .tcAfter]],[]⟩) :
    (H.runs u)[pos u j]? = some (seed u p count) ∧
    ∃ z, H.X.ev z = .own u (u,pos u j) 0
        (.acc ⟨sharedBytes (block u) p 8,.fresh count⟩) ∧ H.X.BaseCause z y ∧
      ∀ s, H.X.issueOf s = some y → H.X.obj s → H.X.Cause z s := by
  have here : H.Present t i := ⟨_,_,_,later⟩
  have passed := passed_last (emb t h) here lt
  obtain ⟨b,hb⟩ := returned (d:=pair D pos t 0) h passed (here.before lt)
  have slot := at_pair D pos u (by decide : 0 < 1)
  obtain ⟨a,⟨_,ha⟩,_⟩ := ev.observed h hb same slot
  have sent : H.Present u (pair D pos u 0).arrive := ⟨_,_,_,ha⟩
  have path := emb u (same.active h)
  have fj : pos u j < pos u (prior D u).length :=
    path.mono (List.getElem?_eq_some_iff.mp entry).1
  have fa : pos u (prior D u).length < (pair D pos u 0).arrive := by
    apply path.mono
    rw [← last_emit]; omega
  have inProg : (actions D u)[j]? = some (fixed (seed u p count)) := by
    rw [cut,List.getElem?_append_left (List.getElem?_eq_some_iff.mp entry).1,entry]
  obtain ⟨_,_,fresh,⟨⟨rfl,_⟩,_⟩,_⟩ := path.prior sent (fj.trans fa) inProg
  obtain ⟨_,_,fence,⟨⟨rfl,_⟩,_⟩,_⟩ := path.prior sent fa (last_fence D u)
  exact ⟨fresh,ev.init_before h same slot fresh fence fj fa passed later lt fences⟩

end Lachesis.Backward.Main.Init
#print axioms Lachesis.Backward.Main.Init.installed
