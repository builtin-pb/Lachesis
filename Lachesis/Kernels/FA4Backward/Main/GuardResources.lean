import Kernels.FA4Backward.Main.LifeCross
import Kernels.FA4Backward.Main.ForwardHand
import Kernels.FA4Backward.Main.MeetingSafe
import Kernels.FA4Backward.Main.NamedWg
import Kernels.FA4Backward.Main.PortNamed

/-! # Resource words, including both deallocations of one TMEM pair -/

namespace Lachesis.Backward.Main.Guard
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {e y o v w a q z : H.E} {i j k n m c d p r : Nat}
  {x : Ev Place} {l : Place}

variable {r' : Record} {st : List (Lachesis.Access Place Nat .unit)}
  {b : Lachesis.Access Place Nat .unit} {z' : Loc}
local notation "I" => ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host

variable
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (rounds : ∀ t, Active D t → ∀ k, Cluster.Events H (Cluster.sites D pos) t k)
    (all : S.prog.Executes H.runs H.X) (hc : S.prog.Complete H.runs)
    (prot : (plan D H pos).Protocol Word.mode H.X)

include rounds in
theorem cluster {done : Prop} (h : Active D t) (k : Nat) :
    H.X.Protected (Cluster.word t k) done := by
  have count := (rounds t h k).counted h
  have hs : H.X.space (Cluster.word t k) = .res := by
    rw [H.graph.space]
    simp only [Cluster.word,Launches.prog,Option.bind_some,List.getElem?_eq_getElem t.1.isLt]
    rfl
  exact .resource hs count.reads count.atomic
    (fun _ hit _ hm => count.defined H.graph H.ok hit hm)
    (fun _ _ hw _ hit _ => count.owed H.graph H.ok hw hit)

include emb all in
theorem allocator (c : Nat) :
    H.X.Protected (Alloc.word c) (S.prog.Executes H.runs H.X ∧ S.prog.Complete H.runs) := by
  apply (Forward.events D (.inl all) c).protect D (Handle.census D (.inl all))
  rintro ⟨_,hc⟩ t i x site _ _ rank
  obtain ⟨u,hu,wu,lu,ct⟩ := Forward.issuer_lane (D:=D) (t:=t) ⟨site.launch⟩ rank
    (by decide : 0 < 32)
  obtain ⟨_,_,run⟩ := (emb u hu).finish (Main.complete all hc hu)
  obtain ⟨r,m,hr,sh,_⟩ := run.lookup_action (Forward.release_at D wu true)
  have valid := rank.isLt
  have cluster := site.cluster
  have eq : block u%2 = rank.val := by omega
  obtain ⟨_,_,pre⟩ := Main.prefix_run all hu
  exact ⟨u,_,⟨hu.launch,by omega,eq,wu,m,r,hr,sh.1,pre.clean r (List.mem_of_getElem? hr)⟩,
    lu,fun _ _ _ hit => all.own_event hit⟩

include emb all prot in
theorem hand (c : Nat) :
    H.X.Protected (Alloc.hand c) (S.prog.Executes H.runs H.X ∧ S.prog.Complete H.runs) :=
  (Handle.handEvents D (.inl all) c).protect D (Handle.census D (.inl all))
    (Forward.events D (.inl all) c) (fun done => Life.handover emb all done.2 prot c)

end Lachesis.Backward.Main.Guard
#print axioms Lachesis.Backward.Main.Guard.cluster
#print axioms Lachesis.Backward.Main.Guard.allocator
#print axioms Lachesis.Backward.Main.Guard.hand
