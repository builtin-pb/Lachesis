import Kernels.FA4Backward.Main.LifeWait
import Kernels.FA4Backward.Main.PulseReceipt
import Kernels.FA4Backward.Main.PulseTail
import Kernels.FA4Backward.Main.ForwardClose

/-! # Receivers for internal messages

The final dQ return has its own terminal poll. Every pulse can
therefore use a direct consumer, including every peer credit. -/

namespace Lachesis.Backward.Main.Life
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {e y o v w a q z : H.E} {i j k n m c d p r : Nat}
  {x : Ev Place} {l : Place}

variable
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (rounds : ∀ t, Active D t → ∀ k, Cluster.Events H (Cluster.sites D pos) t k)
    (all : S.prog.Executes H.runs H.X) (hc : S.prog.Complete H.runs)
    (prot : (plan D H pos).Protocol Word.mode H.X)

theorem handshake (D : Setup S) (hw : warp t = 12) :
    Pulse.Series D t 296 (fun _ => Forward.atStop D t+6) 1 :=
  ⟨Forward.close_at D hw 6,fun _ _ _ => by omega,fun _ _ _ _ _ => by omega⟩

theorem receiver (s : Pulse.Site D t p c i k) :
    ∃ u : S.Thread, ∃ f, Active D u ∧ block u = c ∧ Pulse.Series D u p f (i+1) := by
  have turn := s.turn
  have same := s.owner
  have h := s.active
  have pick (n : Nat) (lt : n < 16) :
      ∃ u : S.Thread, Active D u ∧ block u = c ∧ warp u = n ∧ work D u = work D t := by
    obtain ⟨u,hu,cu,id⟩ := peer h same (show n*32 < 512 by omega)
    exact ⟨u,hu,cu,by rw [warp,id]; omega,work_eq D (by rw [cu,same])⟩
  have port := s.port
  simp only [Pulse.offsets,List.mem_cons,List.not_mem_nil,or_false] at port
  rcases port with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨u,hu,cu,hw,eq⟩ := pick 4 (by decide)
    have hw : 4 ≤ warp u ∧ warp u < 12 := by omega
    have hi : i < work D u := by rw [eq]; exact turn
    exact ⟨u,_,hu,cu,Pulse.s_test hw hi⟩
  · obtain ⟨u,hu,cu,hw,eq⟩ := pick 12 (by decide)
    have hw : Pulse.issuing u := ⟨hw,by rw [cu]; exact s.anchor (by decide)⟩
    have hi : i < work D u := by rw [eq]; exact turn
    exact ⟨u,_,hu,cu,Pulse.seen72 hw (Nat.succ_le_of_lt hi)⟩
  · obtain ⟨u,hu,cu,hw,eq⟩ := pick 4 (by decide)
    have hw : 4 ≤ warp u ∧ warp u < 12 := by omega
    have hi : i < work D u := by rw [eq]; exact turn
    exact ⟨u,_,hu,cu,Pulse.dp_test hw hi⟩
  · obtain ⟨u,hu,cu,hw,eq⟩ := pick 12 (by decide)
    have hw : Pulse.issuing u := ⟨hw,by rw [cu]; exact s.anchor (by decide)⟩
    have hi : i < work D u := by rw [eq]; exact turn
    exact ⟨u,_,hu,cu,Pulse.seen88 hw (Nat.succ_le_of_lt hi)⟩
  · obtain ⟨u,hu,cu,hw,eq⟩ := pick 12 (by decide)
    have hw : Pulse.issuing u := ⟨hw,by rw [cu]; exact s.anchor (by decide)⟩
    have hi : i < work D u := by rw [eq]; exact turn
    exact ⟨u,_,hu,cu,Pulse.seen96 hw (Nat.succ_le_of_lt hi) (by omega)⟩
  · obtain ⟨u,hu,cu,hw,eq⟩ := pick 4 (by decide)
    have hw : 4 ≤ warp u ∧ warp u < 12 := by omega
    have hi : i+1 < work D u := by rw [eq]; exact turn
    exact ⟨u,_,hu,cu,Pulse.ds_test hw hi⟩
  · obtain ⟨u,hu,cu,hw,eq⟩ := pick 4 (by decide)
    have hw : 4 ≤ warp u ∧ warp u < 12 := by omega
    rw [s.single (by decide)]
    exact ⟨u,_,hu,cu,(Final.location D hw .v).1⟩
  · obtain ⟨u,hu,cu,hw,eq⟩ := pick 4 (by decide)
    have hw : 4 ≤ warp u ∧ warp u < 12 := by omega
    rw [s.single (by decide)]
    exact ⟨u,_,hu,cu,(Final.location D hw .k).1⟩
  · obtain ⟨u,hu,cu,hw,eq⟩ := pick 0 (by decide)
    have hi : i < work D u := by rw [eq]; exact turn
    exact ⟨u,_,hu,cu,Pulse.reduce_test (by omega) hi⟩
  · obtain ⟨u,hu,cu,hw,eq⟩ := pick 12 (by decide)
    have hw : Pulse.issuing u := ⟨hw,by rw [cu]; exact s.anchor (by decide)⟩
    have hi : i+1 ≤ work D u := by rw [eq]; exact turn
    rcases hi.lt_or_eq with more|last
    · exact ⟨u,_,hu,cu,Pulse.seen152 hw more⟩
    exact ⟨u,_,hu,cu,Pulse.drained152 hw last⟩
  · obtain ⟨u,hu,cu,hw,eq⟩ := pick 12 (by decide)
    rw [s.single (by decide)]
    exact ⟨u,_,hu,cu,handshake D hw⟩
  · obtain ⟨u,hu,cu,hw,eq⟩ := pick 4 (by decide)
    rw [s.single (by decide)]
    exact ⟨u,_,hu,cu,Final.loader_at D (by omega)⟩
  · obtain ⟨u,hu,cu,hw,eq⟩ := pick 14 (by decide)
    have hi : i < work D u := by rw [eq]; exact turn
    exact ⟨u,_,hu,cu,Pulse.seen336 hw hi (by omega)⟩
  · obtain ⟨u,hu,cu,hw,eq⟩ := pick 14 (by decide)
    have hi : i < work D u := by rw [eq]; exact turn
    exact ⟨u,_,hu,cu,Pulse.relay_test hw hi⟩
  · obtain ⟨u,hu,cu,hw,eq⟩ := pick 12 (by decide)
    have hw : Pulse.issuing u := ⟨hw,by rw [cu]; exact s.anchor (by decide)⟩
    have hi : i < work D u := by rw [eq]; exact turn
    exact ⟨u,_,hu,cu,Pulse.seen352 hw (Nat.succ_le_of_lt hi) (by omega)⟩

include emb all hc prot in
theorem internal (pay : Pulse.Arr D H pos (.mb c p) i k a) :
    ∃ y, H.X.IsExit y ∧ H.X.ctaOf y = (1,c) ∧ H.X.BaseOrBefore a y := by
  have arr : (plan D H pos).arr (.mb c p) i k a := .inr (.inl pay)
  obtain ⟨t,_,_,s,eq,_⟩ := pay
  cases eq
  obtain ⟨u,f,hu,cu,z⟩ := receiver s
  exact pulse_done emb all hc prot arr s.port hu cu z

end Lachesis.Backward.Main.Life
#print axioms Lachesis.Backward.Main.Life.internal
