import Kernels.FA4Backward.Main.ForwardEnd
import Kernels.FA4Backward.Main.ForwardRoute
import Kernels.FA4Backward.Main.ForwardPoll
import Kernels.FA4Backward.Main.PulseTail
import Kernels.FA4Backward.Main.PulseReceipt

/-! # Issuer progress through the final peer signal

Every lane has its own seat, including the lanes that never issued
a matrix instruction. Assemble all 32 of the remote stores from the
covered action prefixes, then pass the opposite acquire. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Exec Script Warp Named

set_option maxRecDepth 12288
set_option maxHeartbeats 1300000

variable {S : Launches} {D : Setup S} {σ : Stall S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j k m p c : Nat} {r : Record} {x : Told} {a : H.E}

theorem posted_at (D : Setup S) (t : S.Thread) :
    Pulse.sendAt D t 296 0 (lane t) = atStop D t + 5 := by
  simp only [Pulse.sendAt,Pulse.send,↓reduceIte,Nat.zero_add,Load.lead,atStop,atTake,
    List.length_append,List.length_singleton]
  rfl

theorem posted (h : Active D t) (hw : warp t = 12)
    (emb : (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (hr : (H.runs t)[pos t (atStop D t + 5)]? =
      some (signalRecord (sharedBytes (Issuer.other t) 296 8) .cluster .release 0 x))
    (ev : H.X.ev a = .own t (t,pos t (atStop D t + 5)) 0
      (.acc ⟨sharedBytes (Issuer.other t) 296 8,.rmw (.strong (.relaxed,.release) .cluster)
        (.mb 1 0) (some .ret) (x.own 0)⟩)) :
    (plan D H pos).arr (.mb (Issuer.other t) 296) 0 (lane t) a := by
  rw [← posted_at D t] at hr ev
  have bound : lane t < 32 := by unfold lane; omega
  exact .inr (.inl (Pulse.posted (Pulse.peer_ticket h hw) rfl
    (Pulse.credit bound) emb hr ev))

theorem issuer_lane (h : Active D t) (r : Fin 2) (lt : k < 32) :
    ∃ u, Active D u ∧ warp u = 12 ∧ lane u = k ∧
      block u = block t - block t%2 + r.val := by
  obtain ⟨u,⟨ht,same,rank,here⟩,_⟩ :=
    D.rank_thread (t:=t) h.launch r.isLt (i:=384+k) (by omega)
  rw [D.main t h.launch,(D.main_even _).1,(D.main_even _).1] at same
  rw [D.main t h.launch,D.main_rank] at rank
  exact ⟨u,⟨ht⟩,by unfold warp; omega,by unfold lane; omega,by omega⟩

private theorem signal_visible {fp : List Place} {wr : Wr} {sc : Scope} {tx : Nat}
    (sh : shape t (.signal fp sc wr tx) m r) :
    ¬Hidden t r := by
  obtain ⟨⟨_,rfl⟩,_⟩ := sh
  intro hid
  rcases hid.2 _ (.head _) _ (.head _) with ⟨_,_,_,_,eq⟩|⟨_,_,eq⟩ <;> cases eq

theorem handshake (h : Active D t) (before : σ.Earlier 1) (hw : warp t = 12)
    (prot : (plan D σ.H pos).Protocol Word.mode σ.H.X)
    (emb : ∀ u, Active D u →
      (schedule (actions D) (finish D) u).Embedding σ.H u (actions D u) (pos u))
    (prior : ∀ u, Active D u → warp u = 12 → ∀ j ≤ atStop D u + 5, ¬Pending σ D u j) :
    ¬ Pending σ D t (atStop D t + 6) := by
  apply single (p:=296) (c:=block t) (sc:=.cluster) prot (close_at D hw 6) (by decide)
  intro k limit
  have lt : k < 32 := limit
  obtain ⟨u,hu,wu,lu,peer⟩ := issuer_lane h ⟨1-block t%2,by omega⟩ lt
  have other : Issuer.other u = block t := by
    unfold Issuer.other Issuer.rank
    simp only at peer
    omega
  rw [← other,← lu]

  have ready := indexed hu before (emb _ hu) (prior _ hu wu)
  have claim : (actions D u)[atStop D u+5]? = some
      (.signal (sharedBytes (Issuer.other u) 296 8) .cluster .release 0) :=
    close_at D wu 5
  obtain ⟨_,_,hr,⟨⟨v,rfl⟩,_⟩,cov⟩ := ready _ claim (fun _ _ sh => signal_visible sh)
  obtain ⟨a,ev⟩ := cov (k:=0) (j:=0)
    (y:=.acc ⟨sharedBytes (Issuer.other u) 296 8,
      .rmw (.strong (.relaxed,.release) .cluster) (.mb 1 0) (some .ret) (v.own 0)⟩)
    (by rw [ownAt,hr]; rfl)
  exact ⟨a,posted hu wu (emb _ hu) hr ev⟩

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.handshake
