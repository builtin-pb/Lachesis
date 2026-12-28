import Kernels.FA4Backward.Main.ForwardExact
import Kernels.FA4Backward.Main.PortProtocol
import Kernels.FA4Backward.Main.ForwardPoll

/-! # Window of an unfinished parity test

At a label m the positive phases through m−1 have already been
observed by this thread. A completed phase m answers the test unless
the producer has also completed the next phase. Use the test event
itself to identify the seed at m = 0. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Exec Script Named

set_option maxRecDepth 12288
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j c k p m : Nat} {sc : Scope} {rd : Rd} {w : Word}

variable (emb : ∀ t, Active D t →
    (schedule (actions D) (finish D) t).Embedding σ.H t (actions D t) (pos t))

include emb in
theorem skipped (hp : p ∈ Init.offsets)
    (ha : (actions D t)[i]? = some (.poll (sharedBytes c p 8) sc (m%2 == 0) rd))
    (cur : Stopped σ D t (pos t) i)
    (complete : ∀ n, n+1 = m → (plan D σ.H pos).Full Word.mode (.mb c p) n) :
    (plan D σ.H pos).Full Word.mode (.mb c p) m := by
  have rounds : ∀ t, Active D t → ∀ k, Cluster.Events σ.H (Cluster.sites D pos) t k :=
    fun _ h => Cluster.from_embeddings emb h
  have prot := plan.protocol emb rounds σ.sound
  by_contra incomplete
  cases m with
  | succ m => exact next_phase prot ha (complete _ rfl) incomplete cur.pending
  | zero =>
    refine first_phase prot ha ?_ incomplete cur.pending
    intro a j u ev
    refine plan.from_event emb rounds hp (not_init_own ev) ?_ ?_
    · rw [Exec.Reads,acc?,ev]; rfl
    exact (fp_own ev).trans (Reduction.shared_map S _ _ _)

theorem all_before
    (prot : (plan D σ.H pos).Protocol Word.mode σ.H.X)
    {q : σ.H.E} (test : (plan D σ.H pos).wait w m q) (lt : j < m) :
    (plan D σ.H pos).Full Word.mode w j := by
  intro k hk
  obtain ⟨a,h,_⟩ := ((prot.good σ.H.ok q).wait test).reached j lt k hk
  exact ⟨a,h⟩

theorem test_record (atI : (actions D t)[i]? = some (.poll (sharedBytes c p 8) sc (m%2 == 0) rd))
    (cur : Stopped σ D t (pos t) i) :
    ∃ a u, σ.H.X.ev a = .own t (t,pos t i) 0 (.acc ⟨sharedBytes c p 8,
      .read (.strong .relaxed sc) (.test (.parity (m%2 == 0))) u⟩) := by
  obtain ⟨q,v,wait,_,ev⟩ := cur.poll _ _ _ _ atI
  obtain ⟨x,hx,b,other,_,j,k,d,y,r,ev',hr,atY,sh⟩ := cur.pending
  cases Option.some.inj (hx.symm.trans atI)
  obtain ⟨⟨u,rfl⟩,_⟩ := sh
  obtain ⟨_,_,_,_,ro,_⟩ := σ.hx.upTo
  have eq : j = pos t i := by
    rcases lt_trichotomy j (pos t i) with lt|same|gt
    · exact (other.1.1 (wait.1.2.2 _ (Prog.po_own ro ev' ev (.inl lt)))).elim
    · exact same
    exact (wait.1.1 (other.1.2.2 _ (Prog.po_own ro ev ev' (.inl gt)))).elim
  subst j
  obtain ⟨a,ha⟩ := σ.before_wait wait.1 ev (n:=0) (j:=0)
    (y:=.acc ⟨sharedBytes c p 8,.read (.strong .relaxed sc)
      (.test (.parity (m%2 == 0))) (u.own 0)⟩)
    (.inr ⟨rfl,by decide⟩) (by rw [ownAt,hr]; rfl)
  exact ⟨a,_,ha⟩


include emb in
theorem floor_pulse (h : Active D t) (hp : p ∈ Pulse.offsets)
    {f : Nat → Nat} (s : Pulse.Series D t p f m)
    (cur : Stopped σ D t (pos t) (f m)) (lt : j+1 < m) :
    (plan D σ.H pos).Full Word.mode (.mb (block t) p) j := by
  have prot := plan.protocol emb (fun _ hu => Cluster.from_embeddings emb hu) σ.sound
  obtain ⟨a,v,he⟩ := test_record (m:=m) (p:=p) (c:=block t) (sc:=.cluster) s.hit cur
  obtain ⟨d,rfl⟩ : ∃ d, m = d+2 := ⟨m-2,by omega⟩
  obtain ⟨q,wait,_⟩ := s.prev.prior h hp (emb t h) he
    ((emb t h).mono (s.earlier (d+1) (by omega) (by omega)).2)
  exact all_before prot (.inr (.inl wait)) (by omega)

include emb in
theorem floor_load (h : Active D t) {z : Load.Feed} {b : Bool}
    (role : z.roleOf b t) (ok : z.Valid b (work D t) i)
    (cur : Stopped σ D t (pos t) (z.pollAt b D t i))
    (lt : j+1 < Load.Feed.phase b i) :
    (plan D σ.H pos).Full Word.mode (.mb (block t) (z.offset (!b))) j := by
  have prot := plan.protocol emb (fun _ hu => Cluster.from_embeddings emb hu) σ.sound
  obtain ⟨a,v,he⟩ := test_record (m:=Load.Feed.phase b i) (p:=z.offset (!b))
    (c:=block t) (sc:=z.testScope b t) (Load.Feed.poll_get h role ok) cur
  have prev : i-1 < i := by unfold Load.Feed.phase at lt; split at lt <;> omega
  obtain ⟨q,wait,_⟩ := Load.poll_prior h role (Load.Feed.phase_before ok prev) (emb t h)
    he ((emb t h).mono (Load.Feed.poll_order h ok prev))
  exact all_before prot (.inl wait) (by
    unfold Load.Feed.phase at lt ⊢
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at lt ⊢ <;> omega)

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.floor_pulse
#print axioms Lachesis.Backward.Main.Forward.floor_load
