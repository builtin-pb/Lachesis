import Kernels.FA4Backward.Main.ForwardRoom
import Kernels.FA4Backward.Main.ForwardLast

/-! # Both allocating lanes reach the extra arrival in a stall

First rank zero posts, then rank one posts. The last reset test
is optional. In particular neither side has to leave the whole
instruction for its partner to get a response. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Exec Script Warp Named Alloc

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {i j k n : Nat} {b : σ.E} {v : Val}

theorem pick_leader (h : Active D t) (q : Fin 2) :
    ∃ u, Active D u ∧ warp u = 12 ∧ lane u = 0 ∧
      hand (block t) = hand (block u) ∧ block u%2 = q.val := by
  obtain ⟨u,⟨ht,same,rank,here⟩,_⟩ :=
    D.rank_thread (t:=t) h.launch q.isLt (i:=384) (by decide)
  rw [D.main t h.launch,(D.main_even _).1,(D.main_even _).1] at same
  rw [D.main t h.launch,D.main_rank] at rank
  exact ⟨u,⟨ht⟩,by rw [warp,here],by rw [lane,here],
    by rw [hand,hand,same],rank⟩

def Past (σ : Stall S) (D : Setup S) (t : S.Thread) (n : Nat) : Prop :=
  ∃ i r, (σ.H.runs t)[i]? = some r ∧ shape t (.alloc t) (slot D t (atTake D t)) r ∧
    r.fails = false ∧ ∀ ⦃k j y⦄, k ≤ n → ownAt σ.H.runs t i k j = some y →
      ∃ e, σ.H.X.ev e = .own t (t,i) k y

theorem past (h : Active D t) (before : σ.Earlier 1) (hw : warp t = 12)
    (later : ∀ ⦃i k b⦄, Halt σ D t i k b → Test σ t (slot D t (atTake D t)) i k b →
      n < k) : Past σ D t n := by
  rcases reached_action h before (take_at D hw) (prior_common h before) with seen|pend
  · obtain ⟨i,r,hr,cov,sh,_,pass⟩ := seen _ (take_at D hw)
    exact ⟨_,_,hr,sh,pass,fun _ _ _ _ atK => cov atK⟩
  obtain ⟨i,k,b,halt,test⟩ := stopped h before hw pend
  obtain ⟨r,hr,sh,pass⟩ := halt.record
  exact ⟨_,_,hr,sh,pass,fun _ _ _ le atK => halt.prior (le.trans_lt (later halt test)) atK⟩

theorem sent (h : Active D t) (before : σ.Earlier 1) :
    ∃ e, Post σ.H (block t) 0 e := by
  obtain ⟨u,active,issuer,lead,eq,side⟩ := pick_leader h 0
  have even : block u%2 = 0 := side
  have after : Past σ D u 5 := by
    apply past active before issuer
    intro i k b halt test
    cases test with
    | room _ _ atK ev =>
      subst k
      exact (halt.room lead even ev).elim
    | initial _ _ atK ev =>
      have no := halt.not_posted lead (by omega)
      rw [even] at no
      exact (zero_start D no ev halt.blocked).elim
    | reset => omega
    | receive => omega
    | finish late _ => have := (late lead).1 even; omega

  obtain ⟨i,r,hr,sh,pass,done⟩ := after
  obtain ⟨n,_,lo,store,_⟩ := even_stores lead even sh pass
  obtain ⟨e,he⟩ := done (k:=5) (j:=0)
    (y:=.acc ⟨[hand (block u)],.write (.strong .relaxed .cluster) (n+1)⟩)
    le_rfl (by rw [ownAt,hr]; simp [store])
  exact ⟨e,u,i,n+1,active.launch,lead,eq,even,⟨_,_,hr,sh,pass⟩,lo,he⟩

theorem reset (h : Active D t) (before : σ.Earlier 1) :
    ∃ e, Post σ.H (block t) 1 e := by
  obtain ⟨u,active,issuer,lead,eq,side⟩ := pick_leader h 1
  have odd : block u%2 = 1 := side
  have after : Past σ D u 4 := by
    apply past active before issuer
    intro i k b halt test
    cases test with
    | room => omega
    | initial => omega
    | reset => omega
    | receive _ _ atK ev =>
      have no := halt.not_posted lead (by omega)
      rw [odd] at no
      exact (one_after D (sent active before) no ev halt.blocked).elim
    | finish late _ => have := (late lead).2 odd; omega
  obtain ⟨i,r,hr,sh,pass,done⟩ := after
  obtain ⟨_,_,_,store⟩ := odd_stores lead odd sh pass
  obtain ⟨e,he⟩ := done (k:=4) (j:=0)
    (y:=.acc ⟨[hand (block u)],.write (.strong .relaxed .cluster) 0⟩)
    le_rfl (by rw [ownAt,hr]; simp [store])
  exact ⟨e,u,i,0,active.launch,lead,eq,odd,⟨_,_,hr,sh,pass⟩,rfl,he⟩

theorem final_wait (h : Active D t) (before : σ.Earlier 1) (issuer : warp t = 12)
    (pend : Pending σ D t (atTake D t)) :
    ∃ i k b, Halt σ D t i k b ∧
      (lane t = 0 → (block t%2 = 0 → 8 ≤ k) ∧ (block t%2 = 1 → 6 ≤ k)) ∧
      ∃ v, σ.X.ev b = .own t (t,i) k (.acc ⟨[(S.prog.env t).meet full (slot D t (atTake D t))],
        .read .weak (.wait (.reached 33)) v⟩) := by
  obtain ⟨i,k,b,halt,test⟩ := stopped h before issuer pend
  cases test with
  | room lead even atK ev =>
    subst k
    exact (halt.room lead even ev).elim
  | initial lead even atK ev =>
    have no := halt.not_posted lead (by omega)
    rw [even] at no
    exact (zero_start D no ev halt.blocked).elim
  | reset _ _ _ ev => exact (zero_after D (reset h before) ev halt.blocked).elim
  | receive lead odd atK ev =>
    have no := halt.not_posted lead (by omega)
    rw [odd] at no
    exact (one_after D (sent h before) no ev halt.blocked).elim
  | finish late ev => exact ⟨i,k,b,halt,late,_,ev⟩

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.final_wait
