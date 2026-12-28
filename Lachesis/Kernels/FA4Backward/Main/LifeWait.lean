import Kernels.FA4Backward.Main.LifeOpen
import Kernels.FA4Backward.Main.ComputeValueBurst
import Kernels.FA4Backward.Main.PulseChecks

/-! # A receiving wait keeps the destination alive

A wait for phase i+1 has heard every seat in phase i. Use
execution precedence, so no release property of the arrival
or intervening data access is needed. -/

namespace Lachesis.Backward.Main.Life
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {e y o v w a q z : H.E} {i j k n m c d p r : Nat}
  {x : Ev Place} {l : Place}


theorem work_eq (D : Setup S) (same : block u-block u%2 = block t-block t%2) :
    work D u = work D t := by
  have half : block u/2 = block t/2 := by omega
  have eq : pairX D u = pairX D t := by simp only [pairX,Nat.mod_mul_right_div_self,half]
  rw [work,firstTile,eq]
  rfl

variable
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (rounds : ∀ t, Active D t → ∀ k, Cluster.Events H (Cluster.sites D pos) t k)
    (all : S.prog.Executes H.runs H.X) (hc : S.prog.Complete H.runs)
    (prot : (plan D H pos).Protocol Word.mode H.X)

include prot in
theorem before_wait (pay : (plan D H pos).arr (.mb c p) i k a)
    (ask : (plan D H pos).wait (.mb c p) (i+1) q) : H.X.Before a q := by
  obtain ⟨x,hx,path,_⟩ := ((prot.good H.ok q).wait ask).reached i
    (Nat.lt_succ_self _) k (prot.bounds pay)
  exact (prot.unique hx pay) ▸ path

include emb all hc in
theorem receive (h : Active D t) {f : Nat → Nat} (hp : p ∈ Pulse.offsets)
    (s : Pulse.Series D t p f m) :
    ∃ q, Pulse.Wait D H pos (.mb (block t) p) m q ∧
      ∀ e, H.X.Before e q → ∃ y, H.X.IsExit y ∧
        H.X.ctaOf y = (1,block t) ∧ H.X.BaseOrBefore e y := by
  obtain ⟨_,_,run⟩ := (emb t h).finish (Main.complete all hc h)
  obtain ⟨_,_,hr,form,_⟩ := run.lookup_action s.hit
  obtain ⟨v,rfl⟩ := form.1.1
  obtain ⟨q,hq⟩ := all.own_event (t:=t) (i:=pos t (f m)) (k:=1) (j:=0)
    (x:=.acc ⟨sharedBytes (block t) p 8,.read (.strong (pollOrder p) .cluster)
      (.wait (.parity (m%2 == 0))) (v.own 1)⟩) (by rw [ownAt,hr]; rfl)
  exact ⟨q,⟨t,p,f,_,h,hp,s,rfl,hq⟩,fun _ prior => release emb all hc h hq
    (by simp [blocks,acc?,hq,Op.blocks]) prior⟩

include emb all hc prot in
theorem pulse_done (pay : (plan D H pos).arr (.mb c p) i k a)
    (hp : p ∈ Pulse.offsets) (h : Active D t) (ct : block t = c)
    {f : Nat → Nat} (s : Pulse.Series D t p f (i+1)) :
    ∃ y, H.X.IsExit y ∧ H.X.ctaOf y = (1,c) ∧ H.X.BaseOrBefore a y := by
  subst c
  obtain ⟨q,w,done⟩ := receive emb all hc h hp s
  exact done _ (before_wait prot pay (.inr (.inl w)))

include emb all hc prot in
theorem load_done {b : Bool} {z : Load.Feed}
    (pay : (plan D H pos).arr (.mb c (z.offset (!b))) i k a)
    (h : Active D t) (ct : block t = c)
    (who : z.roleOf b t) (ok : z.Valid b (work D t) j)
    (num : Load.Feed.phase b j = i+1) :
    ∃ y, H.X.IsExit y ∧ H.X.ctaOf y = (1,c) ∧ H.X.BaseOrBefore a y := by
  subst c
  obtain ⟨_,_,run⟩ := (emb t h).finish (Main.complete all hc h)
  obtain ⟨_,_,hr,form,_⟩ := run.lookup_action (Load.Feed.poll_get h who ok)
  obtain ⟨u,rfl⟩ := form.1.1
  obtain ⟨q,hq⟩ := all.own_event (t:=t) (i:=pos t (z.pollAt b D t j)) (k:=1) (j:=0)
    (x:=.acc ⟨sharedBytes (block t) (z.offset (!b)) 8,.read (.strong .acquire (z.testScope b t))
        (.wait (.parity (Load.Feed.phase b j%2 == 0))) (u.own 1)⟩)
    (by rw [ownAt,hr]; rfl)
  have ask : Load.Wait D H pos (.mb (block t) (z.offset (!b))) (i+1) q :=
    .inl ⟨t,z,b,j,u.own 1,h,who,ok,rfl,num.symm,by rw [← num]; exact hq⟩
  exact release emb all hc h hq (by simp [blocks,acc?,hq,Op.blocks])
    (before_wait prot pay (.inl ask))

end Lachesis.Backward.Main.Life
#print axioms Lachesis.Backward.Main.Life.load_done
#print axioms Lachesis.Backward.Main.Life.pulse_done
