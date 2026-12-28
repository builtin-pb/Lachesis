import Kernels.FA4Backward.Post.SafeAnswer
import Kernels.FA4Backward.Post.SafeMeet
import Kernels.FA4Backward.Pre.SafeWait

/-! # Distinguishing the two waits of a CTA barrier

A warp wait implies a posted lane increment. A CTA wait implies that
increment and the successful CTA arrival. The phase observed there
is zero, even for a record at the very end of a stalled prefix. -/

namespace Lachesis.Backward.Post
open Front Exec Setup Script
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {S : Launches} {D : Setup S} {x : Grad} {t : S.Thread} {a : Act}
    {H : History S} {σ : Stall S} {b : σ.E} {r : Record} {y : Ev Place}
    {i j k m n pc : Nat} {u : Told} {bid : BarId}

theorem Shape.split (shape : Shape D x t a m r) (mem : y ∈ r.own.flatten) :
    Direct y ∨ a = .sync ∧ meeting x t m r := by
  cases a <;> simp only [Shape] at shape
  case start | exit | fence =>
    subst r
    simp [Entry.start,exitRecord,fence] at mem
    subst y
    exact .inl (by intro a; nofun)
  case load | reload =>
    obtain ⟨_,_,rfl⟩ := shape
    exact .inl (Direct.read mem)
  case spill =>
    obtain ⟨_,_,rfl⟩ := shape
    exact .inl (Direct.write mem)
  case store =>
    obtain ⟨_,_,_,rfl⟩ := shape
    exact .inl (Direct.write mem)
  case sync => exact .inr ⟨rfl,shape⟩

abbrev syncAt (t : S.Thread) (x : Grad) (m : Nat) (u : Told) :=
  barRecord t m (barSpec x m).1 (barSpec x m).2.1 (barSpec x m).2.2 u

variable {runs : S.Thread → List Record}

private theorem warp_inc (hr : (runs t)[i]? = some (syncAt t x m u))
    (yes : BarReply (syncAt (S:=S) t x m u)) :
    ownAt runs t i 0 1 = some (.acc ⟨[(S.prog.env t).meet full m],
      .rmw .weak .rendezvousArrive none (u.own 0)⟩) := by
  rw [ownAt,hr,syncAt,bar_events yes]; rfl

private theorem cta_inc (h : Active D x t) (slot : m = 1 ∨ x = .q ∧ m = 2)
    (hr : (runs t)[i]? = some (syncAt t x m u))
    (yes : BarReply (syncAt (S:=S) t x m u)) :
    ownAt runs t i 2 0 = some (.acc ⟨[ctaWord t x m],
      .rmw (.strong (.relaxed,.release) .cta)
        (.bar ((barSpec x m).2.2,none) 0 128 1) none (u.own 2)⟩) := by
  obtain ⟨size,_,wt⟩ := post_counts h.post_block
  rw [ownAt,hr,syncAt,bar_events yes,size,wt,bar_slot]
  rcases slot with rfl|⟨rfl,rfl⟩
  · cases x <;> rfl
  rfl

def Passed (H : History S) (x : Grad) (t : S.Thread) (m : Nat) :=
  H.Arrived t m ∧ (m ≠ 0 → Posted H x t m)

theorem Active.passed (h : Active D x t) (reached : H.Crossed t (plan D x t) m) :
    Passed H x t m := by
  obtain ⟨i,r,a,hr,cov,one,shape,pass⟩ := reached
  cases a <;> try cases one
  change meeting x t m r at shape
  change (if m = 0 then Broadcast r else BarReply r) at pass
  unfold meeting at shape
  split at shape <;> rename_i he
  · obtain ⟨v,rfl⟩ := shape
    rw [ite_eq_left he] at pass
    exact ⟨History.arrived_shuffle hr cov pass.shfl,fun no => (no he).elim⟩
  obtain ⟨slot,v,rfl⟩ := shape
  rw [ite_eq_right he] at pass
  obtain ⟨a,ha⟩ := cov (warp_inc (x:=x) hr pass)
  obtain ⟨q,hq⟩ := cov (cta_inc h slot hr pass)
  exact ⟨⟨a,_,_,_,_,ha⟩,fun _ => ⟨q,_,_,_,hq⟩⟩

private theorem replied (wait : σ.Waiting t b)
    (ev : σ.X.ev b = .own t (t,i) k y)
    (hy : ((barRecord (S:=S) t m pc bid n u).own[k]?).bind (·[j]?) = some y) :
    BarReply (barRecord (S:=S) t m pc bid n u) := by
  apply bar_pass.mp
  have mem := Script.member hy
  unfold barRecord at mem ⊢
  dsimp only at mem ⊢
  split
  · simp [StepOut.fails,syncEvs,meetEv,barEvs]
  split at mem
  · contradiction
  have bad := wait.1.2.1
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.cons_append,
    List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl <;> simp [blocks,acc?,ev,meetEv] at bad

def Waiting (σ : Stall S) (x : Grad) (t : S.Thread) (m : Nat) :=
  σ.WarpWait t m ∨ σ.H.Arrived t m ∧ CtaWait σ x t m


theorem bar_wait (h : Active D x t) (wait : σ.Waiting t b)
    (blocked : σ.X.Blocked σ.D σ.G b) (slot : m = 1 ∨ x = .q ∧ m = 2)
    (ev : σ.X.ev b = .own t (t,i) k y)
    (hr : (σ.runs t)[i]? = some (syncAt t x m u))
    (hy : ((syncAt (S:=S) t x m u).own[k]?).bind (·[j]?) = some y) :
    Waiting σ x t m := by
  have yes := replied wait ev hy
  have bad := wait.1.2.1
  have lane := warp_inc hr yes
  rcases k with _|_|_|_|k <;> rcases j with _|_|j <;>
    simp [syncAt,bar_events yes,syncEvs,meetEv,barEvs] at hy
  all_goals subst y
  all_goals try (simp [blocks,acc?,ev,Op.blocks] at bad; done)
  · obtain ⟨a,ha⟩ := σ.before_wait wait.1 ev (.inr ⟨rfl,by decide⟩) lane
    exact .inl ⟨⟨a,_,_,_,_,ha⟩,b,i,_,blocked,ev⟩
  obtain ⟨a,ha⟩ := σ.before_wait wait.1 ev (.inr ⟨rfl,by decide⟩) lane
  have cta := cta_inc h slot hr yes
  obtain ⟨z,hz⟩ := σ.before_wait wait.1 ev (.inr ⟨rfl,by decide⟩) cta
  have arr : σ.H.X.Arrives (ctaWord t x m) (barSpec x m).2.2 128 1 t z := ⟨_,_,_,hz⟩
  have phase := (h.word σ.sound slot).phase σ.H.ok arr
  change (σ.G.rv z).phase = 0 at phase
  simp [rv,acc?,hz,Op.rv?] at phase
  rw [phase,bar_slot] at ev
  exact .inr ⟨⟨a,_,_,_,_,ha⟩,slot,⟨z,arr⟩,b,i,_,blocked,ev⟩

end Lachesis.Backward.Post
#print axioms Lachesis.Backward.Post.bar_wait
