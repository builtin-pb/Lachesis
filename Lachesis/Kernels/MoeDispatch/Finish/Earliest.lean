import Kernels.MoeDispatch.Finish.Order
import Kernels.MoeDispatch.Combine.Posted

/-! # Minimal pending dispatch site

Each participant in the earliest pending site has already posted its
arrival. Threads with later waits are past the site, and the offer
stage is done even in lanes waiting at this very site. -/

namespace Lachesis.Dispatch.Stall
open Front Exec Send

variable {S : Launches} {C : Calls} {σ : Stall S C} {D : σ.H.Sends}
    {n d f i k : Nat} {t : S.Thread} {b : σ.E} {x : Ev Location}

def Paused (σ : Stall S C) (D : σ.H.Sends) (n d : Nat) : Prop :=
  ∃ (t : S.Thread) (hk : t.1.val/8%6 = 1), ∃ b i k x, t.1.val/8 = n ∧ σ.Waiting t b ∧
    σ.X.ev b = .own t (t,i) k x ∧ i < (D.path t).cut ∧ (D.plan t hk).Pause d i k

structure Earliest (σ : Stall S C) (D : σ.H.Sends) (n d : Nat) : Prop extends σ.Round n where
  low : ∀ f, σ.Paused D n f → d ≤ f

theorem dispatch_stop (D : σ.H.Sends) (hk : t.1.val/8%6 = 1) (w : σ.Waiting t b) :
    ∃ f i k x, σ.X.ev b = .own t (t,i) k x ∧ i < (D.path t).cut ∧
      (D.plan t hk).Pause f i k := by
  obtain ⟨u,q,k,x,ev⟩ := blocks_thread w.1.2.1
  have same : u = t := by simpa [thOf,ev] using w.2
  subst u
  obtain ⟨_,_,_,hn,_⟩ := σ.hx.upTo
  obtain ⟨i,_,rfl,_⟩ := Prog.own_name hn ev
  have cut := σ.wait_seen (D.path t) checks_none (D.aligned t hk) w.1 ev
  obtain ⟨j,hj⟩ := σ.wait_own (D.path t) checks_none (D.aligned t hk) w.1 ev
  obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hj
  have bl : Plan.Blocks ((D.path t).recd i) k := by
    have block := w.1.2.1
    cases x with
    | acc a =>
      simp only [blocks,acc?,ev,Option.any_some] at block
      refine ⟨st,hs,a,List.mem_of_getElem? hx,?_⟩
      cases h : a.op with
      | read _ u _ => rw [h] at block; cases u <;> exact block
      | rmw _ _ use _ =>
        rw [h] at block
        cases use with
        | none => exact block
        | some u => cases u <;> exact block
      | _ => rw [h] at block; exact block
    | _ => simp [blocks,acc?,ev] at block
  let p := D.plan t hk
  have at_ := (p.walk.path.at_step (Nat.zero_le _) (cut.trans_le ((D.path t).upper p.walk))).2
  obtain ⟨f,wait⟩ := p.pause bl (at_.resolve_left (by intro eq; rw [eq] at hs; simp at hs))
  exact ⟨f,i,k,x,ev,cut,wait⟩

theorem Round.first_dispatch (ρ : σ.Round n) (D : σ.H.Sends) (phase : n%6 = 1) :
    ∃ d, σ.Paused D n d ∧ σ.Earliest D n d := by
  classical
  have some : ∃ f, σ.Paused D n f := by
    obtain ⟨t,ht,b,w⟩ := ρ.pending
    have hk : t.1.val/8%6 = 1 := by rw [ht,phase]
    obtain ⟨f,i,k,x,ev,cut,wait⟩ := dispatch_stop D hk w
    exact ⟨f,t,hk,b,i,k,x,ht,w,ev,cut,wait⟩
  exact ⟨_,Nat.find_spec some,ρ,fun _ h => Nat.find_min' some h⟩

namespace Earliest

variable (a : σ.Earliest D n d) {hk : t.1.val/8%6 = 1}
include a

theorem member (here : t.1.val/8 = n) (w : σ.Waiting t b) (hk : t.1.val/8%6 = 1) :
    ∃ f i k x, σ.X.ev b = .own t (t,i) k x ∧ i < (D.path t).cut ∧
      (D.plan t hk).Pause f i k ∧ d ≤ f := by
  obtain ⟨f,i,k,x,ev,cut,wait⟩ := dispatch_stop D hk w
  exact ⟨f,i,k,x,ev,cut,wait,a.low f ⟨t,hk,b,i,k,x,here,w,ev,cut,wait⟩⟩

theorem posted (here : t.1.val/8 = n) (stage : (D.plan t hk).Pause d i k) :
    i < (D.path t).cut ∧ σ.H.Posted t i (k-1) := by
  rcases a.peers t here with ⟨q,l,e,he⟩|⟨b,w⟩
  · obtain ⟨j,rfl,_⟩ := σ.H.exit_pos he
    have seen := (D.aligned t hk).seen he
    have last := D.after_exit (hk:=hk) he
    have lt := stage.before_exit
    exact ⟨by omega,fun {_ _} h => (σ.H.exit_last he).1 h⟩
  obtain ⟨f,j,l,x,ev,cut,st,ge⟩ := a.member here w hk
  have lt := stage.earlier st ge
  have := stage.positive
  exact ⟨by omega,σ.before w.1 ev (by omega)⟩

end Earliest
end Lachesis.Dispatch.Stall
#print axioms Lachesis.Dispatch.Stall.Earliest.posted
