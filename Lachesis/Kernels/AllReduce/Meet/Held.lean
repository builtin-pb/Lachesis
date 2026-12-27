import Kernels.AllReduce.Meet.Positions
import Kernels.AllReduce.Meet.Answer
import Kernels.AllReduce.Bar.Wait

/-! # A warp at a specified meeting

For each thread held at this meeting or farther, the counter increment belongs to the admitted part of the execution. -/

namespace Lachesis.AllReduce.Stall
open Front Exec

variable {S : Launches} {C : Calls} (σ : Stall S C)
    (P : ∀ t, σ.H.Prefix t) (K : History.PushPlans P) (N : History.NormPlans P)
    {t : S.Thread} {e : σ.E} {i j k m : Nat} {x : Ev Location}

def Reached (j m : Nat) : Prop :=
  ∀ (u : S.Thread) (hu : 8 ≤ u.1.val%16), u.1.val/8 = 2*j+1 →
    ∀ b p k x, σ.X.WaitsAt σ.D b → σ.X.ev b = .own u (u,p) k x →
    (N u hu).pos m < p ∨ (N u hu).pos m = p ∧ 0 < k

def Passed (j m : Nat) : Prop :=
  ∀ (u : S.Thread) (hu : 8 ≤ u.1.val%16), u.1.val/8 = 2*j+1 →
    ∀ b p k x, σ.X.WaitsAt σ.D b → σ.X.ev b = .own u (u,p) k x → (N u hu).pos m < p

private theorem arrived (round : σ.Round (2*j+1)) (hm : m < 12) (reach : σ.Reached P N j m)
    (ht : 8 ≤ t.1.val%16) (hk : t.1.val/8 = 2*j+1) :
    ∃ a, σ.G.Arrival ((S.prog.env t).meet full m) a ∧ σ.H.laneOf a = (S.prog.env t).lane := by
  let n := N t ht
  obtain ⟨v,y,st⟩ := n.meeting hm
  have done : ∃ a, σ.G.ev a = .own t (t,n.pos m) 0
      (.acc ⟨[(S.prog.env t).meet full m],.rmw .weak .rendezvousArrive none (y.own 0)⟩) := by
    rcases round.peers t hk with ⟨_,_,a,ea⟩|⟨b,w,th⟩
    · obtain ⟨p,rfl,_⟩ := σ.H.exit_pos ea
      have lt : n.pos m < p := by
        by_contra! le
        have hit : Record.Has ((P t).recd p) _ .exit := (P t).own (σ.aligned _) ea
        obtain ⟨st,hs,h⟩ := hit.mem
        exact (History.NormPlans.checked (all:=false) N ht
          (lt_of_le_of_lt le (n.before hm)) (by simp)).1 st hs h
      exact (P t).earlier (σ.aligned _) ea rfl st.arrival (.inl lt)
    · obtain ⟨u,q,k,z,ev⟩ := blocks_thread w.2.1
      obtain rfl : t = u := by simpa [thOf,ev] using th.symm
      obtain ⟨_,_,_,valid,_⟩ := σ.hx.upTo
      obtain ⟨p,_,rfl,_⟩ := Prog.own_name valid ev
      have lt : n.pos m < p ∨ n.pos m = p ∧ 0 < k := reach t ht hk _ _ _ _ w ev
      have seen := σ.wait_seen (P t) w ev
      have in_path : n.pos m < (P t).cut := by omega
      obtain ⟨_,act⟩ := (P t).event in_path rfl st.arrival
      exact σ.before_wait w ev lt act
  obtain ⟨a,h⟩ := done
  exact ⟨_,⟨_,_,_,_,_,h⟩,History.laneOf_own (H:=σ.H) h⟩

include K in
theorem no_meet (round : σ.Round (2*j+1)) (hm : m < 12) (reach : σ.Reached P N j m)
    (ht : 8 ≤ t.1.val%16) (hk : t.1.val/8 = 2*j+1)
    {v : Val} (wait : σ.X.WaitsAt σ.D e)
    (ev : σ.X.ev e = .own t (t,i) 1 (.acc ⟨[(S.prog.env t).meet full m],.read .weak (.wait (.reached 32)) v⟩)) :
    False := by
  have bl := round.blocked t hk e ⟨wait,by simp [thOf,ev]⟩
  rw [History.meet] at ev
  refine σ.meet_answer (History.counted P (fun t => σ.aligned (P t)) K N _ _ _ m) ?_ ev bl
  intro z
  have w := (σ.H.norm_dims t ht).2
  have len : S.launches[t.1].ℓ.nthreads = 896 := by
    rw [KLaunch.nthreads,(σ.H.contract.norming t.1 ht).2.2.2.1]; rfl
  let u : S.Thread := ⟨t.1,t.2.1,⟨32*(t.2.2.val/32)+z.val,by omega⟩⟩
  have loc : (S.prog.env u).meet full m = (some t.1.val,.meet t.2.1.val (t.2.2.val/32) full m) := by
    simp only [History.meet,u]
    congr 2
    omega
  have lane : (S.prog.env u).lane = z := by
    ext
    simp only [Env.lane,History.env_tid,u]
    omega
  rw [← loc,← lane]
  exact σ.arrived P N round hm reach (t:=u) ht hk

end Lachesis.AllReduce.Stall
