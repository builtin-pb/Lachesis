import Kernels.AllReduce.Meet.Held
import Kernels.AllReduce.Slot.Stall
import Kernels.AllReduce.Buffers

/-! # Where a norm can still wait before the grid dependency

The preceding pushes have exited. A sum poll therefore cannot be blocked. Every remaining wait here is at one of the twelve ordered positions. -/

namespace Lachesis.AllReduce.Stall
open Front Exec

variable {S : Launches} {C : Calls} (σ : Stall S C)
    (P : ∀ t, σ.H.Prefix t) (K : History.PushPlans P) (N : History.NormPlans P)
    {t : S.Thread} {e : σ.E} {i j k m : Nat} {x : Ev Location}

include K N

private theorem wait_position (ht : 8 ≤ t.1.val%16)
    (hi : i < Norm.gridAt t.2.2.val (N t ht).saveAt) {v : Val}
    (wait : σ.X.WaitsAt σ.D e)
    (ev : σ.X.ev e = .own t (t,i) 1 (.acc ⟨[(S.prog.env t).meet full m],.read .weak (.wait (.reached 32)) v⟩)) :
    m < 12 ∧ i = (N t ht).pos m := by
  have seen := σ.wait_seen (P t) wait ev
  rw [History.meet] at ev
  have hit : Record.Has ((P t).recd i) 1 _ := σ.wait_own (P t) wait ev
  obtain ⟨s,hs,ha⟩ := hit.mem
  obtain ⟨_,n,x,y,st⟩ := Meet.stages_of_hit K N seen
    (o:=some t.1.val) (c:=t.2.1.val) (w:=t.2.2.val/32) (m:=m)
    (.inl ⟨s,hs,_,ha,List.mem_singleton_self _⟩)
  obtain ⟨eq,_⟩ := st.at_word hit (List.mem_singleton_self _)
  obtain rfl : n = m := by simp [History.meet] at eq; exact eq.symm
  obtain ⟨_,_,l,loc,val⟩ := Meet.plans K N t i ((P t).running _ seen) seen.le _ _ _ st.at_offer
  obtain rfl : l = n := by simp [History.meet] at loc; exact loc.symm
  have hm := val.1
  obtain ⟨_,_,other⟩ := (N t ht).meeting hm
  refine ⟨hm,Meet.once (fun d h => ?_) st other hi ((N t ht).before hm)⟩
  exact ((N t ht).front.path.at_step (Nat.zero_le d) h).1

def Stage (t : S.Thread) (m k : Nat) (x : Ev Location) : Prop :=
  (k = 1 ∧ ∃ v, x = .acc ⟨[(S.prog.env t).meet full m],.read .weak (.wait (.reached 32)) v⟩) ∨
  k = 3 ∧ (m=0 ∨ m=6)

theorem pending (round : σ.Round (2*j+1)) (ht : 8 ≤ t.1.val%16) (hk : t.1.val/8 = 2*j+1)
    (wait : σ.X.WaitsAt σ.D e) (ev : σ.X.ev e = .own t (t,i) k x)
    (hi : i < Norm.gridAt t.2.2.val (N t ht).saveAt) :
    ∃ m, m < 12 ∧ i = (N t ht).pos m ∧ Stage (S:=S) t m k x := by
  rcases σ.norm_wait P N ht wait ev hi with poll|⟨m,v,rfl,rfl⟩|⟨d,eq,rfl⟩
  · let aligned := fun t => σ.aligned (P t)
    exact (round.no_norm_poll (History.buffers P aligned K N) hk ht (N t ht)
      (History.Control.of_plans_norm_first P aligned K N _ ht).symm wait ev poll).elim
  · obtain ⟨hm,eq⟩ := σ.wait_position P K N ht hi wait ev
    exact ⟨m,hm,eq,.inl ⟨rfl,v,rfl⟩⟩
  · cases d
    · exact ⟨0,by decide,eq,.inr ⟨rfl,.inl rfl⟩⟩
    · exact ⟨6,by decide,eq,.inr ⟨rfl,.inr rfl⟩⟩

end Lachesis.AllReduce.Stall
