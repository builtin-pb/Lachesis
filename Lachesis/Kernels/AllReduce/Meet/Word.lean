import Kernels.AllReduce.Meet.Stages
import Kernels.AllReduce.Bar.Poll
import Kernels.AllReduce.Bar.Access
import Proofs.Kit.Warp.Valid

/-! # The events on one meeting counter

A warp counter is private to a launch, CTA, warp, mask and ordinal. Only the first two stages of a barrier or shuffle can access it. -/

namespace Lachesis.AllReduce
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
  {i m w c k x : Nat} {y : Told} {o : Option Nat} {a : Ev Location}
  {P : ∀ t, H.Prefix t} {e : H.E}

namespace Meet

theorem Stages.at_word {rc : Record} {d μ n : Nat} (s : Stages (S:=S) t m x y rc)
    (h : rc.Has k a) (hl : (o,Loc.meet c d μ n) ∈ a.fp) :
    (o,Loc.meet c d μ n) = (S.prog.env t).meet full m ∧
    ((k = 0 ∧ a = .meet ((S.prog.env t).meet full m) ⟨site (t.2.2.val/32) m,x⟩ y.ins) ∨
     (k = 0 ∧ a = .acc ⟨[(S.prog.env t).meet full m],.rmw .weak .rendezvousArrive none (y.own 0)⟩) ∨
     (k = 1 ∧ a = .acc ⟨[(S.prog.env t).meet full m],.read .weak (.wait (.reached 32)) (y.own 1)⟩)) := by
  obtain ⟨z,rfl,hz⟩ := s
  obtain ⟨j,h⟩ := h
  rcases k with _|_|k
  · rcases j with _|_|j
    · obtain rfl := (Option.some.inj h).symm
      exact ⟨List.mem_singleton.mp hl,.inl ⟨rfl,rfl⟩⟩
    · obtain rfl := (Option.some.inj h).symm
      exact ⟨List.mem_singleton.mp hl,.inr (.inl ⟨rfl,rfl⟩)⟩
    · contradiction
  · cases j with
    | zero =>
      obtain rfl := (Option.some.inj h).symm
      exact ⟨List.mem_singleton.mp hl,.inr (.inr ⟨rfl,rfl⟩)⟩
    | succ => contradiction
  · change (z[k]?).bind (·[j]?) = some a at h
    obtain ⟨st,hst,ha⟩ := Option.bind_eq_some_iff.mp h
    rcases hz st (List.mem_of_getElem? hst) a (List.mem_of_getElem? ha) with rfl|⟨v,d,rfl,hv⟩
    · contradiction
    · simp [Ev.fp,hv,History.bar] at hl

theorem stages_of_hit (K : History.PushPlans P) (N : History.NormPlans P)
    (hi : i < (P t).cut) (hit : touches ((P t).recd i) (o,.meet c w full m)) :
    8 ≤ t.1.val%16 ∧ ∃ n x y, Stages (S:=S) t n x y ((P t).recd i) := by
  have off (h : other ((P t).recd i)) : False := Bool.false_ne_true (other_cell h hit)
  have poll (q : Poll.Quiet ((P t).recd i)) : False := by
    rcases hit with ⟨st,hs,u,ha,hl⟩|⟨us,hs,_⟩
    · exact ((P t).quiet_data hi q hs ha hl).not_meet
    · rw [q.1] at hs; contradiction
  rcases lt_or_ge (t.1.val%16) 8 with hp|hn
  · exact ((push (K t hp) (hi.trans_le ((P t).upper (K t hp).walk))).elim off poll).elim
  refine ⟨hn,?_⟩
  let n := N t hn
  cases classify n rfl (hi.trans_le ((P t).upper (n.front.join n.back))) with
  | plain h => exact (off h).elim
  | poll h => exact (poll (n.result.quiet _ _ h)).elim
  | count _ eq | sync _ eq => rw [eq]; exact ⟨_,_,_,barrier⟩
  | store _ _ eq => rw [eq] at hit; simp [Norm.subtotal,writeVec,sharedVec,sharedBytes,touches] at hit
  | fetch _ _ eq => rw [eq] at hit; simp [Norm.fetched,readVec,sharedVec,sharedBytes,touches] at hit
  | slide h =>
    obtain ⟨_,_,_,_,-,-,-,eq⟩ := h
    rw [eq]; exact ⟨_,_,_,exchange⟩

end Meet

namespace History

variable (P : ∀ t, H.Prefix t) (aligned : ∀ t, (P t).Aligned) (K : PushPlans P) (N : NormPlans P)
include aligned K N

theorem meet_mem (hl : H.X.In e (o,.meet c w full m)) (hi : ¬H.X.IsInit e) (mem : H.X.IsMemOp e) :
    ∃ t : S.Thread, ∃ i x y, 8 ≤ t.1.val%16 ∧
      Meet.Stages (S:=S) t m x y ((P t).recd i) ∧
      (o,Loc.meet c w full m) = (S.prog.env t).meet full m ∧
      (H.X.ev e = .own t (t,i) 0 (.acc ⟨[(o,.meet c w full m)],.rmw .weak .rendezvousArrive none (y.own 0)⟩) ∨
       H.X.ev e = .own t (t,i) 1 (.acc ⟨[(o,.meet c w full m)],.read .weak (.wait (.reached 32)) (y.own 1)⟩)) := by
  obtain ⟨t,i,lt,hit,src⟩ := access_at P aligned hl hi mem
  obtain ⟨hn,n,x,y,st⟩ := Meet.stages_of_hit K N lt hit
  rcases src with ⟨k,a,ev,raw⟩|unit
  · obtain ⟨eq,h⟩ := st.at_word ((P t).own (aligned t) ev) raw
    obtain rfl : n = m := by simp [meet] at eq; tauto
    refine ⟨t,i,x,y,hn,st,eq,?_⟩
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp [IsMemOp,Exec.Reads,Writes,acc?,ev] at mem
    · exact .inl (by rwa [eq])
    · exact .inr (by rwa [eq])
  · obtain ⟨_,he,_⟩ := st
    exact (unit (by rw [he])).elim

end History
end Lachesis.AllReduce
