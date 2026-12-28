import Kernels.FA4SplitContext.CorrBarrierPlan

/-! # Initialization and atomicity of either correction phase -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Transpose
open Front Prepare Exec Exec.Ring2
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {x : Nat} {w : H.E}

private theorem facts (h : (phases H).Arr x w ∨ (phases H).Wait x w) :
    ¬H.X.IsInit w ∧ H.X.Reads w ∧ H.X.obj w ∧ H.X.fp w = [loc x] := by
  rcases h with ⟨_,_,_,_,_,_,_,ev⟩|⟨_,_,_,_,_,_,_,_,_,_,ev⟩
  all_goals
    refine ⟨not_init_own ev,?_,?_,?_⟩
    · rw [Reads,acc?,ev]; rfl
    · rw [obj,acc?,ev]; rfl
    rw [fp_own ev]; rfl

private theorem initial (R : Recordings H) (w : H.E) (ni : ¬H.X.IsInit w)
    (hit : H.X.In w (loc x)) : ∃ z, H.X.IsInit z ∧ H.X.In z (loc x) := by
  revert ni hit
  refine before_induction H.ok H.graph.finite_noninitial
    (P:=fun e => ¬H.X.IsInit e → H.X.In e (loc x) → ∃ z, H.X.IsInit z ∧ H.X.In z (loc x)) ?_ w
  intro e ih noninit mem
  have rd := (facts (R.touches noninit mem)).2.1
  obtain ⟨z,hz⟩ := H.ok.wf.rf_total _ _ rd mem
  have here := (H.ok.wf.rf_wf _ _ _ hz).2.2.1
  by_cases done : H.X.IsInit z
  · exact ⟨z,done,here⟩
  exact ih z (.single (.inr (.inr ⟨_,hz⟩))) done done here

theorem Recordings.word (R : Recordings H) (live : (phases H).Active x) :
    ∃ z, (phases H).Word H.X x z := by
  obtain ⟨w,h⟩ := live
  obtain ⟨ni,_,_,fp⟩ := facts h
  obtain ⟨z,⟨l,v,hz⟩,mem⟩ := initial R w ni (x:=x) (by rw [In,fp]; simp)
  obtain rfl : l = loc x := by simpa [In,Exec.fp,hz,eq_comm] using mem
  have init {b : Location} : H.X.In z b ↔ b=loc x := by simp [In,Exec.fp,hz]
  have one {a} (e : (phases H).Arr x a ∨ (phases H).Wait x a) : H.X.SameFp a z := by
    intro l
    rw [init,In,(facts e).2.2.2,List.mem_singleton]
  refine ⟨z,⟨_,mem⟩,by simp [Writes,hz],by simp [Reads,acc?,hz],?_,?_,
    fun _ _ _ _ _ => .inl ⟨_,_,hz⟩,fun _ e => one (.inl e),fun _ e => one (.inr e),?_⟩
  · change _ = Val.bar ⟨[],0,(0,none),0⟩
    simp only [wv,hz,H.graph.initial_value hz]
    let κ : Fin S.launches.length := ⟨1,by simp [H.launches]⟩
    exact Launches.init_word κ (l:=.bar x 1) nofun
  · intro b wr ⟨l,hit,here⟩ _
    obtain rfl := init.mp here
    by_cases ib : H.X.IsInit b
    · obtain ⟨l',_,hb⟩ := ib
      obtain rfl : l'=loc x := by simpa [In,Exec.fp,hb,eq_comm] using hit
      obtain ⟨name,inj,_,hn,_⟩ := H.graph
      have named : ∀ w v, H.X.ev w = .init (loc x) v → name w = .init (loc x) := by
        intro w v hw
        have h := hn w
        rw [hw] at h
        cases eq : name w <;>
          simp [Prog.evAt,eq,Event.mapE,Option.bind_eq_some_iff,Option.map_eq_some_iff] at h ⊢
        exact h.1
      exact .inr (.inl (inj ((named _ _ hb).trans (named _ _ hz).symm)))
    rcases R.touches ib hit with arr|⟨_,_,_,_,_,_,_,_,_,_,ev⟩
    · exact .inr (.inr arr)
    simp [Writes,acc?,ev,checkPhase,Op.writes] at wr
  intro a arr b _ _ same noninit
  have atB := R.touches noninit ((same _).mpr mem)
  exact .inr ⟨(facts (.inl arr)).2.2.1,(facts atB).2.2.1,
    fun l => (one (.inl arr) l).trans (same l).symm⟩

end Lachesis.FA4SplitContext.Corr.Fix.Transpose

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Transpose.Recordings.word
