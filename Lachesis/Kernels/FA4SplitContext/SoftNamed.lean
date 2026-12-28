import Kernels.FA4SplitContext.SoftLink
import Proofs.Kit.Protocol.Prefix

/-! # The named synchronization word of each warp pair -/

namespace Lachesis.FA4SplitContext.Soft.Link
open Front Exec Ring2
open Dispatch (Location)
variable {c : Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {x u : Nat} {g : Fin 4} {w : H.E}

def Confined (H : History c S p f a) (x u : Nat) (g : Fin 4) :=
  ∀ ⦃e⦄, ¬H.X.IsInit e → H.X.In e (row x u g) →
    (plan H x u).Arr (some g) e ∨ (plan H x u).Wait (some g) e

private theorem facts (h : (plan H x u).Arr (some g) w ∨ (plan H x u).Wait (some g) w) :
    ¬H.X.IsInit w ∧ H.X.Reads w ∧ H.X.obj w ∧ H.X.fp w = [row x u g] := by
  rcases h with ⟨_,_,_,_,_,_,_,_,_,s⟩|⟨_,_,_,_,_,_,_,_,_,_,s⟩
  all_goals
    refine ⟨not_init_own s.event,?_,?_,?_⟩
    · rw [Reads,acc?,s.event]; rfl
    · rw [obj,acc?,s.event]; rfl
    rw [fp_own s.event]; rfl

private theorem initial (R : Confined H x u g) (w : H.E) (ni : ¬H.X.IsInit w)
    (hit : H.X.In w (row x u g)) : ∃ z, H.X.IsInit z ∧ H.X.In z (row x u g) := by
  revert ni hit
  refine before_induction H.ok H.graph.finite_noninitial
    (P:=fun e => ¬H.X.IsInit e → H.X.In e (row x u g) → ∃ z, H.X.IsInit z ∧ H.X.In z (row x u g)) ?_ w
  intro e ih noninit mem
  have rd := (facts (R noninit mem)).2.1
  obtain ⟨z,hz⟩ := H.ok.wf.rf_total _ _ rd mem
  have here := (H.ok.wf.rf_wf _ _ _ hz).2.2.1
  by_cases done : H.X.IsInit z
  · exact ⟨z,done,here⟩
  exact ih z (.single (.inr (.inr ⟨_,hz⟩))) done done here

theorem Confined.word (R : Confined H x u g) (live : (plan H x u).Active (some g)) :
    ∃ z, (plan H x u).Word H.X (some g) z := by
  obtain ⟨w,h⟩ := live
  obtain ⟨ni,_,_,fp⟩ := facts h
  obtain ⟨z,⟨l,v,hz⟩,mem⟩ := initial R w ni (x:=x) (by rw [In,fp]; simp)
  obtain rfl : l = row x u g := by simpa [In,Exec.fp,hz,eq_comm] using mem
  have init {b : Location} : H.X.In z b ↔ b=row x u g := by simp [In,Exec.fp,hz]
  have one {a} (e : (plan H x u).Arr (some g) a ∨ (plan H x u).Wait (some g) a) : H.X.SameFp a z := by
    intro l
    rw [init,In,(facts e).2.2.2,List.mem_singleton]
  refine ⟨z,⟨_,mem⟩,by simp [Writes,hz],by simp [Reads,acc?,hz],?_,?_,
    fun _ _ _ _ _ => .inl ⟨_,_,hz⟩,fun _ e => one (.inl e),fun _ e => one (.inr e),?_⟩
  · change _ = Val.bar ⟨[],0,(0,none),0⟩
    simp only [wv,hz,H.graph.initial_value hz]
    let κ : Fin S.launches.length := ⟨1,by simp [H.launches]⟩
    exact Launches.init_word κ (l:=.bar x (id u g)) nofun
  · intro b wr ⟨l,hit,here⟩ _
    obtain rfl := init.mp here
    by_cases ib : H.X.IsInit b
    · obtain ⟨l',_,hb⟩ := ib
      obtain rfl : l'=row x u g := by simpa [In,Exec.fp,hb,eq_comm] using hit
      obtain ⟨name,inj,_,hn,_⟩ := H.graph
      have named : ∀ w v, H.X.ev w = .init (row x u g) v → name w = .init (row x u g) := by
        intro w v hw
        have h := hn w
        rw [hw] at h
        cases eq : name w <;>
          simp [Prog.evAt,eq,Event.mapE,Option.bind_eq_some_iff,Option.map_eq_some_iff] at h ⊢
        exact h.1
      exact .inr (.inl (inj ((named _ _ hb).trans (named _ _ hz).symm)))
    rcases R ib hit with arr|⟨_,_,_,_,_,_,_,_,_,_,s⟩
    · exact .inr (.inr arr)
    simp [Writes,acc?,s.event,check,Op.writes] at wr
  intro a arr b _ _ same noninit
  have atB := R noninit ((same _).mpr mem)
  exact .inr ⟨(facts (.inl arr)).2.2.1,(facts atB).2.2.1,
    fun l => (one (.inl arr) l).trans (same l).symm⟩

end Lachesis.FA4SplitContext.Soft.Link

#print axioms Lachesis.FA4SplitContext.Soft.Link.Confined.word
