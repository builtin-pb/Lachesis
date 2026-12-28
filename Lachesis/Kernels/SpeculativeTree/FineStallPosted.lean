import Kernels.SpeculativeTree.Stall
import Kernels.SpeculativeTree.ChunkPath
import Kernels.MoeDispatch.Meeting

/-! # An issued stage and a pending wait

An earlier stage of the waiting thread is done. A pending access to
a single word can use any coherence-last write among the done events. -/

namespace Lachesis.SpeculativeTree
open Front Exec
open Dispatch (barrier ballot rendezvous)

variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread} {i k m pc : Nat}

namespace History

def Posted (H : History S programs n calls) (t : S.Thread) (i k : Nat) : Prop :=
  ∀ {j x}, ownAt H.runs t i k j = some x → ∃ e, H.X.ev e = .own t (t,i) k x

theorem Posted.cta {H : History S programs n calls} {v : Told} (post : H.Posted t i 2)
    (rec : (H.runs t)[i]? = some (barrier (S:=S) t m pc v)) :
    ∃ a, H.X.Arrives ((S.prog.env t).bar 0) 0 (S.prog.env t).ctaSize
      (weight (S.prog.env t)) t a ∧ H.barOrdinal a = H.barIndex t i ∧ H.X.rv a = v.own 2 := by
  obtain ⟨a,ev⟩ := post (j:=0) (x:=.acc ⟨[(S.prog.env t).bar 0],
    .rmw (.strong (.relaxed,.release) .cta) (.bar (0,none) 0 (S.prog.env t).ctaSize
      (weight (S.prog.env t))) none (v.own 2)⟩) (by rw [ownAt,rec]; rfl)
  exact ⟨a,⟨_,_,_,ev⟩,by rw [barOrdinal,ev],by rw [rv,acc?,ev]; rfl⟩

end History

namespace Stall
variable (σ : Stall S n calls) {b : σ.E}

theorem before (wait : σ.X.WaitsAt σ.D b) {x j l} (ev : σ.X.ev b = .own t (t,i) k x)
    (lt : j < i ∨ j = i ∧ l < k) : σ.H.Posted t j l :=
  fun {_ _} h => σ.before_wait wait ev lt h

theorem last_done {l : Location} {A : Finset σ.H.E}
    (hw : ∀ a, σ.H.X.Writes a → σ.H.X.In a l → σ.H.X.IsInit a ∨ a ∈ A)
    (ha : ∀ a ∈ A, σ.H.X.Writes a ∧ σ.H.X.In a l) :
    ∃ w, σ.H.X.Writes w ∧ σ.H.X.In w l ∧
      ∀ f, σ.H.X.Writes f → σ.H.X.In f l → ¬σ.H.X.co w f := by
  classical
  obtain ⟨name,_,hc,hn,_⟩ := σ.hx
  obtain ⟨z,he⟩ := hc (.init l) (by simp [Prog.evAt])
  have hz : σ.X.ev z = .init l (S.prog.init l) := by
    have h := hn z
    rw [he] at h
    cases hg : σ.X.ev z <;> simp [Prog.evAt,hg,Event.mapE] at h ⊢
    exact ⟨h.1.symm,h.2.symm⟩
  have ni : σ.X.IsInit z := ⟨_,_,hz⟩
  let w := (⟨z,σ.hang.1 z ni⟩ : σ.H.E)
  exact last_write σ.ok hw ha ((σ.hp.IsInit w).2 ni)
    ((σ.hp.In w l).2 (by simp [w,In,fp,hz]))

theorem answer {l : Location}
    [_lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone l]
    (blocked : σ.X.Blocked σ.D σ.G b) {w : σ.H.E}
    (hw : σ.H.X.Writes w) (hl : σ.H.X.In w l)
    (last : ∀ f, σ.H.X.Writes f → σ.H.X.In f l → ¬σ.H.X.co w f)
    {v : Val} (obj : v.obj = true) (val : σ.H.X.wv w = v)
    (one : ∀ l', σ.X.In b l' ↔ l' = l)
    (ans : ((σ.X.acc? b).map fun a => (a.2.withVal v).answers) = some true) :
    False := by
  have solved : σ.X.AnswersLast σ.G b := by
    refine ⟨v,obj,⟨w,l,(one l).mpr rfl,hw,hl,last⟩,?_,ans⟩
    intro f l' h wf lf last'
    have eq : l' = l := (one l').mp h
    subst l'
    by_cases eq : f = w
    · rw [eq]; exact val
    rcases σ.ok.wf.co_total f w wf hw ⟨l,lf,hl⟩ eq with co|co
    · exact (last' w hw hl co).elim
    · exact (last f wf lf co).elim
  exact solved.not_blocked blocked

end Stall
end Lachesis.SpeculativeTree
#print axioms Lachesis.SpeculativeTree.Stall.answer
