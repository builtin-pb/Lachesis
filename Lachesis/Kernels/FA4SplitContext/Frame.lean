import Kernels.MegaMoeEightGpus.OrderCause
import Kernels.FA4SplitContext.History
import Kernels.DeepSeekRouter.Boundary

/-! # Ordinary events in a whole execution and at a stall

The cut is before a blocking event, so it cannot split a vector of
nonblocking operations. At a stall no refused meeting has even begun.
As in Router, these two observations suffice for the same local proofs
to apply in both cases. -/

namespace Lachesis.FA4SplitContext
open Front Exec AllReduce
variable {c : Call} {S : Launches} {a b d : Launched}

namespace History
def Together (H : History c S a b d) : Prop :=
  ∀ ⦃e t i k y⦄, H.X.ev e = .own t (t,i) k y → ∀ ⦃j z⦄, Router.Witnessed z →
    ownAt H.runs t i k j = some z → ∃ f, H.X.ev f = .own t (t,i) k z

theorem together_of_present {H : History c S a b d} (all : ∀ t, H.Present t) : H.Together :=
  fun _ t _ _ _ _ _ _ _ h => all t h

theorem together_done {runs} {E : Type} {G : Exec _ E} {D : E → Prop} {R : Nat × Nat → Prop}
    {X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) {e // D e}}
    (hc : Host c a b d) (hl : S.launches = [a,b,d]) (hd : programs = [a.d,b.d,d.d])
    (ha : S.Admits (programs)) (hi : S.prog.Runs runs)
    (he : S.prog.Executes runs G) (hang : G.HangAt D R) (hp : G.RestrictsTo D X)
    (hx : X.Admitted) : (done hc hl hd ha hi he hang hp hx).Together := by
  intro e t i k y hy j z hw hz
  change X.ev e = _ at hy
  have ey := hp.own_iff.mp hy
  obtain ⟨f,ef⟩ := he.own_event hz
  have held := hang.2.1.1.1 e.val ⟨_,_,_,_,ey⟩ e.property
  simp only [cluOf,ctaOf,thOf,ey] at held
  have prior (w) (po : G.po w f) : G.po w e.val := by
    obtain ⟨u,r,q,n,m,x,y',hw,hf,h⟩ := po
    cases ef.symm.trans hf
    exact ⟨_,_,_,_,_,_,_,hw,ey,h⟩
  suffices D f from ⟨⟨f,this⟩,hp.own_iff.mpr ef⟩
  by_contra bad
  have miss := (hang.2.1.2 f ⟨_,_,_,_,ef⟩).mp bad
  have bef := hang.before (fun _ _ _ => he.upTo.po_trans)
  rcases miss with ⟨_,w,wait,rfl|po⟩ | ⟨u,thu,other⟩
  · have hb := wait.2.1
    unfold Router.Witnessed at hw
    split at hw <;> simp_all only [blocks,acc?,Op.mapR,Op.blocks,Option.any_some,Option.any_none,
      Bool.false_eq_true]
  · exact wait.1 (bef _ _ e.property (prior w po))
  · simp only [thOf,ef,Option.some.injEq] at thu
    subst u
    rcases other with ⟨_,w,t',wf,ne,rfl|po⟩|⟨no,_⟩
    · unfold Router.Witnessed at hw
      split at hw <;> simp_all only [WaitsFor,IsStart,Event.own.injEq] <;> grind
    · exact (hang.2.1.2 e.val ⟨_,_,_,_,ey⟩ |>.mpr
        (.inr ⟨_,by simp [thOf,ey],.inl ⟨held,w,t',wf,ne,.inr (prior w po)⟩⟩) ) e.property
    · exact no held

end History

structure Frame (H : History c S a b d) : Prop where
  together : H.Together
  mode : (∀ t, H.Present t) ∨ ∀ {t : S.Thread} {i} l x ins,
    (H.runs t)[i]? = some (refused l x ins) →
      ¬∃ e, H.X.ev e = .own t (t,i) 0 (.meet l x ins)

theorem Frame.whole {H : History c S a b d} (h : ∀ t, H.Present t) : Frame H :=
  ⟨History.together_of_present h,.inl h⟩

structure Stall (gate : Call) (S : Launches) (a b d : Launched) where
  hc : Host gate a b d
  hl : S.launches = [a,b,d]
  hd : programs = [a.d,b.d,d.d]
  ha : S.Admits (programs)
  runs : S.Thread → List (StepOut (Option Nat × Loc))
  E : Type
  X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E
  D : E → Prop
  R : Nat × Nat → Prop
  G : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) {e // D e}
  hi : S.prog.Runs runs
  hx : S.prog.Executes runs X
  hang : X.HangAt D R
  hp : X.RestrictsTo D G
  ok : G.Admitted
  clean : ¬G.Failed
  blocked : ∀ b, X.WaitsAt D b → R (X.cluOf b) → X.Blocked D G b
  stop : ∀ t, ∃ z, Run (S.prog.env t) (S.prog.env t).start (runs t) z ∧
    ((∀ e, X.thOf e = some t → D e) → ∀ r y, ¬Valid (S.prog.env t) z r y)

namespace Stall
variable {gate : Call} {S : Launches} {A B C : Launched} (σ : Stall gate S A B C)

def H : History gate S A B C := History.done σ.hc σ.hl σ.hd σ.ha σ.hi σ.hx σ.hang σ.hp σ.ok

def Done (t : S.Thread) : Prop := ∀ e, σ.X.thOf e = some t → σ.D e

def Finished (t : S.Thread) : Prop := ∃ q k e, σ.G.ev e = .own t q k .exit

def Waiting (t : S.Thread) (b : σ.E) : Prop := σ.X.WaitsAt σ.D b ∧ σ.X.thOf b = some t
variable {t : S.Thread}
private theorem prior_refusal {i l x ins m f}
    (record : (σ.runs t)[i]? = some (refused l x ins))
    (hm : σ.X.ev m = .own t (t,i) 0 (.meet l x ins))
    (hf : σ.X.ev f = .own t (t,i) 1 .fail)
    {b} (before : b = f ∨ σ.X.po b f) :
    σ.X.po b m ∨ b = f ∨ σ.X.ev b = .own t (t,i) 0 (.meet l x ins) := by
  rcases before with eq | ⟨u,q,r,k,k',y,z,hb,hf',ord⟩
  · exact .inr (.inl eq)
  rw [hf] at hf'
  obtain ⟨rfl,rfl,rfl,rfl⟩ := Event.own.inj hf'
  rcases ord with lt | ⟨rfl,lt⟩
  · exact .inl ⟨_,_,_,_,_,_,_,hb,hm,.inl lt⟩
  obtain rfl : k = 0 := by omega
  obtain ⟨_,_,_,hn,_⟩ := σ.hx.upTo
  obtain ⟨n,j,eq,_,at_⟩ := Prog.own_name hn hb
  obtain rfl : n = i := (Prod.mk.inj eq).2.symm
  rw [ownAt,record] at at_
  cases j <;> simp [refused] at at_
  subst y
  exact .inr (.inr hb)



theorem accepts {i : Nat} : ∀ l x ins,
    (σ.H.runs t)[i]? = some (refused l x ins) →
    ¬∃ e, σ.H.X.ev e = .own t (t,i) 0 (.meet l x ins) := by
  rintro l x ins record ⟨m,hm⟩
  have em := σ.hp.own_iff.mp hm
  have meet : σ.X.IsThread m.val := ⟨_,_,_,_,em⟩
  have held := σ.hang.2.1.1.1 _ meet m.property
  have incta : σ.R (σ.X.clu (σ.X.cta t)) := by simpa [cluOf,ctaOf_own em] using held
  have hr : (σ.runs t)[i]? = some (refused l x ins) := record
  obtain ⟨f,hf⟩ := σ.hx.own_event (t := t) (i := i) (k := 1) (j := 0) (x := .fail)
    (by rw [ownAt,hr]; rfl)
  have thread : σ.X.IsThread f := ⟨_,_,_,_,hf⟩
  have miss : ¬σ.D f := fun d => σ.clean ⟨⟨f,d⟩,_,_,_,σ.hp.own_iff.mpr hf⟩
  rcases (σ.hang.2.1.2 f thread).mp miss with ⟨_,b,hw,lt⟩|⟨u,hu,back⟩
  · have block := hw.2.1
    rcases σ.prior_refusal hr em hf lt with h|rfl|eb
    · exact hw.1 (σ.hang.before (fun _ _ _ => σ.hx.upTo.po_trans) _ _ m.property h)
    · simp [blocks,acc?,hf] at block
    · simp [blocks,acc?,eb] at block
  · obtain rfl : t = u := by simpa [thOf,hf] using hu
    obtain ⟨held,w,v,wait,pending,lt⟩ := back.resolve_right fun h => h.1 incta
    rcases σ.prior_refusal hr em hf lt with h|rfl|ew
    · exact (σ.hang.2.1.2 m.val meet).mpr
        (.inr ⟨_,by simp [thOf,em],.inl ⟨held,w,v,wait,pending,.inr h⟩⟩) m.property
    · simp [WaitsFor,IsStart,hf] at wait
    · simp [WaitsFor,IsStart,ew] at wait

end Stall

theorem Stall.frame (σ : Stall c S a b d) : Frame σ.H :=
  ⟨History.together_done σ.hc σ.hl σ.hd σ.ha σ.hi σ.hx σ.hang σ.hp σ.ok,
    .inr fun {_ _} => σ.accepts⟩

#print axioms Stall.frame
end Lachesis.FA4SplitContext
