import Kernels.GemmFp4.Foot
import Proofs.Kit.Round

/-! # The paired allocator's state through a finite sequence of updates

A read-modify-write has the previous write as its source. This also
applies to the allocation, whose read may block. -/
namespace Lachesis.GemmFp4
open Front Exec
set_option maxHeartbeats 1800000

variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Nat} {w e : E}

/-- The updates of the pool of 512 columns in each CTA. -/
inductive Edit : Upd → Prop
  | take (b : Nat) : Edit (.alloc b 16)
  | quit (i : Nat) (lt : i < 2) : Edit (.relinquish i)
  | free (i : Nat) (lt : i < 2) : Edit (.dealloc i 0 16)

theorem Edit.obj {o : Upd} (op : Edit o) : o.obj := by cases op <;> rfl

structure Pool (X : Exec (ids (Thread ℓ) Nat Nat Loc) E) (u : Nat) : Prop where
  finite : Set.Finite {e | ¬X.IsInit e}
  start : ∀ w, X.IsInit w → X.In w (.alloc u 2) → X.wv w = .tmem [.init,.init]
  edits : ∀ w, ¬X.IsInit w → X.Writes w → X.In w (.alloc u 2) →
    ∃ t r k o b v, X.ev w = .own t r k (.acc ⟨[.alloc u 2],.rmw .weak o b v⟩) ∧ Edit o

namespace Pool

theorem state (pool : Pool X u) (ad : X.Admitted)
    (P : E → TmemState → TmemState → Prop)
    (initial : ∀ z, X.IsInit z → X.In z (.alloc u 2) → P z .init .init)
    (step : ∀ z w, X.Writes z → X.In z (.alloc u 2) → X.co z w → ¬X.IsInit w → X.Writes w → X.In w (.alloc u 2) →
      (∀ e, ¬X.IsInit e → X.Writes e → X.In e (.alloc u 2) → X.co e w → e = z ∨ X.co e z) →
      ∀ o, Edit o → X.upd? w = some o → ∀ s t, P z s t → ∃ a b,
        (o.eval (.tmem [s,t])).getD (.tmem [s,t]) = .tmem [a,b] ∧ P w a b)
    (wr : X.Writes w) (at_ : X.In w (.alloc u 2)) :
    ∃ s t, X.wv w = .tmem [s,t] ∧ P w s t := by
  classical
  let l := Loc.alloc u 2
  let S := {e // ¬X.IsInit e ∧ X.Writes e ∧ X.In e l}
  have : Finite S := Set.Finite.to_subtype (s := {e | ¬X.IsInit e ∧ X.Writes e ∧ X.In e l})
    (pool.finite.subset fun _ he => he.1)
  have : IsTrans S fun x y => X.co x y := ⟨fun x y z h₁ h₂ => ad.wf.co_trans _ _ _ h₁ h₂ ⟨l,x.2.2.2,z.2.2.2⟩⟩
  have : Std.Irrefl fun x y : S => X.co x y := ⟨fun x => ad.wf.co_irrefl _⟩
  have start (z) (ini : X.IsInit z) (mem : X.In z l) :
      ∃ s t, X.wv z = .tmem [s,t] ∧ P z s t := ⟨_,_,pool.start z ini mem,initial z ini mem⟩
  by_cases ini : X.IsInit w
  · exact start w ini at_
  suffices ∀ a : S, ∃ s t, X.wv a = .tmem [s,t] ∧ P a s t from this ⟨w,ini,wr,at_⟩
  intro a
  induction a using WellFounded.induction (Finite.wellFounded_of_trans_of_irrefl fun x y : S => X.co x y) with
  | h a ih =>
    obtain ⟨t,q,k,o,b,v,ev,is⟩ := pool.edits a a.2.1 a.2.2.1 a.2.2.2
    have read : X.Reads a := by simp [Exec.Reads,acc?,ev,Op.reads]
    obtain ⟨z,rf⟩ := ad.wf.rf_total a l read a.2.2.2
    obtain ⟨writes,_,here,_⟩ := ad.wf.rf_wf z _ _ rf
    obtain ⟨co,near⟩ := ad.rmw_source rf a.2.2.1
    have closest : ∀ e, ¬X.IsInit e → X.Writes e → X.In e l → X.co e a → e = z ∨ X.co e z := by
      intro e real ew el prior
      by_cases eq : e = z
      · exact .inl eq
      obtain ⟨_,_,_,o',_,_,he,edit⟩ := pool.edits e real ew el
      have atomic := AtomicWith.of_obj he ev (by simp [Op.obj,edit.obj]) (by simp [Op.obj,is.obj])
      exact .inr ((ad.wf.co_total e z ew writes ⟨l,el,here⟩ eq).resolve_right fun ze => near e atomic ⟨ze,prior⟩)
    obtain ⟨s,t',wv,holds⟩ : ∃ s t, X.wv z = .tmem [s,t] ∧ P z s t := by
      by_cases init : X.IsInit z
      · exact start z init here
      exact ih ⟨z,init,writes,here⟩ co
    have rv : X.rv a = X.wv z := by
      have obj := (ad.wf.rv_wf _ read).obj_of rf (by rw [wv]; rfl)
      refine ad.rv_obj read (fun p mem => ?_) obj
      obtain rfl : p = l := by simpa [Exec.In,fp,ev,Ev.fp,l] using mem
      exact rf
    have upd : X.upd? a = some o := by simp [Exec.upd?,acc?,ev]
    have val : X.wv a = (o.eval (X.rv a)).getD (X.rv a) := by simp [Exec.wv,Exec.rv,ev,acc?,Op.rv?]
    rw [val,rv,wv]
    exact step _ _ writes here co a.2.1 a.2.2.1 a.2.2.2 closest o is upd s t' holds

end Pool
end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Pool.state
