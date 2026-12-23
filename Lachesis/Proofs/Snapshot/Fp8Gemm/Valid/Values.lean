import Proofs.Kit.Cut

/-! # What a location can hold

A value is written before it is read, and a copy or an update depends on what it read. So a property of the values at
each location holds of every write once it holds of the initial values and each write keeps it. Data never becomes an
object's state, and an object's word keeps its own kind of state. -/
namespace Lachesis.Exec
variable {I : Ids} [I.One] {E : Type} {G : Exec I E}

/-- Induction along what an event depends on. -/
theorem Admitted.along (ad : G.Admitted) (fin : {e | ¬G.IsInit e}.Finite) {Q : E → Prop} (step : ∀ e, (∀ x, G.Dep x e → Q x) → Q e) (e : E) :
    Q e := by
  have start {e} (i : G.IsInit e) : Q e := step e fun x d => by
    obtain ⟨l,v,ev⟩ := i
    rcases d with ⟨⟨_,_,same⟩,_⟩|⟨l',rf⟩
    · simp [issueOf,ev] at same
    have := (ad.wf.rf_wf _ _ _ rf).2.1
    simp [Reads,acc?,ev] at this
  let R : E → E → Prop := G.Before
  let _ : IsStrictOrder E R := { irrefl := ad.noThinAir, trans := fun _ _ _ h k => h.trans k }
  by_cases i : G.IsInit e
  · exact start i
  have wf := fin.wellFoundedOn (r := R)
  refine wf.induction (P := Q) i fun e _ ih => step e fun x d => ?_
  by_cases ix : G.IsInit x
  · exact start ix
  exact ih x ix (.single (.inr d))

/-- A read whose sources all hold data returns data. -/
theorem Admitted.data (ad : G.Admitted) {r : E} (rd : G.Reads r) (h : ∀ w l, G.rf w l r → (G.wv w).obj = false) :
    (G.rv r).obj = false := by
  obtain ⟨n,eq⟩ := (ad.wf.rv_wf r rd).number h
  rw [eq]; rfl

/-- A read of one location returns an object's state where it finds one. -/
theorem Admitted.word (ad : G.Admitted) {r : E} {l : I.Loc} (rd : G.Reads r) (fp : G.fp r = [l]) :
    ∃ w, G.rf w l r ∧ G.Writes w ∧ G.In w l ∧ ((G.wv w).obj = true → G.rv r = G.wv w) := by
  have at_ : G.In r l := by rw [In,fp]; exact List.mem_singleton_self l
  obtain ⟨w,rf⟩ := ad.wf.rf_total r l rd at_
  have h := ad.wf.rf_wf _ _ _ rf
  refine ⟨w,rf,h.1,h.2.2.1,fun o => ad.rv_obj rd (fun l' m => ?_) ((ad.wf.rv_wf r rd).obj_of rf o)⟩
  rw [In,fp] at m
  rwa [List.mem_singleton.mp m]

end Lachesis.Exec
