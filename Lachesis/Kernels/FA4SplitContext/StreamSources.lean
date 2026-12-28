import Kernels.FA4SplitContext.StreamGlobal

/-! # Sources for the first and last launches
An actual writer governs the case of an arbitrary candidate initial
write. Either both are the host value or that writer intervenes. -/
namespace Lachesis.FA4SplitContext.Verification
open Front Exec
open Dispatch (Location)
variable {c : Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {w r d e : H.E} {l : Location} {x j : Nat}
variable (V : Verification H)
include V
variable {b : Loc}

omit V in
theorem previous (ini : H.X.IsInit w) (hw : H.X.In w l)
    (wr : H.X.Writes d) (ni : ¬H.X.IsInit d) (there : H.X.In d l)
    (ne : d≠r) (ca : H.X.Cause d r) :
    ∃ z,H.X.Writes z ∧ H.X.In z l ∧ H.X.co w z ∧ z≠r ∧ H.X.Cause z r :=
  ⟨d,wr,there,H.ok.wf.co_init _ _ ini wr ⟨_,hw,there⟩ (by rintro rfl;exact ni ini),ne,ca⟩

omit V in
theorem initial_value (ini : H.X.IsInit w) (hw : H.X.In w l) :
    H.X.wv w = S.prog.init l := by
  obtain ⟨z,n,ev⟩ := ini
  rw [In,fp,ev,List.mem_singleton] at hw
  subst z
  rw [wv,ev,H.graph.initial_value ev]

private theorem initialized_global (ht : t.1.val=0 ∨ t.1.val=2)
    (who : H.X.thOf r=some t) (rd : H.X.Reads r) (plain : H.X.obj r=false)
    (hit : H.X.In r (none,b)) (ini : H.X.IsInit w) (hw : H.X.In w (none,b)) :
    (∃ n,H.X.wv w=.num n) ∨ ∃ z,H.X.Writes z ∧ H.X.In z (none,b) ∧
      H.X.co w z ∧ z≠r ∧ H.X.Cause z r := by
  obtain ⟨d,rf⟩ := H.ok.wf.rf_total _ _ rd hit
  obtain ⟨wr,_,there,_⟩ := H.ok.wf.rf_wf _ _ _ rf
  by_cases init : H.X.IsInit d
  · have known : H.X.wv d ≠ .leftover := ht.elim
      (fun h => Prepare.initialized V.F h who rf plain)
      (fun h => Combine.initialized V.F V.supply V.U h (V.all t) who rf plain)
    rw [initial_value init there] at known
    left
    rw [initial_value ini hw]
    cases b with
    | heap m j =>
      change (match S.init m j with | some v => Val.num v.val | none => .leftover) ≠ .leftover at known
      change ∃ n,(match S.init m j with | some v => Val.num v.val | none => .leftover)=.num n
      split <;> simp_all
    | _ => exact (known rfl).elim
  obtain ⟨u,other,le⟩ := H.source rf who init
  have ne : d≠r := by rintro rfl; exact H.ok.rf_self rf rd.not_init
  refine .inr (previous ini hw wr init there ne (V.across ?_ other who (.inl rd) there hit))
  have sp : H.X.space (none,b)=.global := by rw [H.graph.space];rfl
  apply lt_of_le_of_ne le
  intro eq
  rcases ht with ht|ht
  · obtain ⟨_,_,x,hx,_,lim,loc⟩ := Prepare.confined V.F (eq.trans ht) other wr there sp
    have := Prepare.reads V.F ht who rd hit lim loc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> simp at this
  obtain ⟨_,_,x,hx,_,lim,loc⟩ := H.combine_confined (eq.trans ht) other wr there sp
  have := Combine.reads V.F V.supply V.U ht (V.all t) who rd hit lim loc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl <;> simp at this

theorem outer_global (ht : t.1.val=0 ∨ t.1.val=2)
    (who : H.X.thOf r=some t) (rd : H.X.Reads r) (plain : H.X.obj r=false)
    (hit : H.X.In r (none,b)) (wr : H.X.Writes w) (hw : H.X.In w (none,b)) :
    (∃ n,H.X.wv w=.num n) ∨ H.X.Cause r w ∨ ∃ z,H.X.Writes z ∧ H.X.In z (none,b) ∧
      H.X.co w z ∧ z≠r ∧ H.X.Cause z r := by
  by_cases ini : H.X.IsInit w
  · exact (V.initialized_global ht who rd plain hit ini hw).imp_right Or.inr
  exact .inl (V.global_num wr ini hw)

end Lachesis.FA4SplitContext.Verification
#print axioms Lachesis.FA4SplitContext.Verification.outer_global
