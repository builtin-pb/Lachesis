import Kernels.GemmFp4.LoadLife
import Kernels.GemmFp4.HandLife
import Kernels.GemmFp4.Data

/-! # The remote accesses of a data-moving unit -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec Stall
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e f g w : E}
  {u i n m : Nat} {t : Thread ℓ} {c : Slot} {name : E → Name (Thread ℓ) Loc}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
  (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
  (inj : Function.Injective name) (done : Finishes ℓ runs)

  {p p' : Spot} {N j k q : Nat} {r r' : StepOut Loc}

  {b : Access Loc E .unit} {l : Loc}

theorem moves_data (ev : X.ev e = .unit g b) (mv : moves b.op) :
    X.obj e = false ∧ ¬(X.Reads e ∧ X.Writes e) := by
  obtain ⟨ls,o⟩ := b
  simp only [obj,Reads,Writes,acc?,ev,Option.any_some]
  change moves o at mv
  cases o <;> first | contradiction | exact ⟨rfl,fun h => Bool.false_ne_true h.1⟩ | exact ⟨rfl,fun h => Bool.false_ne_true h.2⟩

include h in
theorem Did.unit_line {us} (d : Did runs t p m r) (list : us ∈ r.unit) :
    p.pc ∈ payLines ∨ p.pc ∈ feeds ∨ p.pc = 830 ∨ p.pc = 734 := by
  obtain ⟨s,v,run⟩ := d.took
  by_contra bad
  simp only [not_or] at bad
  obtain ⟨pay,work,out,read⟩ := bad
  by_cases manage : p.pc ∈ Stall.tensorLines
  · obtain ⟨zero,rfl|rfl|rfl⟩ := (steps_iff manage).mp d.made
    · simp [(take_record h zero run).1] at list
    · simp [(leave_record h zero (.inl rfl) run).1] at list
    · simp [(leave_record h zero (.inr rfl) run).1] at list
  suffices solo (callAt t p (GemmFp4.data s)) by simp [solo_no_unit this run] at list
  unfold callAt
  by_lines first | rfl | (rename_i e; first | exact (manage (by rw [e]; decide)).elim | exact (pay (by rw [e]; decide)).elim | exact (work (by rw [e]; decide)).elim | exact (read e).elim | exact (out e).elim)

include a h hr hx ad done in
theorem unit_life (remote : X.Remote e l) (ev : X.ev e = .unit g b) (mv : moves b.op) :
    X.InLifetime (X.home l) e := by
  have inside := local_data hx remote
  obtain ⟨_,mem,_,ne⟩ := remote
  obtain ⟨nm,inj,cover,named,_⟩ := id hx
  obtain ⟨t,p,m,r,i,j,z,d,_,hit,ng,eq⟩ := unit_call a h hr hx ad named ev mem
  rw [origin_unit hx named ev ng,location_home hx] at ne
  obtain ⟨where_,ops⟩ := Access.mk.inj eq
  have move : moves z.op := by rw [← moves_mapR (Name.unit t m i : Nat → Name (Thread ℓ) Loc),← ops,moves_mapR]; exact mv
  obtain ⟨data,one⟩ := moves_data ev mv
  obtain ⟨s,v,run⟩ := d.took
  obtain ⟨us,hu,hb⟩ := Option.bind_eq_some_iff.mp (id hit)
  have visit := List.mem_of_getElem? hb
  have list := List.mem_of_getElem? hu
  have loc : l ∈ z.fp := by simpa [Exec.In,fp,ev,where_] using mem
  rcases d.unit_line h list with pay|work|out|read
  · exact load_life a h hr hx ad named inj done cover ev mem d ng hit where_ data one move inside (gives h d.made pay) run
  · exact feed_life a h hr hx ad named done ev mem d work ng hit where_ data one
  · unfold callAt call at run
    simp only [out,show ¬830 < 189 by decide,show ¬830 < 378 by decide,show ¬830 < 643 by decide,ite_false] at run
    rcases store_local h (Nat.mod_lt _ (by decide)) run us list z visit loc with ⟨_,_,rfl,_⟩|⟨_,rfl,_⟩
    · exact (inside trivial).elim
    exact (ne rfl).elim
  unfold callAt call at run
  simp only [read,show ¬734 < 189 by decide,show ¬734 < 378 by decide,show ¬734 < 643 by decide,ite_false] at run
  exact (ne (lane_local run us list z visit loc).1.symm).elim

end Lachesis.GemmFp4
