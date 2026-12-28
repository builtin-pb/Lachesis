import Kernels.GemmFp4.Committed
import Kernels.GemmFp4.PhaseLife

/-! # Both kinds of matrix work stay in the issuing pair -/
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

  {l : Loc} {z : Access Loc Nat .unit}

theorem step_form {i k q : Nat} (hk : k < steps ℓ) : (⟨1,i,1,k,q⟩ : Spot) = inStep ℓ (i*steps ℓ+k) q := by
  have pos : 0 < steps ℓ := by omega
  rw [inStep,Nat.mul_comm,Nat.mul_add_div pos,Nat.div_eq_of_lt hk,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hk]

theorem Did.step (d : Did runs t p m r) (line : p.pc ∈ feeds) :
    Lead t (wins ℓ t) ∧ ∃ N, N < turns ℓ (pair t) * steps ℓ ∧ p = inStep ℓ N p.pc := by
  obtain ⟨lead,hi,hk,eq⟩ := (feeds_iff line).mp d.made
  refine ⟨lead,p.i * steps ℓ + p.k,?_,eq.trans (step_form hk)⟩
  have bound := Nat.mul_le_mul_right (steps ℓ) hi
  rw [Nat.succ_mul] at bound
  omega

def FeedsAt (t : Thread ℓ) (p : Spot) (z : Access Loc Nat .unit) : Prop :=
  (∃ v, z.op = .read .weak (.feed .src) v) ∧ ∃ q < 2, ∀ l ∈ z.fp,
    ∃ o, Spans ((p.i * steps ℓ + p.k) % 5) o 1 ∧ l = octet (2 * pair t + q) o

include h in
theorem Did.feed (d : Did runs t p m r) (line : p.pc ∈ feeds)
    (hit : (r.unit[i]?).bind (·[j]?) = some z) (mem : l ∈ z.fp) :
    (l.home / 2 = pair t ∧ (Soft l → FeedsAt t p z)) ∧ ∃ op : AsyncOp, op.committed ∧
      (r.own[0]?).bind (·[i]?) = some (.issue op) := by
  obtain ⟨u,hu,hb⟩ := Option.bind_eq_some_iff.mp hit
  have at_ := List.mem_of_getElem? hb
  have hi := (List.getElem?_eq_some_iff.mp hu).1
  obtain ⟨s,f,run⟩ := d.took
  obtain ⟨_,_,_,eq⟩ := (feeds_iff line).mp d.made
  rw [eq] at run
  rcases List.mem_append.mp line with fill|sum
  · obtain ⟨x,hx⟩ := List.mem_iff_getElem?.mp fill
    rw [fill_call hx] at run
    obtain ⟨own,len,each⟩ := h.copies_units (List.getElem?_eq_some_iff.mp hx).1 run
    rw [len] at hi
    refine ⟨?_,.tcCp true,rfl,by rw [own]; simp only [List.getElem?_cons_zero,Option.bind_some,List.getElem?_replicate,ite_eq_left hi]⟩
    obtain ⟨_,_,_,rfl,src,cs⟩ := each i u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at at_
    rcases at_ with rfl|rfl
    · obtain ⟨_,_,rfl⟩ := src l mem
      exact ⟨by rw [Loc.home]; omega,fun _ => ⟨⟨_,rfl⟩,i/4,by omega,src⟩⟩
    obtain ⟨_,_,rfl,_⟩ := (cs l).mp mem
    exact ⟨by rw [Loc.home];omega,fun s => s.elim⟩
  obtain ⟨x,hx⟩ := List.mem_iff_getElem?.mp sum
  have x4 : x < 4 := (List.getElem?_eq_some_iff.mp hx).1
  rw [sum_call hx] at run
  obtain ⟨own,len,each⟩ := h.multiply_units (Nat.mod_lt _ (by decide)) x4 (by omega) (by omega) run
  rw [len] at hi
  refine ⟨?_,.mma (208 * (p.i % 2)) (256,256),rfl,by rw [own]; simp only [List.getElem?_cons_zero,Option.bind_some,List.getElem?_replicate,ite_eq_left hi]⟩
  have cell {P : Nat → Nat → Prop} (cs : Covers z.fp (2 * pair t + i) P) : l.home / 2 = pair t ∧ (Soft l → FeedsAt t p z) := by
    obtain ⟨_,_,rfl,_⟩ := (cs l).mp mem
    exact ⟨by rw [Loc.home];omega,fun s => s.elim⟩
  rcases (each i u hu).2.2.2 _ at_ with ⟨read,q,hq,src⟩|⟨_,cs⟩|⟨_,cs|cs⟩
  · obtain ⟨_,_,rfl⟩ := src l mem
    exact ⟨by rw [Loc.home];omega,fun _ => ⟨read,q,hq,src⟩⟩
  all_goals exact cell cs

include a h hr hx ad done named in
theorem feed_life {b : Access Loc E .unit} (ev : X.ev e = .unit g b) (mem : X.In e l)
    (d : Did runs t p m r) (line : p.pc ∈ feeds) (ng : name g = .own t m 0 i)
    (hit : (r.unit[i]?).bind (·[j]?) = some z) (eq : b.fp = z.fp)
    (data : X.obj e = false) (one : ¬(X.Reads e ∧ X.Writes e)) : X.InLifetime (X.home l) e := by
  obtain ⟨lead,N,lt,site⟩ := d.step line
  obtain ⟨⟨near,_⟩,op,com,he⟩ := d.feed h line hit (l := l) (by simpa [Exec.In,fp,ev,eq] using mem)
  have issue := Prog.ev_own named ng (x := .issue op) (by rw [ownAt,d.row]; exact he)
  have early := (by decide : ∀ n ∈ feeds, n < 602) _ line
  rw [site] at d
  rw [location_home hx]
  exact committed a h hr hx ad done lead lt near d early issue com (by rw [issueOf,ev]) data one

end Lachesis.GemmFp4
