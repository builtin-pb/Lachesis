import Kernels.FA4SplitContext.PrepareQuiet
import Kernels.FA4SplitContext.PreparePublish
import Kernels.FA4SplitContext.Stall

/-! # Prepare has bounded, nonfailing lanes

A terminal lane has executed its exit. A completed execution
therefore publishes exactly the split counts that partition its
requests, assuming the later launches keep their writes elsewhere.
-/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow Exec
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {z : State}

theorem health (F : Frame H) (ht : t.1.val = 0) (pres : H.Present t) :
    (H.runs t).length ≤ 118 ∧ ∀ (e : H.E) q k, H.X.ev e ≠ .own t q k .fail := by
  obtain ⟨_,⟨P⟩⟩ := path H ht
  refine ⟨(issued F P ht (inputs F) pres).1,?_⟩
  intro e q k ev
  obtain ⟨i,j,rfl,h⟩ := H.own ev
  obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp h
  have pre : P.pre[i]? = some r := by
    simpa only [P.steps_eq,clear F P ht (inputs F) pres,List.append_nil] using hr
  obtain ⟨u,x,hx,rfl⟩ := P.along.cover pre (by rintro rfl; simp at hs)
  obtain ⟨_,hx',_,shape,reply⟩ := action P hx
  cases Option.some.inj (hx'.symm.trans hr)
  have mem : x ∈ trace t c p := by
    rw [P.script_eq]
    exact List.mem_append_left _ (List.mem_of_getElem? hx)
  exact clean mem (done_role P ht hx) shape reply
    (List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩)

theorem exit (F : Frame H) (ht : t.1.val = 0) (pres : H.Present t)
    (run : Run (S.prog.env t) (S.prog.env t).start (H.runs t) z)
    (ex : Exited (S.prog.env t) z) : ∃ q k e, H.X.ev e = .own t q k .exit := by
  obtain ⟨A⟩ := complete F ht (inputs F) pres run ex
  have last_ : last ∈ trace t c p := by
    by_cases live : tid t < c.batch <;>
      simp [trace,afterParams,throughIndex,fromQ,fromK,results,ending,publication,live]
  obtain ⟨i,hx⟩ := List.mem_iff_getElem?.mp last_
  obtain ⟨_,hr,rfl,_⟩ := A.visit hx
  exact ⟨(t,A.pos i),0,pres (j:=0) (by rw [ownAt,hr]; rfl)⟩

theorem terminal (σ : Stall c S p f a) (ht : t.1.val = 0) (pres : σ.H.Present t)
    (run : Run (S.prog.env t) (S.prog.env t).start (σ.runs t) z)
    (stuck : ∀ r y, ¬Valid (S.prog.env t) z r y) : σ.Finished t := by
  obtain ⟨P⟩ := segment (sim σ.H ht) run.issues
  rcases (issued σ.frame P ht (inputs σ.frame) pres).2.2 with ⟨r,y,v⟩|⟨_,ex⟩
  · exact (stuck r y v).elim
  exact exit σ.frame ht pres run ex

theorem ended (all : ∀ t, H.Present t) (done : S.prog.Complete H.runs) : Ended H := by
  intro t ht
  obtain ⟨z,run,ex⟩ := done.run (done.not_cancels H.no_cancel) t
  exact exit (Frame.whole all) ht (all t) run ex

theorem schedule (all : ∀ t, H.Present t) (done : S.prog.Complete H.runs)
    (only : ∀ b < c.batch, Private H .counts b) (b : Nat) (hb : b<c.batch) :
    Once f.ℓ H.X (0,0) (c.base .counts+4*b) 4 (c.count b) ∧ 1 ≤ c.count b ∧ c.count b ≤ c.splits :=
  ⟨(publication_of (Frame.whole all) (ended all done) hb .counts (.inr rfl) (only b hb)).1,
    H.contract.count_bounds b⟩

end Lachesis.FA4SplitContext.Prepare
#print axioms Lachesis.FA4SplitContext.Prepare.health
#print axioms Lachesis.FA4SplitContext.Prepare.terminal
#print axioms Lachesis.FA4SplitContext.Prepare.schedule
