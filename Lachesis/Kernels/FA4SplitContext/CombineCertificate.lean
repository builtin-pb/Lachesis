import Kernels.FA4SplitContext.CombineChecked
import Kernels.FA4SplitContext.CombineTouch
import Kernels.FA4SplitContext.Stall

/-! # Bounded paths and a genuine exit for each combine lane -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i m k b n : Nat} {z : State}
  {es : List (Entry Location)} {P : Path H t es z n}
  {r : Record} {x : Entry Location} {e : H.E} {y : Ev Location}

theorem Route.certify (R : Route H t n es) (F : Frame H) (G : Supply H) (U : H.Units)
    (P : Path H t es z n) : Checked P es.length := by
  cases R with
  | active A => exact checked F G U A P
  | pad ht ended =>
    intro r hr vis
    have no := CScan.past_back P F ht ended G.scan (by
      intro s hs
      cases hr.symm.trans hs
      exact vis)
    simp [P.steps_eq,no] at hr

theorem Route.complete (R : Route H t n es) (F : Frame H) (G : Supply H) (U : H.Units)
    (pres : H.Present t) (run : Run (S.prog.env t) (S.prog.env t).start (H.runs t) z)
    (ex : Exited (S.prog.env t) z) : Nonempty (Along 0 es (H.runs t)) := by
  obtain ⟨P⟩ := segment R.sim run.issues
  exact (R.certify F G U P).complete pres ex

theorem Checked.cover (cert : Checked P es.length) (pres : H.Present t)
    (event : H.X.ev e = .own t (t,i) k y) :
    ∃ j x, es[j]? = some x ∧ i = P.along.pos j ∧ j < P.done.length ∧
      ∃ r, (H.runs t)[i]? = some r ∧ x.shape (meetings (es.take j)) r ∧ x.reply r ∧
        ∃ h : Nat, (r.own[k]?).bind (·[h]?) = some y := by
  obtain ⟨_,j,eq,h⟩ := H.own event
  cases eq
  have raw := h
  obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
  have pre : P.pre[i]? = some r := by
    simpa only [P.steps_eq,cert.clear pres,List.append_nil] using hr
  obtain ⟨u,x,hx,rfl⟩ := P.along.cover pre (by rintro rfl; simp at h)
  have small := (List.getElem?_eq_some_iff.mp hx).1
  have hit : es[u]? = some x := by rwa [P.script_eq,List.getElem?_append_left small]
  obtain ⟨_,hr',_,shape,reply⟩ := ran P small hit
  cases hr'.symm.trans hr
  exact ⟨u,x,hit,rfl,small,_,hr,shape,reply,j,by simpa only [ownAt,hr,Option.bind_some] using raw⟩

theorem Role.clean (role : Role H t i x) (shape : x.shape m r) (reply : x.reply r) :
    Ev.fail ∉ r.own.flatten := by
  intro bad
  cases role with
  | usual h => exact (h.touch shape reply bad).clean rfl
  | log _ _ _ eq =>
    subst x
    obtain ⟨_,_,rfl⟩ := shape
    simp at bad
  | out _ _ eq =>
    subst x
    obtain ⟨_,_,_,rfl⟩ := shape
    simp at bad

theorem health (F : Frame H) (G : Supply H) (U : H.Units)
    (ht : t.1.val = 2) (pres : H.Present t) :
    (H.runs t).length ≤ 790 ∧ ∀ (e : H.E) q k, H.X.ev e ≠ .own t q k .fail := by
  obtain ⟨n,es,R⟩ := route H ht
  obtain ⟨_,⟨P⟩⟩ := R.path
  have valid := R.certify F G U P
  refine ⟨(valid.issued pres).1.trans R.size,?_⟩
  intro e q k ev
  obtain ⟨_,_,rfl,_⟩ := H.own ev
  obtain ⟨_,_,hx,_,_,_,_,shape,reply,_,h⟩ := valid.cover pres ev
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp h
  exact (R.role hx).clean shape reply
    (List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩)

theorem terminal (σ : Stall c S p f a) (G : Supply σ.H) (U : σ.H.Units)
    (ht : t.1.val = 2) (pres : σ.H.Present t)
    (run : Run (S.prog.env t) (S.prog.env t).start (σ.runs t) z)
    (stuck : ∀ r y, ¬Valid (S.prog.env t) z r y) : σ.Finished t := by
  obtain ⟨n,es,R⟩ := route σ.H ht
  obtain ⟨P⟩ := segment R.sim run.issues
  have valid := R.certify σ.frame G U P
  rcases (valid.issued pres).2.2 with ⟨r,y,v⟩|⟨_,ex⟩
  · exact (stuck r y v).elim
  obtain ⟨A⟩ := valid.complete pres ex
  obtain ⟨i,hx⟩ := List.mem_iff_getElem?.mp R.exit
  obtain ⟨_,hr,rfl,_⟩ := A.visit hx
  exact ⟨(t,A.pos i),0,pres (j:=0) (by rw [ownAt,hr]; rfl)⟩

#print axioms health
#print axioms terminal
end Lachesis.FA4SplitContext.Combine
