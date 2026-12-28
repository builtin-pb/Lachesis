import Kernels.FA4SplitContext.W15Clean
import Kernels.FA4SplitContext.W15Reached

/-! # Whole-lane bounds and failure exclusion -/

namespace Lachesis.FA4SplitContext.W15
open Front Flow Prepare
open Dispatch (Location Record)
variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j k m n : Nat} {live : Bool}
  {x : Entry Location} {r : Record} {z : State} {es : List (Entry Location)}
  {P : Combine.Path H t es z n}

theorem Gate.clean (g : Gate t live x) : Clean x := by
  cases g with
  | clear h => exact fun _ _ shape _ => (h.2 _ _ shape).1
  | sync => exact .exchange
  | _ => exact .observe

theorem Exact.no_failure (good : Exact P) (pres : H.Present t)
    (valid : ∀ x ∈ es, Clean x) (hr : (H.runs t)[i]? = some r) :
    Ev.fail ∉ r.own.flatten ∧ r.unit = [] := by
  by_cases no : r = ⟨[],[]⟩
  · rw [no]; simp
  have pre : P.pre[i]? = some r := by
    simpa only [P.steps_eq,good.checked.clear pres,List.append_nil] using hr
  obtain ⟨u,x,hx,rfl⟩ := P.along.cover pre no
  obtain ⟨_,hx',_,shape,reply⟩ := action P hx
  cases Option.some.inj (hx'.symm.trans hr)
  have mem : x ∈ es := by rw [P.script_eq]; exact List.mem_append_left _ (List.mem_of_getElem? hx)
  exact valid x mem shape reply

theorem Exact.exit (good : Exact P) (pres : H.Present t)
    (last_ : Tile.leave ∈ es) (ex : Exited (S.prog.env t) z) :
    ∃ q k e, H.X.ev e = .own t q k .exit := by

  obtain ⟨A⟩ := good.checked.complete pres ex
  obtain ⟨j,hx⟩ := List.mem_iff_getElem?.mp last_
  obtain ⟨_,hr,rfl,_⟩ := A.visit hx
  exact ⟨(t,A.pos j),0,pres (j:=0) (by rw [ownAt,hr]; rfl)⟩

variable (F : Frame H) (D : Domains H) (G : Setup H) (ht : t.1.val=1) (warp : t.2.2.val/32 = 15)
include F D G ht warp

theorem safe_path (iss : Issues (S.prog.env t) (S.prog.env t).start (H.runs t) z) :
    ∃ n ≤ 295, ∃ es, ∃ P : Combine.Path H t es z n,
      Exact P ∧ Tile.leave ∈ es ∧ ∀ x ∈ es, Clean x := by
  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|idle
  · obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := Call.request_of_ticket live
    obtain ⟨j,hj,answer⟩ := ticket F D G live
    obtain ⟨P⟩ := segment (Tile.issued_live H ht warp hb lo hi hj) iss
    refine ⟨295,le_rfl,_,P,finished F D G ht warp P hb lo hi hj answer,?_,?_⟩
    · simp [Tile.working,Tile.send,Tile.back]
    intro x hx
    exact (Gate.active hx).elim Clean.opening Gate.clean
  obtain ⟨P⟩ := segment (Tile.issued_idle H ht warp idle) iss
  refine ⟨164,by decide,_,P,resting F D ht warp P idle,?_,?_⟩
  · simp [Tile.resting]
  intro x hx
  exact (Gate.idle hx).elim Clean.opening Gate.clean

theorem health (pres : H.Present t) :
    (H.runs t).length ≤ 295 ∧ ∀ (e : H.E) q k, H.X.ev e ≠ .own t q k .fail := by
  obtain ⟨_,iss⟩ := H.issued.1 t
  obtain ⟨_,bound,_,P,good,_,valid⟩ := safe_path F D G ht warp iss
  refine ⟨(good.checked.issued pres).1.trans bound,?_⟩
  intro e q k ev
  obtain ⟨i,j,rfl,h⟩ := H.own ev
  obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp h
  exact (good.no_failure pres valid hr).1
    (List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩)

theorem no_unit (pres : H.Present t) (hr : (H.runs t)[i]? = some r) :
    r.unit = [] := by
  obtain ⟨_,iss⟩ := H.issued.1 t
  obtain ⟨_,_,_,_,good,_,valid⟩ := safe_path F D G ht warp iss
  exact (good.no_failure pres valid hr).2

theorem exit (pres : H.Present t)
    (run : Run (S.prog.env t) (S.prog.env t).start (H.runs t) z)
    (ex : Exited (S.prog.env t) z) : ∃ q k e, H.X.ev e = .own t q k .exit := by
  obtain ⟨_,_,_,_,good,last_,_⟩ := safe_path F D G ht warp run.issues
  exact good.exit pres last_ ex

omit F D G in
theorem terminal (σ : Stall c S p f a) (d : Domains σ.H) (g : Setup σ.H)
    (pres : σ.H.Present t)
    (run : Run (S.prog.env t) (S.prog.env t).start (σ.runs t) z)
    (stuck : ∀ r y, ¬Valid (S.prog.env t) z r y) : σ.Finished t := by
  obtain ⟨_,_,_,_,good,last_,_⟩ := safe_path σ.frame d g ht warp run.issues
  rcases (good.checked.issued pres).2.2 with ⟨r,y,v⟩|⟨_,ex⟩
  · exact (stuck r y v).elim
  exact good.exit pres last_ ex

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.health
#print axioms Lachesis.FA4SplitContext.W15.terminal
