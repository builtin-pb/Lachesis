import Kernels.FA4SplitContext.CombineEvent
import Kernels.FA4SplitContext.CombineCertificate

/-! # Classification of each event in a third-launch prefix -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Exec Prepare
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i m j b n off k : Nat} {z : State}
  {es : List (Entry Location)} {P : Path H t es z n}
  {x : Entry Location} {r : Record} {y : Ev Location}
  {w : H.E} {l : Location} {buf : Buffer}

theorem Route.local_copy (R : Route H t n es) (hx : es[j]? = some x)
    (shape : x.shape m r) (unit : r.unit ≠ []) :
    ∃ src off width v, r = copiedBytes src (localBytes t off width) v ∧ FromPiece c p.ℓ src := by
  obtain ⟨src,dst,v,raw,live⟩ := R.perm x (List.mem_of_getElem? hx) shape unit
  cases R with
  | pad _ _ =>
    obtain ⟨_,_,_,_,bad⟩ := CScan.back_perm (P:=fun _ _ => False) x
      (List.mem_of_getElem? hx) shape unit
    exact bad.elim
  | @active b A =>
    rcases copies_at (trips_small H _ _) hx shape unit with ⟨v',eq⟩|⟨s,_,_,v',eq⟩
    all_goals
      cases raw.symm.trans eq
      exact ⟨_,_,_,_,eq,live⟩

inductive Observed (H : History c S p f a) (t : S.Thread) (w : H.E) : Prop where
  | own {i k : Nat} {y : Ev Location}
      (ev : H.X.ev w = .own t (t,i) k y) (h : Touch t c p y)
  | output {i b off j v : Nat} {x : Buffer} (A : Active c t b) (T : Target c t b x off j)
      (ev : H.X.ev w = .own t (t,i) 0 (.acc ⟨source c p.ℓ x off 4,.write .weak v⟩))
  | transfer {i off n : Nat} {src : List Location} {v : Val} {e d r : H.E}
      (hr : (H.runs t)[i]? = some (copiedBytes src (localBytes t off n) v))
      (live : FromPiece c p.ℓ src) (D : Filled H t i src (localBytes t off n) v e r d)
      (which : w = r ∨ w = d)

theorem observe (F : Frame H) (G : Supply H) (U : H.Units) (ht : t.1.val = 2)
    (pres : H.Present t) (who : H.X.thOf w = some t) : Observed H t w := by
  obtain ⟨n,es,R⟩ := route H ht
  obtain ⟨_,⟨P⟩⟩ := R.path
  have cert := R.certify F G U P
  cases ev : H.X.ev w with
  | init => simp [thOf,ev] at who
  | own u q k y =>
    simp [thOf,ev] at who
    subst u
    obtain ⟨i,_,rfl,_⟩ := H.own ev
    obtain ⟨j,x,hx,_,_,r,_,shape,reply,d,at_⟩ := cert.cover pres ev
    rcases (R.role hx).destination shape reply at_ with usual|⟨b,buf,off,v,A,T,h,rfl,rfl⟩
    · exact .own ev usual
    exact .output A T ev
  | unit i a =>
    obtain ⟨_,_,_,hn,_⟩ := H.graph
    obtain ⟨u,g,d,j,r,x,_,hr,hx,hi,_⟩ := Prog.unit_name hn ev
    have present : (ownAt H.runs u g 0 d).isSome := by
      have h := hn i
      rw [hi] at h
      simp only [Prog.evAt,Option.map_eq_some_iff] at h
      obtain ⟨x,hx,_⟩ := h
      simp [hx]
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp present
    have issue := Prog.ev_own hn hi hy
    simp [thOf,ev,issue] at who
    subst u
    have unit : r.unit ≠ [] := by intro empty; simp [empty] at hx
    obtain ⟨_,_,entry,_,_,r',hr',shape,_⟩ := cert.cover pres issue
    cases hr.symm.trans hr'
    obtain ⟨src,off,width,v,rfl,live⟩ := R.local_copy entry shape unit
    obtain ⟨e,read,d,D⟩ := filled U hr (History.Present.visible H pres hr)
    obtain rfl := single_own hr issue D.issue
    exact .transfer hr live D (D.covers _ _ ev)

end Lachesis.FA4SplitContext.Combine
