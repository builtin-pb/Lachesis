import Proofs.Kit.Barriers.Visits.Meeting
import Proofs.Kit.Warp.Faults

/-!
# A meeting word identifies the same convergent visit in a warp

Use a second lane's earlier visit to contradict any strict inequality.
The guard and operand rules are checked at the original line.
-/

namespace Lachesis.Warp.Common

open Front Flow Flow.Barriers

variable {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {C : Cert} {t u : Fin ℓ.nctas × Fin ℓ.nthreads}
  {i j k k' a a' m : Nat} {o o' : Offer} {ins ins' : Offers} {l : Loc}

section

variable {stop : Fin ℓ.nctas × Fin ℓ.nthreads → Nat} (M : Common C tape stop)
  (hr : (ℓ.prog d).Runs runs)

include M hr

private theorem noEarlier (checked : Meetings C d)
    (left : Visit (runs t) i (.meet t.1 (t.2.val/32) m))
    (right : Visit (runs u) j (.meet t.1 (t.2.val/32) m))
    (hi : i < stop t) (hj : j < stop u)
    (lt : C.position (tape t) i < C.position (tape u) j) : False := by
  have conv := (Aligned.meetingAt (tape := tape) checked left).1
  obtain ⟨n,hn,same⟩ := Cert.previous conv lt
  obtain ⟨cta,warp⟩ := right.location hr
  have hit := Aligned.together checked M hi (hn.trans hj) (Fin.ext cta) warp same left
  obtain ⟨l,small,eq⟩ := right.before hr hn hit
  exact small.ne (Loc.meet.inj eq).2.2.symm

theorem position (checked : Meetings C d)
    (left : Visit (runs t) i (.meet t.1 (t.2.val/32) m))
    (right : Visit (runs u) j (.meet t.1 (t.2.val/32) m)) (hi : i < stop t) (hj : j < stop u) :
    C.position (tape u) j = C.position (tape t) i := by
  apply le_antisymm (le_of_not_gt (noEarlier M hr checked left right hi hj)) (le_of_not_gt ?_)
  obtain ⟨cta,warp⟩ := right.location hr
  rw [← cta,← warp] at left right
  exact noEarlier M hr checked right left hj hi

variable {special : Flow.Line → Bool}
  (ok : C.covers special d) (other : ∀ g z, special (g,z) → z.mask = none)
include ok other

theorem same (h : ownAt runs t i k a = some (.meet l o ins))
    (h' : ownAt runs u j k' a' = some (.meet l o' ins')) (hi : i < stop t) (hj : j < stop u) :
    o.site = o'.site ∧ (Checked d.body o.site = true →
      (∀ g x n, d.body[o.site]? = some (g, .dealloc x n) →
        (Nat.unpair o.arg).2 = (Nat.unpair o'.arg).2) → o.arg = o'.arg) := by
  have left := visit h
  have right := visit h'
  obtain ⟨r,atI,atK⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r',atJ,atK'⟩ := Option.bind_eq_some_iff.mp h'
  obtain ⟨_,g,z,line,facts⟩ := stepFacts ((tape t).step atI)
  obtain ⟨_,g',z',line',facts'⟩ := stepFacts ((tape u).step atJ)
  obtain ⟨mask,_,eq,site,arg⟩ := facts.meet l o ins ⟨k,a,atK⟩
  obtain ⟨_,_,_,site',arg'⟩ := facts'.meet l o' ins' ⟨k',a',atK'⟩
  rw [env_meet] at eq
  subst l
  have check : Meetings C d := meetings ok other
  have cv := (check line mask).1
  have pos := M.position hr check left right hi hj
  obtain ⟨cta,warp⟩ := right.location hr
  obtain ⟨pc,_,bits⟩ := M.matched (Fin.ext cta.symm) warp.symm hi hj cv pos
  rw [env_code] at line line'
  rw [←pc,line] at line'
  cases line'
  refine ⟨site.trans (pc.trans site'.symm),?_⟩
  intro cert free
  have ck : checkedI z := by simpa [Checked,site,line] using cert
  have std := regular_meeting ok other line mask
  obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp mask
  simp only [Cert.line,cv,ite_true,Bool.and_eq_true,hq,Option.all_some] at std
  have same := mates (ℓ := ℓ) (d := d) (t := t) (t' := u) cta.symm warp.symm
  apply argOf_eq same.window bits std.1.1.2 (arg ck) (arg' ck)
  intro x n eq
  apply free g x n
  rw [site,line,eq]

end

/-!
## A returned warp meeting cannot have faulted

The failure analysis is the one in Warp.Faults. Replace just the
site and argument premise with the corresponding visit theorem.
All other faults still need their instruction's next step.
-/

section

variable (M : Common C tape (fun t => (runs t).length)) (hr : (ℓ.prog d).Runs runs)
  {special : Flow.Line → Bool}
  (ok : C.covers special d) (other : ∀ g z, special (g,z) → z.mask = none)
  (free : FreeAgrees ℓ d runs)
include M hr ok other free

variable {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  (whole : ℓ.nthreads % 32 = 0) (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted)
include whole he ha

theorem advance {s s' : TState Reg} {r : StepOut Loc}
    (atI : (runs t)[i]? = some r) (step : Valid ((ℓ.prog d).env t) s r s') : s'.fault = false := by
  apply Bool.eq_false_of_not_eq_true
  intro bad
  obtain ⟨k,j,x,input,own,miss⟩ := fault_cases (C := C) whole hr (regular_meeting ok other)
    (fun h h' => M.same hr ok other h h' (visit h).length (visit h').length) atI step bad
  rcases miss with ⟨g,a,n,u,i',k',j',o',ins',line,other,ne⟩ | ⟨_,_,_,_,q,actual,no,_⟩
  · exact ne (free t i k j u i' k' j' _ _ _ _ _ g a n own other line)
  obtain ⟨e,ev⟩ := he.own_event actual
  have := instance_full whole hr.later hr.2.1 he.upTo (covered he) ha own ev q
  simp [no] at this

theorem noFault {s : TState Reg}
    (run : Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s) : s.fault = false := by
  have go {rs : List (StepOut Loc)} {x : TState Reg} (h : Run ((ℓ.prog d).env t) x rs s)
      (sub : ∀ r ∈ rs, r ∈ runs t) (hf : x.fault = false) : s.fault = false := by
    induction rs generalizing x with
    | nil => subst h; exact hf
    | cons r rs ih =>
      obtain ⟨y,hv,h⟩ := h
      obtain ⟨n,hn⟩ := List.mem_iff_getElem?.mp (sub r (by simp))
      exact ih h (fun r hr => sub r (List.mem_cons_of_mem _ hr))
        (M.advance hr ok other free whole he ha hn hv)
  exact go run (fun _ h => h) rfl

end

end Lachesis.Warp.Common
