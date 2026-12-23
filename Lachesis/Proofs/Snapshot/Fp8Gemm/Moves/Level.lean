import Proofs.Snapshot.Shared.Project.Cross
import Proofs.Snapshot.Shared.Project.Predict
import Proofs.Snapshot.Shared.Project.Skip

/-! # A warp's meetings never hold it up first

Take lanes that go through the same word of warp meetings, all from its start. If each lane that has not reached the
word's end waits at a meeting, or at a barrier some lane further behind still owes, then every lane reached the end:
the lane furthest behind waits for nobody. A lane's place is the number of letters of the word it has passed. -/
namespace Lachesis.Project.Stall
open Front Warp Flow

variable {ℓ : KLaunch} {d : KDecoded} {c : Stall (ℓ.prog d)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i j n p q : Nat}
  {x : Trace ((ℓ.prog d).env t) (c.runs t)}

/-- A lane at a meeting waits for a lane of its warp that has not arrived there. -/
theorem Joining.lacks (hw : ℓ.nthreads % 32 = 0) (h : c.Joining t i) :
    ∃ s : Fin ℓ.nctas × Fin ℓ.nthreads, s.1 = t.1 ∧ s.2.val/32 = t.2.val/32 ∧
      ¬Early c.X c.D s (.meet t.1 (t.2.val/32) (c.clock t i)) := by
  by_contra! all
  obtain ⟨_,b,k,sm,v,pause,blocked⟩ := h
  exact Exec.AnswersLast.not_blocked (Warp.answer hw c.run c.events c.stuck c.restricted c.admitted blocked
    (fun s h w => all s h w) (.inl rfl)) (c.denied b pause)

/-- A lane at a meeting is at a line that meets. -/
theorem Joining.meets (h : c.Joining t i) : Trace.meeting d.body ((c.tape t).st i).pc := by
  obtain ⟨_,_,_,_,val,msg⟩ := h.offers
  obtain ⟨_,g,o,site,facts⟩ := stepFacts val
  change d.body[_]? = _ at site
  simpa [Trace.meeting,site] using (facts.meet _ _ _ msg).1

/-- Every meeting of the program is unconditional and falls through. -/
def plainly (code : List Flow.Line) : Bool :=
  code.all fun (g,o) => o.mask.isNone || g.isNone && !isBranch o && !(o matches .exit)

theorem Cursor.clean (p : c.Cursor t i) (le : j ≤ i) : ((c.tape t).st j).fault = false := by
  rcases (le.trans p.bound).lt_or_eq with lt|eq
  · exact (c.tape t).fault_free lt
  rcases p.why with wait|⟨_,out⟩
  · have := c.record wait; omega
  rw [eq]
  by_contra bad
  rw [Bool.not_eq_false] at bad
  cases len : (c.runs t).length with
  | zero => rw [len,(c.tape t).start] at bad; cases bad
  | succ n =>
    have step := (c.tape t).step (List.getElem?_eq_getElem (show n < (c.runs t).length by omega))
    rw [len] at bad out
    have same := fault_state step bad
    obtain ⟨_,g,o,site,_⟩ := stepFacts step
    rw [Exited,same] at out
    rw [out] at site
    cases site

theorem regular (actual : x.st = (c.tape t).st) (ok : plainly d.body) (a : Nat) (le : i ≤ (c.runs t).length)
    (clean : ∀ j ≤ i, ((c.tape t).st j).fault = false) : x.Ticks a i := by
  intro j _ lt
  have step := (c.tape t).step (List.getElem?_eq_getElem (lt.trans_le le))
  have post := clean _ (show j+1 ≤ i from lt)
  obtain ⟨_,g,o,site,facts⟩ := stepFacts step
  have line := List.all_eq_true.mp ok _ (List.mem_of_getElem? site)
  have ms := facts.meets post
  have next := facts.pc post
  have hit : Trace.meeting ((ℓ.prog d).env t).code ((c.tape t).st j).pc = o.mask.isSome := by
    simp [Trace.meeting,site]
  unfold Trace.Tick
  rw [actual,hit]
  cases mask : o.mask.isSome with
  | false => simp [ms,mask]
  | true =>
    simp only [show o.mask.isNone = false by simp [← Option.not_isSome,mask],Bool.false_or,Bool.and_eq_true,
      Option.isNone_iff_eq_none] at line
    obtain ⟨⟨rfl,branch⟩,exit⟩ := line
    have yes : Guard.eval ((ℓ.prog d).env t) ((c.tape t).st j) none = some true := rfl
    refine ⟨by rw [ms,ite_eq_left ⟨yes,mask⟩]; rfl,fun _ => ?_⟩
    simp only [nextPc,yes] at next
    cases o <;> simp_all [isBranch]

/-- What a stopped lane has passed went by the rules. -/
theorem Cursor.ticks (p : c.Cursor t i) (actual : x.st = (c.tape t).st) (ok : plainly d.body) (a : Nat) :
    x.Ticks a i := regular actual ok a p.bound fun _ => p.clean

/-- The letters of the word a lane has passed. -/
def place (c : Stall (ℓ.prog d)) (t : Fin ℓ.nctas × Fin ℓ.nthreads) (p i : Nat) := c.clock t i - c.clock t p

variable {A : Type} {lane : A → Fin ℓ.nctas × Fin ℓ.nthreads} {stop : A → Nat} {w : List Nat}

theorem advance (hw : ℓ.nthreads % 32 = 0) (ok : plainly d.body)
    (plain : ∀ g a b, (g, Instr.cpFenceProxy a b) ∉ d.body)
    (cover : ∀ a (t : Fin ℓ.nctas × Fin ℓ.nthreads), t.1 = (lane a).1 → t.2.val/32 = (lane a).2.val/32 →
      ∃ b, lane b = t)
    (cuts : ∀ a, c.Cursor (lane a) (stop a)) (x : ∀ t, Trace ((ℓ.prog d).env t) (c.runs t))
    (actual : ∀ t, (x t).st = (c.tape t).st) (p q : A → Nat) (here : ∀ a, p a ≤ stop a)
    (level : ∀ a b, (lane b).1 = (lane a).1 → (lane b).2.val/32 = (lane a).2.val/32 →
      c.clock (lane a) (p a) = c.clock (lane b) (p b))
    (path : ∀ a, (x (lane a)).Score (p a) (q a) w)
    (short : ∀ a, stop a < q a → c.Joining (lane a) (stop a) ∨
      Early c.X c.D (lane a) (.meet (lane a).1 ((lane a).2.val/32) (c.clock (lane a) (stop a))) ∧
        ∃ b, stop b < q b ∧ (c.place (lane b) (p b) (stop b) < c.place (lane a) (p a) (stop a) ∨
          c.place (lane b) (p b) (stop b) = c.place (lane a) (p a) (stop a) ∧ c.Joining (lane b) (stop b))) :
    ∀ a, q a ≤ stop a := by
  classical
  by_contra! missing
  have bad : ∃ n a, stop a < q a ∧ c.place (lane a) (p a) (stop a) = n := by
    obtain ⟨a,ha⟩ := missing
    exact ⟨_,a,ha,rfl⟩
  obtain ⟨a,ha,na⟩ := Nat.find_spec bad
  have least : ∀ b, stop b < q b → c.place (lane a) (p a) (stop a) ≤ c.place (lane b) (p b) (stop b) :=
    fun b hb => na.trans_le (Nat.find_min' bad ⟨b,hb,rfl⟩)
  have meets : ∃ a, stop a < q a ∧ c.Joining (lane a) (stop a) ∧
      ∀ b, stop b < q b → c.place (lane a) (p a) (stop a) ≤ c.place (lane b) (p b) (stop b) := by
    rcases short a ha with join|⟨_,b,hb,lt|⟨eq,join⟩⟩
    · exact ⟨a,ha,join,least⟩
    · exact absurd (least b hb) (by omega)
    exact ⟨b,hb,join,fun y hy => eq.trans_le (least y hy)⟩
  clear ha na least
  obtain ⟨a,ha,join,least⟩ := meets
  obtain ⟨s,cta,warp,absent⟩ := join.lacks hw
  obtain ⟨b,rfl⟩ := cover a s cta warp
  apply absent
  have base := level a b cta warp
  have up (y) : c.clock (lane y) (p y) ≤ c.clock (lane y) (stop y) := mono (here y) (cuts y).bound
  rw [← cta,← warp]
  by_cases hb : q b ≤ stop b
  · refine (cuts b).arrived plain (lt_of_lt_of_le ?_ (mono hb (cuts b).bound))
    have total := (path b).finish (hb.trans (cuts b).bound) (fun k lo hi =>
      (cuts b).ticks (actual _) ok (p b) lo (hi.trans_le hb))
    rw [actual] at total
    have live := join.ticks.1
    have mask := join.meets
    rw [← actual] at mask
    obtain ⟨n,number,letter⟩ := (path a).predict (here a) ha live ((cuts a).ticks (actual _) ok _) mask
    have small := (List.getElem?_eq_some_iff.mp letter).1
    rw [actual] at number
    change c.clock _ _ = c.clock _ _ + n at number
    change c.clock _ _ = c.clock _ _ + _ at total
    omega
  rw [not_le] at hb
  have le := least b hb
  have := up a; have := up b
  unfold place at le
  rcases (show c.clock (lane a) (stop a) ≤ c.clock (lane b) (stop b) by omega).lt_or_eq with lt|eq
  · exact (cuts b).arrived plain lt
  rw [eq]
  rcases short b hb with join|⟨early,_⟩
  · exact join.1
  exact early

end Lachesis.Project.Stall
