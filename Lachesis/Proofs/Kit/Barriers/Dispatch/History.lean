import Proofs.Kit.Barriers.Dispatch.Steps
import Proofs.Kit.Barriers.Dispatch.Signals
import Proofs.Kit.Barriers.Dispatch.Turns

/-!
# Run the monitor on both sides of a cut

The early labels retain their exact instruction and guard. They suffice
to identify the wait supplying a vector read. In the suffix only the
records and order of the actions matter.
-/

namespace Lachesis.Flow.Barriers.Mailbox.Monitor

open Front Prog Exec.Protocol

variable {m : Monitor} {role : Nat} {d : KDecoded} {p : Program} {inp : Inputs}
  {states : Graph} {q : Cursor} {s s' : State} {g : Guard Nat} {i : Instr Nat}
  {a : Signal} {ℓ : KLaunch} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {r : StepOut Loc} {region : String} {base : Nat} {win : Bool}

/-- The physical interpretation is shared by the ordinary part and
the continuation. -/
structure Located (m : Monitor) (ℓ : KLaunch) (d : KDecoded) (t : Fin ℓ.nctas × Fin ℓ.nthreads)
    (region : String) (base : Nat) : Prop where
  shape : ℓ.cluster = (1,1,1)
  supports : ∀ {g i}, (g,i) ∈ d.body → ∃ u, uses i = some u
  must : ∀ {s : State} {q g i a}, m.signal q (g,i) (s.val ((ℓ.prog d).env t)) = some a → a ≠ .quiet →
    g = none ∧ i.mask = none ∧ Can ((ℓ.prog d).env t) s i
  record : ∀ {s r s' q a}, Label m ((ℓ.prog d).env t) s r s' q a → m.Record region base t.1 q r a

theorem locate {x : Var} (shape : d.paired = false)
    (single : ∃ bytes align init, (d.vars ℓ.dyn).vars.filter (·.space == .shared) =
      [⟨region,.shared,inp.base,bytes,align,init⟩])
    (A : Addressed ((ℓ.prog d).env t) inp (LocalWord.fp region t.1))
    (supports : ∀ {g i}, (g,i) ∈ d.body → ∃ u, uses i = some u)
    (low : inp.base ≤ m.band.first) (small : m.lanes < 2^32)
    (holds : Footprints.Holds x d ℓ)
    (full : Footprints.fits x m.full 8) (empty : Footprints.fits x m.empty 8)
    (box : Footprints.fits x m.box 16) (count : (mbCount (m.lanes % 2^32)).isSome) :
    Located m ℓ d t region inp.base := by
  refine ⟨holds.1,supports,signal_can holds full empty box count,?_⟩
  intro s r s' q a step
  cases step with
  | skipped _ _ h | missed _ h => simp [Record,h]
  | taken line _ sig ht =>
    obtain ⟨_,use⟩ := supports (List.mem_of_getElem? line)
    exact signal_record holds.1 shape single A use low small sig ht

private theorem late_after (q : Cursor) (a : Signal) : (q.after a).late = q.late := by
  unfold Cursor.after
  split <;> rfl

private theorem unfold_path {P : Nat → Cursor → Prop} {R : Nat → Cursor → Signal → Prop}
    {n : Nat} (start : P 0 q)
    (next : ∀ j < n, ∀ x, P j x → ∃ z, R j x z ∧ P (j+1) (x.after z)) :
    ∃ qs : Nat → Cursor, ∃ as' : Nat → Signal, qs 0 = q ∧
      (∀ j ≤ n, P j (qs j)) ∧ ∀ j < n, R j (qs j) (as' j) ∧ qs (j+1) = (qs j).after (as' j) := by
  induction n with
  | zero => exact ⟨fun _ => q,fun _ => .quiet,rfl,by simpa,by simp⟩
  | succ n ih =>
    obtain ⟨qs,as',root,has,prev⟩ := ih (fun j hj => next j (by omega))
    obtain ⟨a,ok,endP⟩ := next n (by omega) _ (has n le_rfl)
    refine ⟨fun j => if j ≤ n then qs j else (qs n).after a,
      fun j => if j < n then as' j else a,by simpa,?_,?_⟩
    · intro j hj
      dsimp only
      split
      · exact has _ ‹_›
      · obtain rfl : j = n+1 := by omega
        exact endP
    · intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with small|rfl
      · simpa [small,small.le,show j+1 ≤ n from small] using prev _ small
      · simp [ok]

variable {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {wins : Fin ℓ.nctas × Fin ℓ.nthreads → Bool} {qs : Nat → Cursor} {act : Nat → Signal}

structure Early (m : Monitor) (p : Program) (states : Graph) (role : Nat) (win : Bool)
    {e : Env Nat Loc} {rs : List (StepOut Loc)} (x : Tape e rs)
    (qs : Nat → Cursor) (act : Nat → Signal) : Prop where
  turns : Turns m role win rs.length qs act
  place : ∀ j ≤ rs.length, Reached p states (x.st j) (qs j) ∧ (qs j).late = false ∧ AtFault e (x.st j)
  step : ∀ {j r}, rs[j]? = some r → Label m e (x.st j) r (x.st (j+1)) (qs j) (act j)

variable (check : Closed m d p inp role states) (loc : Located m ℓ d t region base)
  (hw : inp.window = ((ℓ.prog d).env t).window)
include check loc hw

theorem Closed.early (block : Warp.Blk ℓ) (met : (ℓ.prog d).Met runs)
    (elec : Warp.Elections ℓ d runs wins) (winner : inp.elected = wins t)
    (mapped : ∀ {a z}, ((ℓ.prog d).env t).mapa a 0 = some z → z = a)
    (start : Reached p states ((ℓ.prog d).env t).start {}) :
    ∃ qs act, Early m p states role inp.elected (tape t) qs act := by
  let x := tape t
  let P := fun j (q : Cursor) => Reached p states (x.st j) q ∧ q.late = false ∧
    AtFault ((ℓ.prog d).env t) (x.st j)
  let R := fun j q a => m.permits role inp.elected q a ∧
    ∀ r, (runs t)[j]? = some r → Label m ((ℓ.prog d).env t) (x.st j) r (x.st (j+1)) q a
  have init : P 0 {} := by
    unfold P
    rw [x.start]
    exact ⟨start,rfl,fun hf => False.elim (Bool.false_ne_true hf)⟩
  have next : ∀ j < (runs t).length, ∀ q, P j q → ∃ a, R j q a ∧ P (j+1) (q.after a) := by
    rintro j hj q ⟨reach,early,_⟩
    have hit := List.getElem?_eq_getElem hj
    have hv := x.step hit
    obtain ⟨_,_,_,line,_⟩ := Warp.stepFacts hv
    obtain ⟨_,use⟩ := loc.supports (List.mem_of_getElem? line)
    obtain ⟨a,perm,label,next⟩ := check.valid_step loc.shape hw loc.must reach line use hv
      (fun _ => check.ordinary_step (tape := tape) hw block met elec winner mapped hit line)
    refine ⟨a,⟨perm,fun r atR => (Option.some.inj (hit.symm.trans atR)) ▸ label⟩,next,?_,valid_fault hv⟩
    exact (late_after _ _).trans early
  obtain ⟨qs,act,root,ok,steps⟩ := unfold_path init next
  refine ⟨qs,act,⟨root,?_⟩,ok,?_⟩
  · intro j hj
    obtain ⟨⟨perm,_⟩,eq⟩ := steps _ hj
    exact ⟨perm,_,eq⟩
  intro j r atR
  exact (steps _ (List.getElem?_eq_some_iff.mp atR).1).1.2 r atR

private theorem later_path {rs : List (StepOut Loc)}
    (reach : Reached p states s q) (late : q.late) (wf : AtFault ((ℓ.prog d).env t) s)
    (post : Later ((ℓ.prog d).env t) s rs) :
    ∃ qs : Nat → Cursor, ∃ act : Nat → Signal, qs 0 = q ∧
      ∀ j r, rs[j]? = some r → m.permits role inp.elected (qs j) (act j) ∧
        m.Record region base t.1 (qs j) r (act j) ∧ qs (j+1) = (qs j).after (act j) := by
  induction rs generalizing s q with
  | nil => exact ⟨fun _ => q,fun _ => .quiet,rfl,by simp⟩
  | cons r rs ih =>
    obtain ⟨z,y,hv,tail⟩ := post
    have one : ∃ a, m.permits role inp.elected q a ∧ m.Record region base t.1 q r a ∧
        Reached p states y (q.after a) ∧ AtFault ((ℓ.prog d).env t) y := by
      rcases hv with valid | ⟨no,rfl,past⟩
      · obtain ⟨_,_,_,line,_⟩ := Warp.stepFacts valid
        obtain ⟨_,use⟩ := loc.supports (List.mem_of_getElem? line)
        obtain ⟨a,perm,label,next⟩ := check.valid_step loc.shape hw loc.must reach line use valid
          (fun early => by rw [early] at late; contradiction)
        exact ⟨_,perm,loc.record label,next,valid_fault valid⟩
      · obtain ⟨⟨g,i⟩,line⟩ := Option.ne_none_iff_exists'.mp no.1
        obtain ⟨_,use⟩ := loc.supports (List.mem_of_getElem? line)
        have next := check.missed loc.shape hw loc.must reach line use no past wf late
        have good : y.fault = false := by
          have := congrArg TState.fault past.1
          exact this
        exact ⟨.quiet,rfl,by simp [Record],next,fun h => (Bool.false_ne_true (good.symm.trans h)).elim⟩
    obtain ⟨a,perm,rec',next,good⟩ := one
    have later : (q.after a).late := (late_after _ _).trans late
    obtain ⟨qs,act,init,steps⟩ := ih next later good ⟨z,tail⟩
    refine ⟨fun j => match j with | 0 => q | i+1 => qs i,
      fun j => match j with | 0 => a | i+1 => act i,rfl,?_⟩
    rintro (_|i) y eq
    · cases eq
      exact ⟨perm,rec',init⟩
    exact steps i _ eq


/-- Switch to the continuation mode at an enabled boundary. A switch
does not change the pending debts or the parity of either counter. -/
theorem Early.extend {rs all tail : List (StepOut Loc)} {x : Tape ((ℓ.prog d).env t) rs}
    (early : Early m p states role inp.elected x qs act)
    (eq : all = rs ++ tail)
    (later : Later ((ℓ.prog d).env t) (x.st rs.length) tail)
    (cut : rs ≠ all → (qs rs.length).first = false ∧
      ∃ g i, d.body[(x.st rs.length).pc]? = some (g,i) ∧
        g.eval ((ℓ.prog d).env t) (x.st rs.length) = some true ∧ m.boundary i) :
    ∃ q' act', Turns m role inp.elected all.length q' act' ∧
      (∀ j < rs.length, q' j = qs j ∧ act' j = act j) ∧
      (rs ≠ all → (q' rs.length).stage ≠ .due) ∧
      ∀ {j r}, all[j]? = some r → m.Record region base t.1 (q' j) r (act' j) := by
  by_cases same : rs = all
  · rw [← same]
    exact ⟨qs,act,early.turns,fun _ _ => ⟨rfl,rfl⟩,fun ne => (ne rfl).elim,
      fun hit => loc.record (early.step hit)⟩
  obtain ⟨seen,g,i,line,yes,bound⟩ := cut same
  have nz : 0 < rs.length := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,early.turns.start] at seen
    contradiction
  obtain ⟨reach,ordinary,wf⟩ := early.place _ le_rfl
  obtain ⟨clear,next⟩ := check.resume reach line yes bound ordinary seen
  obtain ⟨after,sig,start,post⟩ := later_path check loc hw next rfl wf later
  let q' := fun j => if j < rs.length then qs j else after (j-rs.length)
  let act' := fun j => if j < rs.length then act j else sig (j-rs.length)
  have endQ : q' rs.length = { qs rs.length with late := true } := by simp [q',start]
  have more (j) (r) (hit : all[j]? = some r) :
      (m.permits role inp.elected (q' j) (act' j) ∧
        ∃ late, q' (j+1) = { (q' j).after (act' j) with late := late }) ∧
      m.Record region base t.1 (q' j) r (act' j) := by
    rw [eq] at hit
    rcases lt_or_ge j rs.length with pre|suf
    · rw [List.getElem?_append_left pre] at hit
      have record := loc.record (early.step hit)
      obtain ⟨ok,late,hq⟩ := early.turns.step _ pre
      rw [show q' j = qs j from ite_eq_left pre,show act' j = act j from ite_eq_left pre]
      refine ⟨⟨ok,?_⟩,record⟩
      rcases Nat.lt_or_eq_of_le (show j+1 ≤ rs.length from pre) with lt|last
      · exact ⟨late,by simpa [q',lt]⟩
      rw [last] at hq ⊢
      exact ⟨true,by rw [endQ,hq]⟩
    rw [List.getElem?_append_right suf] at hit
    obtain ⟨ok,record,next⟩ := post _ _ hit
    simp only [q',act',ite_eq_right (not_lt_of_ge suf),ite_eq_right (by omega : ¬ j+1 < rs.length),
      show j+1-rs.length = j-rs.length+1 by omega]
    exact ⟨⟨ok,_,next⟩,record⟩
  exact ⟨q',act',⟨by simp [q',nz,early.turns.start],
    fun j hj => (more j _ (List.getElem?_eq_getElem hj)).1⟩,fun j hj => by simp [q',act',hj],
    fun _ => by rw [endQ]; exact clear,fun hit => (more _ _ hit).2⟩

#print axioms Closed.early
#print axioms Early.extend
end Lachesis.Flow.Barriers.Mailbox.Monitor
