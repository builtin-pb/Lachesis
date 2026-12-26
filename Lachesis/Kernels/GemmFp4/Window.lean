import Kernels.GemmFp4.Foot
import Proofs.Kit.Warp.Frame

/-! # The part of each lane that has returned

At a stall one more record can have events in the admitted execution.
A lane counted by a wait has at least reached that record. -/
namespace Lachesis.GemmFp4
open Front Warp
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

variable {ℓ : KLaunch} {d : KDecoded} {issued : Thread ℓ → List (StepOut Loc)}
  {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E} {stop : Thread ℓ → Nat}

/-- A prefix of each lane's records in an execution, either the whole
execution or the restriction at a stall. -/
structure Window (ℓ : KLaunch) (d : KDecoded) (issued : Thread ℓ → List (StepOut Loc))
    {E : Type} (X : Exec (ids (Thread ℓ) Nat Nat Loc) E) (stop : Thread ℓ → Nat) : Prop where
  events : (ℓ.prog d).ExecutesUpTo issued X
  prior : ∀ {e t i k x}, X.ev e = .own t (t,i) k x →
    ∀ {n u j y}, (n < i ∨ n = i ∧ u < k) → ownAt issued t n u j = some y →
      ∃ a, X.ev a = .own t (t,n) u y
  past : ∀ {e t i k x}, X.ev e = .own t (t,i) k x → i ≤ stop t
  done : ∀ {t i k j x}, i < stop t → ownAt issued t i k j = some x → ∃ a, X.ev a = .own t (t,i) k x
  clear : (∀ t, stop t = (issued t).length) ∨
    ∀ t i r, i < stop t → (issued t)[i]? = some r → r.fails = false

theorem Window.full (hx : (ℓ.prog d).Executes issued X) : Window ℓ d issued X (fun t => (issued t).length) where
  events := hx.upTo
  prior := by intros; exact hx.own_event (by assumption)
  past h := by
    obtain ⟨i,_,_,e,hit,_⟩ := hx.upTo.own_at h
    cases e
    exact (List.getElem?_eq_some_iff.mp hit).1.le
  done _ h := hx.own_event h
  clear := .inl (fun _ => rfl)

namespace Window
variable (hx : Window ℓ d issued X stop)
include hx

theorem covered : Covered issued X := fun he lt hit => hx.prior he (.inr ⟨rfl,lt⟩) hit

theorem unit {name : E → Name (Thread ℓ) Loc}
    (ev : ∀ e, (ℓ.prog d).evAt issued (name e) = some ((X.ev e).mapE name))
    {t : Thread ℓ} {i u : Nat} {w : E} (id : name w = .own t i 0 u) : i ≤ stop t := by
  have hw := ev w
  rw [id,Prog.evAt] at hw
  obtain ⟨x,hit,_⟩ := Option.map_eq_some_iff.mp hw
  exact hx.past (Prog.ev_own ev id hit)

/-- Even at a stall, a returned meeting has seen each of its contributors.
The contributing record itself can be waiting. -/
theorem came (hd : d = text.program) (hi : (ℓ.prog d).Issued issued) (ad : X.Admitted)
    {t u : Thread ℓ} {i j k n p q c w μ m : Nat} {o o' : Offer} {ins ins' : Offers}
    (lt : i < stop t)
    (met : ownAt issued t i k j = some (.meet (.meet c w μ m) o ins))
    (other : ownAt issued u n p q = some (.meet (.meet c w μ m) o' ins')) : n ≤ stop u := by
  rcases hx.clear with all|ok
  · obtain ⟨_,row,_⟩ := Option.bind_eq_some_iff.mp other
    rw [all]
    exact (List.getElem?_eq_some_iff.mp row).1.le
  obtain ⟨r,row,hit⟩ := Option.bind_eq_some_iff.mp met
  have good := ok _ _ _ lt row
  obtain ⟨z,run⟩ := hi.1 t
  have valid : ∃ s y, Valid ((ℓ.prog d).env t) s r y := by
    obtain ⟨left,right,eq⟩ := List.append_of_mem (List.mem_of_getElem? row)
    rw [eq] at run
    obtain ⟨a,_,b,v,_⟩ := RunBy.split run
    exact ⟨a,b,v.resolve_right fun bad => by simp [bad.fail] at good⟩
  obtain ⟨s,y,v⟩ := valid
  obtain ⟨a,_,sm,b,arr⟩ := (arrival_or_fails v ⟨k,j,hit⟩).resolve_right (by simp [good])
  have ar : ownAt issued t i a 1 = some (.acc ⟨[.meet c w μ m],.rmw sm .rendezvousArrive none b⟩) := by
    rw [ownAt,row]; exact arr
  obtain ⟨_,s',_,fp,eq⟩ := ownAt_step (meet_apart hd) hi.1 ar (by simp)
  obtain ⟨pre,_,ord,told,post,shape,⟨ct,wp,count⟩,_⟩ :=
    meet_word no_meet fp ((eq (by simp)).1 ar) List.mem_cons_self
  have wait : ownAt issued t i (pre.length+1) 0 = some (.acc ⟨[.meet c w μ m],
      .read (if ord then .strong .acquire .cta else .weak)
        (.wait (.reached (((ℓ.prog d).env t).peers μ))) (told.own 1)⟩) := by
    apply (eq (by simp)).2
    rw [shape,List.append_assoc,List.getElem?_append_right (Nat.le_succ _),show pre.length.succ - pre.length = 1 by omega]
    simp [syncEvs,env_meet,ct,wp,count]
  obtain ⟨e,event⟩ := hx.done lt wait
  obtain ⟨_,_,_,_,id⟩ := (later_meets (hi.1 u).choose_spec).2 _ o' ins' (meetIn_of_ownAt other)
  obtain ⟨cu,wu,_⟩ := Loc.meet.inj id
  obtain ⟨_,_,_,_,⟨n',_,_,_,ev,_,_,_,other'⟩,_⟩ :=
    joined (meet_apart hd) hi.1 hx.events hx.covered ad event cu.symm wu.symm (meet_named hi.1 other)
  have same : n' = n := meet_record (env := (ℓ.prog d).env u)
    (fun _ _ _ _ e => (Loc.meet.inj e).2.2.2) (hi.1 u) other' other
  exact same ▸ hx.past ev

end Window
end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Window.came
