import Proofs.Kit.StepFacts

/-!
# Extending an admitted prefix with silent steps

For a thread whose cluster has not been cancelled, adding silent records
leaves every event at the same position in the same execution.
-/

namespace Lachesis.Prog

variable {Th Cta Clu L R E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L]
  [Inhabited Cta] [Inhabited Clu] [Inhabited L] [DecidableEq R]
  {P : Prog Th Cta Clu L R} {rs : Th → List (StepOut L)} {G : Exec (ids Th Cta Clu L) E}

theorem silent_extensions (h : P.Runs rs) (hx : P.Executes rs G) {t : Th}
    (nc : ∀ u i, ¬P.Cancels rs u i (P.clu (P.cta t)))
    {s : TState R} (hr : Run (P.env t) (P.env t).start (rs t) s) {xs : List (StepOut L)} {z : TState R}
    (more : Run (P.env t) s xs z) (quiet : ∀ r ∈ xs, r.unit = [] ∧ r.own.flatten = []) :
    let ys := Function.update rs t (rs t ++ xs)
    P.Runs ys ∧ P.Executes ys G := by
  let ys := Function.update rs t (rs t ++ xs)
  have same {α : Type} (f : StepOut L → Option α) (nil : ∀ r ∈ xs, f r = none) (u : Th) (i : Nat) :
      (ys u)[i]?.bind f = (rs u)[i]?.bind f := by
    by_cases e : u = t
    · subst u
      simp only [ys,Function.update_self]
      by_cases lt : i < (rs t).length
      · rw [List.getElem?_append_left lt]
      rw [List.getElem?_append_right (Nat.le_of_not_lt lt),List.getElem?_eq_none (Nat.le_of_not_lt lt)]
      cases hv : xs[i - (rs t).length]? with
      | none => rfl
      | some r => exact nil r (List.mem_of_getElem? hv)
    simp [ys,e]
  have own : ownAt ys = ownAt rs := by
    funext u i k j
    refine same (fun r => r.own[k]?.bind (·[j]?)) (fun r hr => ?_) u i
    cases he : r.own[k]?.bind (·[j]?) with
    | none => rfl
    | some a =>
      obtain ⟨es,hs,ha⟩ := Option.bind_eq_some_iff.mp he
      have mem := List.mem_flatten.mpr ⟨es,List.mem_of_getElem? hs,List.mem_of_getElem? ha⟩
      simp [(quiet r hr).2] at mem
  have ev : P.evAt ys = P.evAt rs := by
    funext m
    cases m with
    | init => rfl
    | own => rw [evAt,evAt,own]
    | unit u i k j =>
      exact same (α := Event (ids Th Cta Clu L) (Name Th L)) (fun r => (r.unit[k]?.bind (·[j]?)).map fun b =>
        .unit (.own u i 0 k) ⟨b.fp,b.op.mapR (.unit u i k)⟩) (by intro r hr; simp [(quiet r hr).1]) u i
  change P.Runs ys ∧ P.Executes ys G
  refine ⟨⟨?_,?_,?_⟩,by rwa [Executes,ev]⟩
  · intro u
    by_cases e : u = t
    · subst u; exact ⟨z,by rw [show ys t = _ from Function.update_self _ _ _]; exact hr.append more⟩
    rw [show ys u = _ from Function.update_of_ne e _ _]
    exact h.1 u
  · rw [Met,own]
    exact h.2.1
  · rw [Scheduled]
    simp only [Cancels,own]
    refine ⟨h.2.2.1,fun _ _ _ _ => trivial,fun a i c hc => ⟨(h.2.2.2.2 _ _ _ hc).1,fun u hu => ?_⟩⟩
    have skip := (h.2.2.2.2 _ _ _ hc).2 u hu
    have diff : u ≠ t := by rintro rfl; exact nc a i (hu.symm ▸ hc)
    simpa [ys,diff] using skip

/-- A finite silent path to a state that can repeat in one silent step
contradicts the uniform bound of `Safe`. The prefix may involve other threads. -/
theorem unsafe_of_stutter (h : P.Runs rs) (hx : P.Executes rs G) (ha : G.Admitted)
    {t : Th} (ne : rs t ≠ []) {s u : TState R} (hr : Run (P.env t) (P.env t).start (rs t) s)
    {m : Nat} (reach : Run (P.env t) s (List.replicate m ⟨[],[]⟩) u)
    (loop : Valid (P.env t) u ⟨[],[]⟩ u) : ¬P.Safe := by
  rintro ⟨⟨n,bound⟩,_⟩
  have repeat_step : ∀ k, Run (P.env t) u (List.replicate k ⟨[],[]⟩) u := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ]; exact ⟨u,loop,ih⟩
  have nc (a i) (hc : P.Cancels rs a i (P.clu (P.cta t))) := ne ((h.2.2.2.2 a i _ hc).2 t rfl)
  obtain ⟨more,exec⟩ := silent_extensions h hx nc hr
    (xs := List.replicate (m+(n+1)) ⟨[],[]⟩) (z := u)
    (by rw [List.replicate_add]; exact reach.append (repeat_step _))
    (fun r mem => by simp [(List.mem_replicate.mp mem).2])
  have big := (bound _ more.issued _ G exec ha).1 t
  simp at big
  omega

#print axioms silent_extensions
#print axioms unsafe_of_stutter

end Lachesis.Prog
