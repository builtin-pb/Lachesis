import Kernels.FA4SplitContext.CombineRoutine
import Kernels.FA4SplitContext.CombineTimeline

/-! # A single position for each global store on each simulated path -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j k b off n pc : Nat}
  {es : List (Entry Location)} {x : Entry Location} {R : Replies}

def resultStore (R : Replies) (t : S.Thread) (c : Call) (p : Launched) (b : Nat) :=
  output (blocks R c p t b) (R.trips (c.count b))
    (outputBytes c p.ℓ t.2.2.val (token c t b) (head c t b) 0)
    (outputBytes c p.ℓ t.2.2.val (token c t b) (head c t b) 4)

noncomputable def finalGroup (R : Replies) (t : S.Thread) (c : Call) (p a : Launched) (b : Nat) :=
  secondBar t c p a b + 2 +
    (strip (blocks R c p t b) (R.trips (c.count b)) (R.trips (c.count b))).length

theorem lse_entry (lead : t.2.2.val%32 = 0) :
    (trace t c p a b R)[firstBar t c p a b+19]? = some (lseStore R t c p b) := by
  have hi : 2 < (posts R t c p b).length := by simp [posts,lead]
  rw [show firstBar t c p a b + 19 = firstBar t c p a b + 17 + 2 by omega,post_entry hi,
    posts,if_pos lead]
  rfl

theorem final_drop (small : R.trips (c.count b) ≤ 9) :
    (trace t c p a b R).drop (finalGroup R t c p a b) =
      [drain 555 0,resultStore R t c p b,exitEvent] := by
  rw [finalGroup,←List.drop_drop,pipeline_drop small,List.drop_left]
  rfl

theorem output_entry (small : R.trips (c.count b) ≤ 9) :
    (trace t c p a b R)[finalGroup R t c p a b + 1]? = some (resultStore R t c p b) := by
  rw [←List.getElem?_drop,final_drop small]
  rfl

theorem exit_entry (small : R.trips (c.count b) ≤ 9) :
    (trace t c p a b R)[finalGroup R t c p a b + 2]? = some exitEvent := by
  rw [←List.getElem?_drop,final_drop small]
  rfl

inductive Role (H : History c S p f a) (t : S.Thread) (i : Nat) (x : Entry Location) : Prop where
  | usual (r : Routine t c p a x)
  | log {b : Nat} (A : Active c t b) (lead : t.2.2.val%32 = 0)
      (pos : i = firstBar t c p a b + 19) (eq : x = lseStore (expected H t b) t c p b)
  | out {b : Nat} (A : Active c t b) (pos : i = finalGroup (expected H t b) t c p a b + 1)
      (eq : x = resultStore (expected H t b) t c p b)

theorem trips_bound (H : History c S p f a) (R : Replies) (b : Nat) :
    R.trips (c.count b) ≤ c.count b ∧ c.count b ≤ 9 := by
  have hd := (H.contract.count_bounds b).2.trans H.contract.splits_bounds.2
  exact ⟨(R.trips_le hd).1,hd⟩

theorem trips_small (H : History c S p f a) (R : Replies) (b : Nat) :
    R.trips (c.count b) ≤ 9 := (trips_bound H R b).1.trans (trips_bound H R b).2

theorem Route.exit (r : Route H t n es) : exitEvent ∈ es := by
  cases r with
  | @active b A => exact List.mem_of_getElem? (exit_entry (trips_small H _ _))
  | pad ht _ => exact List.mem_append_right _ (List.mem_singleton_self _)

private theorem strip_routine (site : StepSite (blocks R c p t b) n k j x) :
    Routine t c p a x := by
  cases site with
  | weight _ e => subst x; exact .single
  | issue _ _ e => subst x; exact .fetch
  | waitStep _ e => subst x; exact .wait
  | commitStep _ e => subst x; exact .close
  | vector _ _ e => subst x; exact .double

set_option maxHeartbeats 900000 in
theorem Route.role (r : Route H t n es) (hx : es[i]? = some x) : Role H t i x := by
  cases r with
  | pad _ _ => exact .usual (Routine.back_ok _ (List.mem_of_getElem? hx))
  | @active b A =>
    let R := expected H t b
    have small := trips_small H R b
    rcases lt_or_ge i (firstBar t c p a b) with lo|hi
    · rw [unfolded,List.getElem?_append_left lo] at hx
      exact .usual (Routine.early_ok A.request _ (List.mem_of_getElem? hx))
    obtain rfl|later := hi.eq_or_lt
    · cases Option.some.inj (hx.symm.trans first_index)
      exact .usual (.sync (.inl rfl))
    obtain rfl|later := Nat.eq_or_lt_of_le later
    · cases Option.some.inj (hx.symm.trans read_index)
      exact .usual .single
    rcases lt_or_ge i (firstBar t c p a b+17) with lo|hi
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le later
      rw [series_entry t c p a b R (by omega)] at hx
      exact .usual (Routine.series_ok _ (List.mem_of_getElem? hx))
    rcases lt_or_ge i (secondBar t c p a b) with lo|hi'
    · rcases post_at hi lo hx with ⟨_,rfl⟩|⟨_,_,rfl⟩|⟨lead,pos,rfl⟩
      · exact .usual .result
      · exact .usual .scalar
      exact .log A lead pos rfl
    obtain rfl|later := hi'.eq_or_lt
    · cases Option.some.inj (hx.symm.trans second_index)
      exact .usual (.sync (.inr rfl))
    obtain rfl|later := Nat.eq_or_lt_of_le later
    · cases Option.some.inj (hx.symm.trans index_read)
      exact .usual .single
    rcases lt_or_ge i (finalGroup R t c p a b) with lo|hi'
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le later
      rw [← List.getElem?_drop,pipeline_drop small] at hx
      unfold finalGroup at lo
      rw [List.getElem?_append_left (Nat.lt_of_add_lt_add_left lo)] at hx
      obtain ⟨_,_,site⟩ := strip_site hx
      exact .usual (strip_routine site)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi'
    rw [← List.getElem?_drop,final_drop small] at hx
    rcases j with _|_|_|j <;> simp at hx
    · subst x; exact .usual .wait
    · subst x; exact .out A rfl rfl
    subst x; exact .usual .finish

end Lachesis.FA4SplitContext.Combine
