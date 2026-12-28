import Kernels.FA4Backward.Main.Route
import Kernels.FA4Backward.Main.BasicAvoid
import Kernels.FA4Backward.Main.ReduceExclude

/-! # All paths other than warp twelve avoid the handle

The only traffic at a protected place is a pair of visits to
barrier five in warps 0 through 11. Its second visit must be the
last action before exit. This classification concerns even those
actions that have not yet executed. -/

namespace Lachesis.Backward.Main
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace Handle

variable {l g : List Act} {i j : Nat} {a : Act}

def Separated (t : S.Thread) (l : List Act) :=
  ∀ ⦃i a⦄, l[i]? = some a → Outside t a ∨
    ∃ pc w, a = .barrier t pc 5 416 w ∧ tid t < 416 ∧
      i+2 ≤ l.length ∧ (w = false → i+2 = l.length)

theorem separated_empty (h : ∀ a ∈ l, Outside t a) : Separated t l :=
  fun _ _ e => .inl (h _ (List.mem_of_getElem? e))

theorem Separated.prepend (hg : Separated t g) (hl : ∀ a ∈ l, Outside t a) :
    Separated t (l++g) := by
  intro i a e
  by_cases lt : i < l.length
  · rw [List.getElem?_append_left lt] at e
    exact .inl (hl _ (List.mem_of_getElem? e))
  rw [List.getElem?_append_right (by omega)] at e
  rcases hg e with yes|⟨p,w,rfl,ht,len,last⟩
  · exact .inl yes
  refine .inr ⟨p,w,rfl,ht,by rw [List.length_append]; omega,?_⟩
  intro ew
  rw [List.length_append]
  have := last ew
  omega

private theorem joined {p q : Nat} (ht : tid t < 416) (mid : ∀ a ∈ g, Outside t a) :
    Separated t (.barrier t p 5 416 true ::
      (g ++ [.barrier t q 5 416 false,fixed exitRecord])) := by
  have last : Separated t [.barrier t q 5 416 false,fixed exitRecord] := by
    rintro (_|(_|j)) a e
    · obtain rfl := Option.some.inj e
      exact .inr ⟨q,false,rfl,ht,le_rfl,fun _ => rfl⟩
    · obtain rfl := Option.some.inj e
      exact .inl exit_outside
    simp at e
  rintro (_|i) a e
  · obtain rfl := Option.some.inj e
    exact .inr ⟨p,true,rfl,ht,by simp,by simp⟩
  rw [List.getElem?_cons_succ] at e
  rcases last.prepend mid e with h|⟨s,w,rfl,ht,le,end'⟩
  · exact .inl h
  rw [List.length_cons]
  refine .inr ⟨s,w,rfl,ht,by omega,?_⟩
  intro ew
  have := end' ew
  omega

theorem separated (h : Active D t) (hw : warp t ≠ 12) :
    Separated t (actions D t) := by
  have eq : actions D t = (prologue D t ++ [firstAction t]) ++ role D t := by
    rw [List.append_assoc]
    rfl
  rw [eq]
  refine Separated.prepend ?_ (fun a ha => (header_basic h a ha).outside h)
  unfold role
  split
  · rw [Reduce.program_eq]
    exact joined (by unfold warp at *; omega) (Reduce.outside h)
  split
  · rw [Compute.program_eq]
    exact joined (by unfold warp at *; omega) (Compute.outside h)
  split
  · exact separated_empty (append_outside (fun a ha => (Load.basic h a ha).outside h) (one_outside exit_outside))
  split
  · exact separated_empty (append_outside (fun a ha => (Relay.basic h a ha).outside h) (one_outside exit_outside))
  exact separated_empty (one_outside exit_outside)

theorem Separated.no_handle (sep : Separated t l) : Act.handle ∉ l := by
  intro hit
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hit
  rcases sep hi with out|⟨p,w,e,_⟩
  · have mem : (some 1,FA4Causal.sm (block t) 288) ∈ sharedBytes (block t) 288 4 :=
      mem_sharedBytes.mpr ⟨0,by decide,rfl⟩
    have avoid := out 0 (handleRead t (.num 0)) ⟨_,rfl⟩
    exact avoid.1 _ (.head _) _ (.head _) _ mem ⟨_,.inl mem⟩
  cases e

end Handle

theorem paths (D : Setup S) : Handle.Paths D (actions D) (finish D) where
  walk _ h := Main.walk h
  agree _ _ _ e := Main.agree D e
  issuer _ _ hw := issuer_front D hw
  others _ h hw := (Handle.separated h hw).no_handle

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.paths
