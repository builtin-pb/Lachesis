import Kernels.FA4Backward.Main.LoadReadStore4

/-! # Exact origin of every epilogue vector store -/

namespace Lachesis.Backward.Main.Final
open Front Setup Script

set_option maxRecDepth 16000
set_option maxHeartbeats 1100000

variable {S : Launches} {t : S.Thread} {D : Setup S} {s p pc n j : Nat} {x : Grad}
  {f g : List Act}

private def Placed (D : Setup S) (t : S.Thread) (n : Nat) (f : List Act) :=
  ∀ ⦃j p : Nat⦄, f[j]? = some (.store4 t p) →
    ∃ x s k, x ≠ Grad.q ∧ s < 2 ∧ k < 8 ∧ p = offset t x k ∧ n+j = atBurst D t x s+(k+2)

private theorem splice (l : Placed D t n f) (r : Placed D t (n+f.length) g) :
    Placed D t n (f++g) := by
  intro i p hit
  by_cases h : i < f.length
  · rw [List.getElem?_append_left h] at hit
    exact l hit
  rw [List.getElem?_append_right (by omega)] at hit
  rw [show n+i=n+f.length+(i-f.length) by omega]
  exact r hit

private theorem clear (free : ∀ p, Act.store4 t p ∉ f) : Placed D t n f :=
  fun _ p h => (free p (List.mem_of_getElem? h)).elim

private theorem write_loc (hit : (writes t x)[j]? = some (.store4 t p)) :
    j < 8 ∧ p = offset t x j := by
  have hj := (List.getElem?_eq_some_iff.mp hit).1
  simp only [writes,List.length_map,List.length_range] at hj
  rw [writes,List.getElem?_map,List.getElem?_range hj,Option.map_some] at hit
  exact ⟨hj,(store4_inj (Option.some.inj hit)).symm⟩

private theorem vectors (hx : x ≠ .q) (hs : s < 2) (hn : n = atBurst D t x s) :
    Placed D t n (burst t pc x s) := by
  intro k p hit
  cases k with
  | zero => exact (store4_check (Option.some.inj hit)).elim
  | succ k =>
    cases k with
    | zero => exact (store4_check (Option.some.inj hit)).elim
    | succ k =>
      rw [burst,List.getElem?_cons_succ,List.getElem?_cons_succ] at hit
      have pair := write_loc (x:=x) (j:=k) hit
      exact ⟨x,s,k,hx,hs,pair.1,pair.2,by omega⟩

theorem store_location (hit : (program D t)[n]? = some (.store4 t p)) :
    ∃ x s k, x ≠ Grad.q ∧ s < 2 ∧ k < 8 ∧ p = offset t x k ∧ n = atBurst D t x s+(k+2) := by
  suffices all : Placed D t 0 (program D t) by simpa only [Nat.zero_add] using all hit
  unfold program path
  refine splice ?_ (clear fun p => by simpa only [List.mem_singleton] using Ne.symm (store4_fixed (t:=t) (p:=p) exitRecord))
  refine splice ?_ (clear fun p => ?tail)
  refine splice ?_ (vectors (by decide) (by decide) ?k1)
  refine splice ?_ (clear fun p => ?kgap)
  refine splice ?_ (vectors (by decide) (by decide) ?k0)
  refine splice ?_ (clear fun p => ?between)
  refine splice ?_ (vectors (by decide) (by decide) ?v1)
  refine splice ?_ (clear fun p => ?vgap)
  refine splice (clear fun p => ?opening) (vectors (by decide) (by decide) ?v0)
  case tail =>
    simp only [k1,List.mem_append,not_or,List.mem_singleton]
    exact ⟨⟨absent_sync,absent_issue⟩,⟨absent_finish,Ne.symm (store4_fixed _)⟩,Ne.symm store4_check⟩
  case kgap =>
    simp only [k0,List.mem_append,not_or]
    exact ⟨⟨absent_sync,absent_issue⟩,absent_sync⟩
  case between =>
    simp only [v1,List.mem_append,not_or]
    exact ⟨⟨absent_sync,absent_issue⟩,absent_finish,absent_ready⟩
  case vgap =>
    simp only [v0,List.mem_append,not_or]
    exact ⟨⟨absent_sync,absent_issue⟩,absent_sync⟩
  case opening =>
    simp only [opening,List.mem_append,not_or]
    exact ⟨absent_release,absent_ready⟩
  all_goals simp only [atBurst,List.length_append,Nat.zero_add,reduceCtorEq,Nat.one_ne_zero,↓reduceIte]

end Lachesis.Backward.Main.Final
#print axioms Lachesis.Backward.Main.Final.store_location
