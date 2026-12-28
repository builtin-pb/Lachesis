import Kernels.FA4SplitContext.CorrFeedIndex
import Kernels.FA4SplitContext.CorrFeedClear

/-! # Counting the correction turns at the lower probability word
Counts are lane-local. Neither sweep length nor predication of the
final stores need agree across warps. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Feed
open Front Flow Prepare Tile Block
open Soft.Feed (Clear Contact release_site)
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {t : S.Thread} {i j u pc s r : Nat}
  {xs ys : List (Entry Location)} {x : Entry Location}
  {place : Nat → Nat → Nat} {count : Nat}

def Located (place : Nat → Nat → Nat) (count i : Nat) (xs : List (Entry Location)) :=
  ∀ ⦃d x m r o⦄, xs[d]? = some x → x.shape m r → Contact r 0 o →
    ∃ u<2, ∃ j<count, i+d = place u j ∧ o=112+8*u ∧
      ∃ pc z, x=release pc (shared z o 8)

theorem Located.clear (none : ∀ x ∈ xs, Clear x) : Located place count i xs := by
  intro d x m r o get shape hit
  exact (none _ (List.mem_of_getElem? get) shape hit).elim

theorem Located.append (a : Located place count i xs) (b : Located place count (i+xs.length) ys) :
    Located place count i (xs++ys) := by
  intro d x m r o get shape hit
  by_cases lt : d<xs.length
  · rw [List.getElem?_append_left lt] at get
    exact a get shape hit
  rw [List.getElem?_append_right (by omega)] at get
  rw [show i+d=i+xs.length+(d-xs.length) by omega]
  exact b get shape hit

theorem Located.skip (h : Clear x) (b : Located place count (i+1) xs) : Located place count i (x::xs) :=
  append (xs:=[x]) (.clear (by simpa using h)) b

theorem Located.emit (hu : u<2) (hj : j<count) (at_ : i=place u j)
    (b : Located place count (i+1) xs) :
    Located place count i (release pc (shared s (112+8*u) 8)::xs) := by
  rintro (_|d) x m r o get shape hit
  · cases Option.some.inj get
    obtain ⟨_,rfl,_⟩ := release_site shape hit
    exact ⟨_,hu,j,hj,at_,rfl,_,_,rfl⟩
  rw [show i+(d+1)=i+1+d by omega]
  exact b get shape hit

theorem start (first : ∀ u, firstAt c f t u=place u 0) (pos : 0<count) :
    Located place count 0 (startup c f t (t.2.2.val/32) ++ lead c p t) := by
  refine .append (.clear Soft.Feed.setup_clear) ?_
  rw [Nat.zero_add]
  refine .skip .load (.skip .wg (.skip .named
    (.emit (u:=0) (by decide) pos (first 0)
      (.emit (u:=1) (by decide) pos (first 1) (.clear rest_clear)))))

theorem idle :
    Located (fun u _ => firstAt c f t u) 1 0 (standby c p f t) := by
  rw [standby,← List.append_assoc]
  exact .append (start (fun _ => rfl) (by decide))
    (.skip .named (.skip .endStep (.clear (by simp))))

variable (H B t)

theorem segment (lt : r<turns c B.b B.s) (hu : u<2) :
    Located (lowerAt H B t) (turns c B.b B.s+2)
      (cursor H B (B.roundIndex r u) t) (one t (factors H B t r) u) := by
  let j := turns c B.b B.s-1-r
  have hj : j<turns c B.b B.s := by unfold j; omega
  refine .append (.clear stage_clear) ?_
  refine .emit hu (j:=j+1) (by omega) ?_
    (.skip (high (by omega)) (.clear (by simp)))
  rw [lowerAt,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel]
  have move := Block.advance H B t r hu
  rw [one,List.length_append,signal,List.length_cons,List.length_cons,List.length_nil] at move
  rw [show 2*j+u=B.roundIndex r u from rfl,move]
  omega

theorem loop (le : j ≤ turns c B.b B.s) :
    Located (lowerAt H B t) (turns c B.b B.s+2)
      (cursor H B (2*(turns c B.b B.s-j)) t) (series t (factors H B t) j) := by
  induction j with
  | zero => exact .clear (by simp [series])
  | succ j ih =>
    have lt : j < turns c B.b B.s := le
    have at0 : B.roundIndex j 0 = 2*(turns c B.b B.s-(j+1)) := by unfold roundIndex; omega
    have at1 : B.roundIndex j 1 = B.roundIndex j 0+1 := rfl
    have at2 : 2*(turns c B.b B.s-j) = B.roundIndex j 1+1 := by unfold roundIndex; omega
    rw [series,← at0]
    refine .append (segment H B t lt (by decide)) ?_
    rw [← Block.advance H B t _ (by decide),← at1]
    refine .append (segment H B t lt (by decide)) ?_
    rw [← Block.advance H B t _ (by decide),← at2]
    exact ih lt.le

end Lachesis.FA4SplitContext.Corr.Fix.Feed
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Feed.loop
