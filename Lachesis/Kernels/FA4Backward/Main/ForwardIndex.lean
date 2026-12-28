import Kernels.FA4Backward.Main.ForwardPC

/-! # Script positions of all three allocator visits -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Warp

set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

variable {S : Launches} {D : Setup S} {t : S.Thread} {i j pc : Nat} {a : Act}
  {x : Point} {f : List Act}

def atTake (D : Setup S) (t : S.Thread) := (prologue D t).length+1

def atStop (D : Setup S) (t : S.Thread) :=
  atTake D t + 3 + (Issuer.leg D t).length

def atFree (D : Setup S) (t : S.Thread) := atStop D t + 8

private theorem miss (o : OtherPC f) (ha : f[i]? = some a) (hp : point a = some x)
    (hx : ordinaryPC x = false) : False := by
  have h := List.all_eq_true.mp o _ (List.mem_filterMap.mpr ⟨a,List.mem_of_getElem? ha,hp⟩)
  cases h.symm.trans hx

private theorem path (D : Setup S) (hw : warp t = 12) :
    actions D t = (prologue D t ++ [firstAction t]) ++
      (Issuer.start t ++ (Issuer.leg D t ++ (Issuer.close t ++ [fixed exitRecord]))) := by
  rw [issuer_path D hw,Issuer.program]
  simp only [List.append_assoc,List.cons_append,List.nil_append]

theorem take_at (D : Setup S) (hw : warp t = 12) :
    (actions D t)[atTake D t]? = some (.alloc t) := by
  rw [path D hw,List.getElem?_append_right (by simp [atTake]),atTake,
    List.length_append,List.length_singleton,Nat.sub_self]
  rfl

theorem identify (ha : (actions D t)[i]? = some a) (hp : point a = some x)
    (hx : ordinaryPC x = false) :
    warp t = 12 ∧
     ((i = atTake D t ∧ a = .alloc t ∧ Named.line x = 761) ∨
      (i = atStop D t ∧ a = .relinquish t ∧ Named.line x = 1595) ∨
      (i = atFree D t ∧ a = .dealloc t ∧ Named.line x = 1609)) := by
  have hw : warp t = 12 := by
    by_contra no
    rw [actions,← List.singleton_append,← List.append_assoc] at ha
    exact miss ((common D t).append (others D no)) ha hp hx
  refine ⟨hw,?_⟩
  rw [path D hw] at ha
  have beginAt : (prologue D t ++ [firstAction t]).length = atTake D t := by
    simp [atTake]
  have hit : (Issuer.start t ++ (Issuer.leg D t ++ (Issuer.close t ++
      [fixed exitRecord])))[i-atTake D t]? = some a := by
    by_cases lt : i < (prologue D t ++ [firstAction t]).length
    · rw [List.getElem?_append_left lt] at ha
      exact (miss (common D t) ha hp hx).elim
    rwa [List.getElem?_append_right (by omega),beginAt] at ha
  have base : atTake D t ≤ i := by
    by_contra! lt
    rw [List.getElem?_append_left (by omega)] at ha
    exact miss (common D t) ha hp hx
  have len : (Issuer.start t).length = 3 := rfl
  by_cases first : i-atTake D t < 3
  · rw [List.getElem?_append_left (by omega)] at hit
    rcases (show i-atTake D t = 0 ∨ i-atTake D t = 1 ∨ i-atTake D t = 2 by omega) with eq|eq|eq
    all_goals
      rw [eq] at hit
      simp only [Issuer.start,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at hit
      subst a
    · cases hp; exact .inl ⟨by omega,rfl,rfl⟩
    · cases hp; cases hx
    cases hp
  rw [List.getElem?_append_right (by omega),len] at hit
  by_cases mid : i-atTake D t-3 < (Issuer.leg D t).length
  · rw [List.getElem?_append_left mid] at hit
    exact (miss (Issuer.leg_late D t).ordinary hit hp hx).elim
  rw [List.getElem?_append_right (by omega)] at hit
  have last : atStop D t = atTake D t + 3 + (Issuer.leg D t).length := rfl
  rcases hk : i-atTake D t-3-(Issuer.leg D t).length with _|_|_|_|_|_|_|_|_|_|k
  all_goals rw [hk] at hit
  all_goals cases hit
  all_goals cases hp
  all_goals cases hx
  · exact .inr (.inl ⟨by omega,rfl,rfl⟩)
  exact .inr (.inr ⟨by unfold atFree; omega,rfl,rfl⟩)

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.identify
