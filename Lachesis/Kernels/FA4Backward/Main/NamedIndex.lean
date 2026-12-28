import Kernels.FA4Backward.Main.NamedFoot
import Kernels.FA4Backward.Main.NamedRoles

/-! # Locating the pair of cluster instructions

Their PCs occur once in the script, even across a branch or an
arbitrary number of role iterations. This gives action indices that
can be transported to record indices by any embedding of the script. -/

namespace Lachesis.Backward.Main.Cluster
open Front Setup Script

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {S : Launches} {D : Setup S} {t : S.Thread} {a : Act} {p i j k : Nat}

private def checkedPC : Point → Option Nat
  | .check pc 0 => some pc
  | _ => none

private def mark (a : Act) : Option Nat := (point a).bind checkedPC

open Init in
private theorem nodup (D : Setup S) (t : S.Thread) :
    ((prologue D t).filterMap mark).Nodup := by
  have eq : (prologue D t).filterMap mark =
      ((prologue D t).filterMap point).filterMap checkedPC := by
    rw [List.filterMap_filterMap]
    rfl
  rw [eq]
  simp only [prologue,headerActs,loader,Init.program,Init.init,Init.meeting,Init.seeds,List.filterMap_append,
    gate_points,List.filterMap_cons,List.filterMap_nil,picked,fixed,elect,together,point,ite_self]
  split_ifs <;> simp only [List.filterMap_cons,List.filterMap_nil,List.filterMap_append,point,checkedPC] <;> decide

private theorem same {b : Act} {l : List Act} (nd : (l.filterMap mark).Nodup)
    (hi : l[i]? = some a) (hj : l[j]? = some b)
    (ha : mark a = some p) (hb : mark b = some p) : i = j := by
  induction l generalizing i j with
  | nil => cases hi
  | cons x xs ih =>
    have tail : (xs.filterMap mark).Nodup := by
      cases hx : mark x <;> simp only [List.filterMap_cons,hx] at nd
      · exact nd
      exact (List.nodup_cons.mp nd).2
    have miss (e : mark x = some p) : p ∉ xs.filterMap mark := by
      rw [List.filterMap_cons,e] at nd
      exact (List.nodup_cons.mp nd).1
    cases i <;> cases j
    · rfl
    · cases hi
      exact (miss ha (List.mem_filterMap.mpr ⟨b,List.mem_of_getElem? hj,hb⟩)).elim
    · cases hj
      exact (miss hb (List.mem_filterMap.mpr ⟨a,List.mem_of_getElem? hi,ha⟩)).elim
    exact congrArg Nat.succ (ih tail hi hj)

def code (_ : Nat) := 129

theorem listed (hp : p ∈ codes) : ∃ k < 1, p = code k ∨ p = code k+1 := by
  exact ⟨0,by decide,by simpa [codes,code] using hp⟩

private theorem before (hp : p ∈ codes)
    (atI : (actions D t)[i]? = some a) (name : point a = some (.check p 0)) :
    (prologue D t)[i]? = some a := by
  have bound : p ≤ 130 := by
    simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega
  rw [actions] at atI
  by_cases ht : i < (prologue D t).length
  · rwa [List.getElem?_append_left ht] at atI
  rw [List.getElem?_append_right (by omega)] at atI
  rcases List.mem_cons.mp (List.mem_of_getElem? atI) with rfl|mem
  · simp only [firstAction,together,point,Option.some.injEq,Point.check.injEq] at name
    unfold regPC at name
    split_ifs at name <;> omega
  exact (no_return D t (.inl (by omega)) (List.mem_filterMap.mpr ⟨_,mem,name⟩)).elim

def emit (t : S.Thread) (k : Nat) := together t (code k) false (send t k .relaxed)
def take (t : S.Thread) (k : Nat) := together t (code k+1) false (recv t k)

open Init in
private theorem pair_in (D : Setup S) (t : S.Thread) (hk : k < 1) :
    emit t k ∈ prologue D t ∧ take t k ∈ prologue D t := by
  obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
  simp [prologue,Init.program,Init.meeting,emit,take,code]

noncomputable def actionIndex (D : Setup S) (t : S.Thread) (a : Act) : Nat := by
  classical
  exact if h : a ∈ prologue D t then Classical.choose (List.mem_iff_getElem?.mp h) else 0

private theorem at_index (ha : a ∈ prologue D t) :
    (prologue D t)[actionIndex D t a]? = some a := by
  classical
  rw [actionIndex,dif_pos ha]
  exact Classical.choose_spec (List.mem_iff_getElem?.mp ha)

private theorem selected {b : Act} (hp : p ∈ codes) (atI : (actions D t)[i]? = some a)
    (name : point a = some (.check p 0)) (hb : b ∈ prologue D t)
    (name' : point b = some (.check p 0)) : i = actionIndex D t b ∧ a = b := by
  have a' := before hp atI name
  have b' := at_index hb
  have eq := same (p:=p) (nodup D t) a' b' (by rw [mark,name]; rfl) (by rw [mark,name']; rfl)
  rw [eq] at a'
  exact ⟨eq,Option.some.inj (a'.symm.trans b')⟩

theorem identify (hp : p ∈ codes) (atI : (actions D t)[i]? = some a)
    (name : point a = some (.check p 0)) :
    ∃ k < 1, (i = actionIndex D t (emit t k) ∧ a = emit t k) ∨
             (i = actionIndex D t (take t k) ∧ a = take t k) := by
  obtain ⟨k,hk,hp'⟩ := listed hp
  refine ⟨k,hk,?_⟩
  rcases hp' with rfl|rfl
  · exact .inl (selected hp atI name (pair_in D t hk).1 rfl)
  exact .inr (selected hp atI name (pair_in D t hk).2 rfl)

theorem pair_present (D : Setup S) (t : S.Thread) (hk : k < 1) :
    (actions D t)[actionIndex D t (emit t k)]? = some (emit t k) ∧
    (actions D t)[actionIndex D t (take t k)]? = some (take t k) := by
  obtain ⟨ha,hb⟩ := pair_in D t hk
  have incl {a : Act} (h : a ∈ prologue D t) :
      (actions D t)[actionIndex D t a]? = some a := by
    have eq := at_index h
    rwa [actions,List.getElem?_append_left (List.getElem?_eq_some_iff.mp eq).1]
  exact ⟨incl ha,incl hb⟩

end Lachesis.Backward.Main.Cluster
#print axioms Lachesis.Backward.Main.Cluster.identify
#print axioms Lachesis.Backward.Main.Cluster.pair_present
