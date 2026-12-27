import Kernels.AllReduce.Meet.Sites
import Kernels.AllReduce.Norm.Plan

/-! # Records outside the warp operations

Classify the two paths before using the values of their turn loads. The polls need a separate case because at this point their addresses are not yet known. -/

namespace Lachesis.AllReduce
open Front

def touches (r : Record) (l : Location) : Prop :=
  (∃ st ∈ r.own, ∃ a, Ev.acc a ∈ st ∧ l ∈ a.fp) ∨
    ∃ u ∈ r.unit, ∃ a ∈ u, l ∈ a.fp

namespace Meet

def otherCell (l : Location) : Bool :=
  match l.2 with
  | .meet .. | .bar .. => false
  | .byte name (some _) _ => name != warpName
  | _ => true

def otherEvent : Ev Location → Bool
  | .meet .. | .fail => false
  | .acc a => a.fp.all otherCell
  | _ => true

def other (r : Record) : Bool := r.own.all (·.all otherEvent) &&
  r.unit.all (·.all fun a => a.fp.all otherCell)

variable {S : Launches} {t : S.Thread} {rc : Record} {l : Location}

theorem other_cell (h : other rc) (hit : touches rc l) : otherCell l = true := by
  simp only [other,Bool.and_eq_true] at h
  obtain ⟨ho,hu⟩ := h
  rcases hit with ⟨st,hst,a,ha,hl⟩|⟨u,hs,a,ha,hl⟩
  · have he : a.fp.all otherCell = true :=
      List.all_eq_true.mp (List.all_eq_true.mp ho st hst) _ ha
    exact List.all_eq_true.mp he _ hl
  · exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hu _ hs) _ ha) _ hl

theorem other_ok (h : other rc) : Regular (S := S) t rc := by
  apply quiet
  intro st hs l x ins hm
  simp only [other,Bool.and_eq_true] at h
  have he := List.all_eq_true.mp (List.all_eq_true.mp h.1 st hs) _ hm
  exact Bool.false_ne_true he

theorem other_success (h : other rc) {k} (hit : Record.Has rc k .fail) : False := by
  simp only [other,Bool.and_eq_true] at h
  obtain ⟨st,hs,hf⟩ := hit.mem
  exact Bool.false_ne_true (List.all_eq_true.mp (List.all_eq_true.mp h.1 st hs) _ hf)

theorem quiet_ok (h : Poll.Quiet rc) : Regular (S := S) t rc := by
  apply quiet
  intro st hs l x ins hm
  rcases h.2 st hs _ hm with eq|⟨_,_,_,eq⟩ <;> contradiction

theorem entry_other {k i : Nat} (h : (i,rc) ∈ admission k) : other rc := by
  unfold admission at h
  split at h
  · contradiction
  · cases List.mem_singleton.mp h
    rfl

end Meet
end Lachesis.AllReduce
