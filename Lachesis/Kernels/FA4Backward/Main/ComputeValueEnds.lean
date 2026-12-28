import Kernels.FA4Backward.Main.ComputeValueSuffix

/-! # A cell visit in the allocator has a unique stage and lane -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Script Exec Alloc

set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

variable {S : Launches} {t : S.Thread} {H : History S} {e : H.E}
  {k j m pc x c r d i : Nat} {u : Told} {v : Pick}
  {y : Ev Place} {b : Bool}

private theorem off : (some 1,.cell c r d) ∉ sharedBytes x 288 4 := by
  intro h
  obtain ⟨_,_,eq⟩ := mem_sharedBytes.mp h
  simp [FA4Causal.sm_eq] at eq

theorem granted
    (hx : ((sync t m pc x false u (grant t m u v) b).own[k]?).bind (·[j]?) = some y)
    (hit : (some 1,.cell c r d) ∈ y.fp) :
    lane t = 0 ∧ block t = c/2*2 ∧ k = 3 ∧ j = 0 ∧
    y = .acc ⟨cells (block t) ++ cells (block t+1),.rmw .weak (.alloc (v.num 0) 16) none (u.own 4)⟩ := by
  obtain ⟨a,rfl,h⟩ := suffix hx hit
  by_cases lead : lane t = 0
  case neg =>
    have miss : Miss c r d (grant t m u v) := by
      simp [grant,lead,Miss,Ev.fp,Slots.slot_eq]
    exact (miss.elim h hit).elim
  by_cases odd : block t%2 = 1
  · have miss : Miss c r d (grant t m u v) := by
      simp [grant,lead,odd,Miss,hand,Ev.fp,Slots.slot_eq,off]
    exact (miss.elim h hit).elim
  cases a with
  | zero =>
    cases j with
    | zero =>
      simp [grant,lead,odd] at h
      subst y
      simp [Ev.fp,word] at hit
    | succ j => simp [grant,lead,odd] at h
  | succ a =>
    cases a with
    | zero =>
      cases j with
      | succ j => simp [grant,lead,odd] at h
      | zero =>
        simp [grant,lead,odd] at h
        subst y
        refine ⟨lead,?_,rfl,rfl,rfl⟩
        simp only [Ev.fp,List.mem_append,mem_cells] at hit
        rcases hit with ⟨_,_,_,_,eq⟩|⟨_,_,_,_,eq⟩ <;> cases eq <;> omega
    | succ a =>
      have miss : Miss c r d ((grant t m u v).drop 2) := by
        unfold grant
        dsimp only
        simp only [lead,odd,↓reduceIte]; split <;>
          simp [Miss,Ev.fp,Slots.slot_eq,hand,off]
      apply False.elim
      apply miss.elim (k:=a) (j:=j) _ hit
      rw [List.getElem?_drop,show 2+a = a.succ.succ by omega]
      exact h

theorem freed_at
    (hx : ((sync t m pc x false u (free t m u v) b).own[k]?).bind (·[j]?) = some y)
    (hit : (some 1,.cell c r d) ∈ y.fp) :
    lane t = 0 ∧ block t = c ∧ k = 2 ∧ j = 1 ∧
    y = .acc ⟨cells (block t),.rmw .weak (.dealloc (block t%2) 0 16) none (u.own 3)⟩ := by
  obtain ⟨a,rfl,h⟩ := suffix hx hit
  by_cases lead : lane t = 0
  case neg =>
    have miss : Miss c r d (free t m u v) := by
      unfold free
      dsimp only
      simp only [lead,↓reduceIte]; split <;> simp [Miss,word,Ev.fp]
    exact (miss.elim h hit).elim
  cases a with
  | succ a =>
    have miss : Miss c r d ((free t m u v).drop 1) := by
      unfold free
      dsimp only
      simp only [lead,↓reduceIte]; split <;> simp [Miss,word,Ev.fp]
    apply False.elim
    apply miss.elim (k:=a) (j:=j) _ hit
    rw [List.getElem?_drop,show 1+a = a.succ by omega]
    exact h
  | zero =>
    cases j with
    | zero =>
      simp [free,lead] at h
      subst y
      simp [Ev.fp,word] at hit
    | succ j =>
      cases j with
      | succ j => simp [free,lead] at h
      | zero =>
        simp [free,lead] at h
        subst y
        refine ⟨lead,?_,rfl,rfl,rfl⟩
        simp only [Ev.fp,mem_cells] at hit
        obtain ⟨_,_,_,_,eq⟩ := hit
        cases eq
        rfl

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.granted
#print axioms Lachesis.Backward.Main.Tensor.freed_at
