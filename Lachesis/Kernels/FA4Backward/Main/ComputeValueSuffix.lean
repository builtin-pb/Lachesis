import Kernels.FA4Backward.Main.ComputeValueGates
import Kernels.FA4Backward.Main.TrafficCell

/-! # Identify tensor cells in the suffix of a warp meeting -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Script Exec

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

variable {S : Launches} {t : S.Thread} {H : History S} {e : H.E}
  {k j m pc x c r d i : Nat} {u : Told} {v : Pick}
  {y : Ev Place} {s : List (List (Ev Place))} {b : Bool}

def Miss (c r d : Nat) (s : List (List (Ev Place))) :=
  ∀ st ∈ s, ∀ y ∈ st, (some 1,.cell c r d) ∉ y.fp

theorem Miss.elim (off : Miss c r d s)
    (hx : (s[k]?).bind (·[j]?) = some y) (hit : (some 1,.cell c r d) ∈ y.fp) : False := by
  obtain ⟨_,h₁,h₂⟩ := Option.bind_eq_some_iff.mp hx
  exact off _ (List.mem_of_getElem? h₁) _ (List.mem_of_getElem? h₂) hit

theorem suffix
    (hx : ((sync t m pc x false u s b).own[k]?).bind (·[j]?) = some y)
    (hit : (some 1,.cell c r d) ∈ y.fp) :
    ∃ a, k = 2+a ∧ (s[a]?).bind (·[j]?) = some y := by
  unfold sync at hx
  dsimp only at hx
  split at hx
  · by_cases lt : k < 2
    · rw [List.getElem?_append_left (by exact lt)] at hx
      have miss : Miss c r d (syncEvs (S.prog.env t) {pc:=pc,meets:=m} full x false u) := by
        simp [Miss,syncEvs,Ev.fp,meetEv,Slots.slot_eq]
      exact (miss.elim hx hit).elim
    rw [List.getElem?_append_right (by exact Nat.le_of_not_gt lt)] at hx
    exact ⟨k-2,by omega,hx⟩
  have miss : Miss c r d [[meetEv (S.prog.env t) {pc:=pc,meets:=m} full x u.ins],[.fail]] := by
    simp [Miss,Ev.fp,meetEv,Slots.slot_eq]
  exact (miss.elim hx hit).elim

theorem own_hit (hit : H.X.In e (some 1,.cell c r d))
    (ev : H.X.ev e = .own t (t,i) k y) : (some 1,.cell c r d) ∈ y.fp := by
  have one : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone (some 1,.cell c r d) :=
    inferInstance
  rw [In,fp_own ev] at hit
  exact one.mem.mp hit

theorem unit_hit {o : H.E} {a : Lachesis.Access Place H.E .unit}
    (hit : H.X.In e (some 1,.cell c r d))
    (ev : H.X.ev e = .unit o a) : (some 1,.cell c r d) ∈ a.fp := by
  have one : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone (some 1,.cell c r d) :=
    inferInstance
  rw [In,fp_unit ev] at hit
  exact one.mem.mp hit

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.suffix
