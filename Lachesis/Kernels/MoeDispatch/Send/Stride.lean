import Kernels.MoeDispatch.Send.Head
import Kernels.MoeDispatch.Send.Layout

/-! # Seven warps of activations and a warp of metadata

The lane chooses a payload and subtracts the number of preceding lanes.
The activations have a second vector 224 places later. Lanes above 241
take neither vector and still meet the block. -/

namespace Lachesis.Dispatch.Send
open Front Lachesis.Flow

def plane (u : Nat) := if u < 224 then 0 else if u < 238 then 1 else if u < 240 then 2 else 3

def firstLane (d : Nat) := if d = 0 then 0 else if d = 1 then 224 else if d = 2 then 238 else 240

def byteAt (u k : Nat) := (u-firstLane (plane u))*16 + 3584*k

structure Owns (d u k : Nat) : Prop where
  payload : d = plane u
  active : ¬241 < u
  bounds : k = 0 ∨ k = 1 ∧ ¬223 < u

theorem plane_lt (u : Nat) : plane u < 4 := by unfold plane; split_ifs <;> decide

variable {d u k b : Nat}

theorem Owns.offset (h : Owns d u k) :
    byteAt u k+16 ≤ width d ∧ byteAt u k % 16 = 0 := by
  obtain ⟨rfl,live,h⟩ := h
  unfold byteAt plane at *
  split_ifs at * <;> simp [firstLane,width,widths,List.getD_eq_getElem?_getD] <;> omega

theorem Owns.inverse (h : Owns d u k) (lo : byteAt u k ≤ b) (hi : b < byteAt u k+16) :
    u = firstLane d+b%3584/16 ∧ k = b/3584 := by
  obtain ⟨rfl,live,h⟩ := h
  unfold byteAt plane at *
  split_ifs at * <;> simp [firstLane] at * <;> omega

theorem covers (hd : d < 4) (hb : b < width d) :
    firstLane d+b%3584/16 < 256 ∧ Owns d (firstLane d+b%3584/16) (b/3584) := by
  interval_cases d <;> simp [width,widths,firstLane,List.getD_eq_getElem?_getD] at * <;>
    refine ⟨?_,?_,?_,?_⟩ <;> first | omega | unfold plane; split_ifs <;> omega

def laneStep (u : Nat) := if plane u = 0 ∨ plane u = 2 then 14 else if plane u = 1 then 16 else 15

def laneRegs (n r u z : Nat) : Regs :=
  [(225,u-firstLane (plane u)),(220,plane u)] ++ block n r u z

variable {S : Launches} {t : S.Thread} {good : Record → Prop}
    {T : Track (S.prog.env t) good} {n r z i m : Nat}

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

theorem assign (h : OfText (S.prog.env t) kernelText.line Site.kernelEnd 0) (hu : u < 256)
    (w : T.Walk i i 316 m (block n r u z) []) :
    T.Walk i (i+laneStep u) (if 241 < u then 353 else 337) m (laneRegs n r u z) [] := by
  have small : u < 2^32 := by omega
  have w := w.alu (ns := [u,224]) (w := ind (u < 224)) h rfl rfl rfl rfl rfl
    (by rw [a_ltu,Nat.mod_eq_of_lt small]; rfl)
  have w := w.alu (ns := [u,238]) (w := ind (u < 238)) h rfl rfl rfl rfl rfl
    (by rw [a_ltu,Nat.mod_eq_of_lt small]; rfl)
  have w := w.alu (ns := [u,240]) (w := ind (u < 240)) h rfl rfl rfl rfl rfl
    (by rw [a_ltu,Nat.mod_eq_of_lt small]; rfl)
  let a := if u < 240 then 2 else 3
  let b := if u < 238 then 1 else a
  have w := w.alu (ns := [2,3,ind (u < 240)]) (w := a) h rfl rfl rfl rfl rfl (a_sel_ind _ _)
  have w := w.alu (ns := [1,a,ind (u < 238)]) (w := b) h rfl rfl rfl rfl rfl (a_sel_ind _ _)
  have w := w.alu (ns := [0,b,ind (u < 224)]) (w := plane u) h rfl rfl rfl rfl rfl (a_sel_ind _ _)
  have w := w.keep ((220,plane u)::block n r u z)
    (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  have step : T.Walk i (i+(laneStep u-3)) 334 m
      ((223,(2^32-firstLane (plane u))%2^32)::(220,plane u)::block n r u z) [] := by
    have lt := plane_lt u
    unfold laneStep
    generalize plane u = d at w lt ⊢
    have w := w.alu (ns := [d,1]) (w := ind (1 < d)) h rfl rfl rfl rfl rfl
      (by interval_cases d <;> rfl)
    have w := w.branch (w := ind (1 < d)) h rfl rfl rfl
    rcases lt_or_ge 1 d with high|low
    · rw [ite_eq_right (ind_ne.mpr high)] at w
      have w := w.alu (ns := [d,2]) (w := ind (d=2)) h rfl rfl rfl rfl rfl
        (by interval_cases d <;> rfl)
      have w := w.branch (w := ind (d=2)) h rfl rfl rfl
      interval_cases d
      · have w := w.alu (ns := [4294967058]) (w := 4294967058) h rfl rfl rfl rfl rfl rfl
        exact w.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
      · have w := w.alu (ns := [4294967056]) (w := 4294967056) h rfl rfl rfl rfl rfl rfl
        have w := w.jump h rfl rfl
        exact w.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
    rw [ite_eq_left (ind_zero (not_lt.mpr low))] at w
    have w := w.alu (ns := [d,0]) (w := ind (d=0)) h rfl rfl rfl rfl rfl
      (by interval_cases d <;> rfl)
    have w := w.alu (ns := [d]) (w := d) h rfl rfl rfl rfl rfl rfl
    have w := w.branch (w := ind (d=0)) h rfl rfl rfl
    interval_cases d
    · exact w.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
    · have w := w.alu (ns := [4294967072]) (w := 4294967072) h rfl rfl rfl rfl rfl rfl
      have w := w.jump h rfl rfl
      exact w.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  let off := firstLane (plane u)
  have le : off ≤ u := by unfold off firstLane plane; split_ifs <;> omega
  have w := step.alu (ns := [(2^32-off)%2^32,u]) (w := u-off) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_add_mod]; omega)
  have w := w.alu (ns := [u,241]) (w := ind (241 < u)) h rfl rfl rfl rfl rfl
    (by rw [a_gtu,Nat.mod_eq_of_lt small]; rfl)
  have w := w.branch (w := ind (241 < u)) h rfl rfl rfl
  rw [show i+(laneStep u-3)+1+1+1 = i+laneStep u by unfold laneStep; split_ifs <;> omega,
    show (if ind (241 < u) = 0 then 336+1 else 353) = (if 241 < u then 353 else 337)
      by unfold ind; split <;> rfl] at w
  exact w.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.Dispatch.Send
#print axioms Lachesis.Dispatch.Send.assign
