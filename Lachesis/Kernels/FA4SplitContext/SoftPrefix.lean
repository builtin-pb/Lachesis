import Kernels.FA4SplitContext.SoftTable
import Kernels.FA4SplitContext.SoftRoles
import Kernels.FA4SplitContext.W15CountRank

/-! # Header through the scan and conditional predecessor exchange -/

namespace Lachesis.FA4SplitContext.Soft
open Front Flow Prepare Tile
open W15 (Script)
open Dispatch (Location Record)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {H : History c S p f a}
  {w b n k : Nat} {z : State} {xs : List (Entry Location)} {P : Combine.Path H t xs z k}

private theorem before (i : Nat) (hi : i < 9) :
    (calendar c w b n).site (setupCount w+i) = (introduction c b i).1 ∧
    (calendar c w b n).value (setupCount w+i) = (introduction c b i).2 := by
  have h : i < launched b n := by unfold launched; split_ifs <;> omega
  simp only [calendar,scan_part h,and_self]

variable (F : Frame H) (D : W15.Domains H) (ht : t.1.val = 1)
include ht F D

theorem scan_script :
    Script H t (calendar c w b n) (setupCount w+9) (setupCount w)
      (scan (S.prog.env t) c t.2.2.val (some 1,.wg t.2.1.val (t.2.2.val/128))
        (words c p.ℓ) (params t)) := by
  have at_ := before (c:=c) (w:=w) (b:=b) (n:=n)
  refine .load (W15.fixed H ht (.inr (.inl ⟨rfl,rfl⟩))) ?_
  refine .step (.adjust (at_ 0 (by decide)).1 (at_ 0 (by decide)).2) ?_
  refine .step (.named (at_ 1 (by decide)).1 (at_ 1 (by decide)).2) ?_
  refine (W15.scans F D ht (K:=calendar c w b n) (m:=setupCount w+2)
    (.soft t.2.2.val) (at_ 2 (by decide)).1 (at_ 2 (by decide)).2).append ?_
  refine .load (W15.fixed H ht (.inl ⟨rfl,rfl⟩)) ?_
  refine .step (.shfl (at_ 3 (by decide)).1 (at_ 3 (by decide)).2) ?_
  refine .step (.shfl (at_ 4 (by decide)).1 (at_ 4 (by decide)).2) ?_
  refine .step (.shfl (at_ 5 (by decide)).1 (at_ 5 (by decide)).2) ?_
  refine .step (.shfl (at_ 6 (by decide)).1 (at_ 6 (by decide)).2) ?_
  refine .step (.shfl (at_ 7 (by decide)).1 (at_ 7 (by decide)).2) ?_
  exact .step (.shfl (at_ 8 (by decide)).1 (at_ 8 (by decide)).2) .nil

theorem initial_guide (warp : t.2.2.val/32=w) :
    Guide P (calendar c w b n) 0 0 (initialScan c p f t) ∧
      meetings (initialScan c p f t) = setupCount w+9 := by
  rw [initialScan,warp]
  have first := (setup_script H ht w).total
  have next := scan_script F D ht (w:=w) (b:=b) (n:=n)
  constructor
  · refine Guide.append (.startup H ht w (fun _ h => first_part h)) ?_
    rw [first]
    exact .of_script trivial next
  rw [W15.meetings_append,show meetings (startup c f t w) = setupCount w by simpa using first]
  exact next.total

omit F D in
theorem choice_script (H : History c S p f a) (pos : 0 < n) :
    Script H t (calendar c w b n) (origin w b n) (setupCount w+9)
      (choices (S.prog.env t) c (params t) b) := by
  have at_ (i : Nat) (hi : i < 12 + if b = 0 then 0 else 1) :
      (calendar c w b n).site (setupCount w+i) = (introduction c b i).1 ∧
      (calendar c w b n).value (setupCount w+i) = (introduction c b i).2 := by
    have h : i < launched b n := by rw [launched,if_neg pos.ne']; exact hi
    simp only [calendar,scan_part h,and_self]
  rw [origin,launched,if_neg pos.ne']
  refine .step (.shfl (at_ 9 (by omega)).1 (at_ 9 (by omega)).2) ?_
  cases b
  · refine .load (W15.fixed H ht (.inr (.inr ⟨rfl,rfl⟩))) ?_
    exact .step (.shfl (at_ 10 (by decide)).1 (at_ 10 (by decide)).2)
      (.step (.shfl (at_ 11 (by decide)).1 (at_ 11 (by decide)).2) .nil)
  refine .step (.shfl (at_ 10 (by omega)).1 (at_ 10 (by omega)).2) ?_
  refine .load (W15.fixed H ht (.inr (.inr ⟨rfl,rfl⟩))) ?_
  exact .step (.shfl (at_ 11 (by omega)).1 (at_ 11 (by omega)).2)
    (.step (.shfl (at_ 12 (by simp)).1 (at_ 12 (by simp)).2) .nil)

end Lachesis.FA4SplitContext.Soft

#print axioms Lachesis.FA4SplitContext.Soft.initial_guide
