import Proofs.FA4Clc.Matrix.Trace
import Proofs.FA4Clc.Paths.Visits

/-!
# Which matrix instructions belong to each loop visit

The softmax loop has a peel, a masked body and a plain body. A correction
may skip an entire rescaling, and the final reads may give way to stores
of zero. In these regions the preceding recorded instruction determines
the visit. All the multiplies, softmax transfers and warp barriers are
recorded directly.
-/

namespace Lachesis.FA4Clc.Proof.Matrix

open Front Flow Flow.Barriers
open FA4.Matrix (LaneOp Marker)
open Paths (Row mulPC rows recorder)
open FA4 (Point Profile Thread)

namespace Table

def base (r : Row) (peel masked plain : Nat) : Nat :=
  match r with
  | .peel => peel
  | .more true _ => masked
  | _ => plain

def key : Row → Bool
  | .peel | .more .. => true
  | _ => false

def edge (r : Row) (o : Bool) :=
  if o then (r matches .tail _) else r == .peel

def product (r : Row) (o : Bool) : List Nat :=
  if (if o then (r matches .more .. | .tail _) else key r) then
    Paths.multiplies o (edge r o)
  else []

def transfers (r : Row) (a : Nat) : List (Nat × FA4.Matrix.Lane) :=
  if a < 2 then
    if key r then (List.range 4).flatMap fun j =>
      [(base r 1451 2859 4273 + 17*j,⟨.score,a,j⟩),
       (base r 2647 4061 5014 + 9*j + (if j = 3 then 4 else 0),⟨.pack,a,j⟩)]
    else []
  else if a = 2 then
    [0,1].flatMap fun g =>
      match r with
      | .more .. => (List.range 8).flatMap fun j =>
        [(5416 + 230*g + 26*j + (if j = 0 then 0 else 1),⟨.rescaleLd,g,j⟩),
         (5416 + 230*g + 26*(j+1),⟨.rescaleSt,g,j⟩)]
      | .tail _ => (List.range 8).map fun j =>
        (5878 + 353*g + 84*(j/2) + 35*(j%2),⟨.drain,g,j⟩)
      | _ => []
  else []

def lookup (a pc : Nat) := (rows.flatMap (fun r => transfers r a)).lookup pc

def address (warp : Nat) (a : FA4.Matrix.Lane) :=
  2^16*(32*(warp%4)) + a.col

def access : Watch where
  sources
    | .tcLd _ _ _ a .. | .tcSt _ _ a .. => some [a]
    | _ => none
  allow warp pc _ vs := (lookup (warp/4) pc).all fun a => vs == [address warp a]

def before (pc : Nat) :=
  if 5415 ≤ pc ∧ pc ≤ 5627 then 5403
  else if 5645 ≤ pc ∧ pc ≤ 5857 then 5632
  else if 5877 ≤ pc ∧ pc ≤ 6166 then 5873
  else if 6230 ≤ pc ∧ pc ≤ 6519 then 6225
  else pc

def issued (i : Instr Nat) : Bool := i matches .mma .. | .tcLd .. | .tcSt ..

def possible (r : Row) (t pc : Nat) : Bool :=
  if t/32 = 12 then (product r false ++ product r true).contains pc
  else ((transfers r (t/128)).lookup pc).isSome

private def positions (d : KDecoded) :=
  d.body.zipIdx.filterMap fun ((_,i),pc) => if issued i then some pc else none

def program (d : KDecoded) :=
  let positions := positions d
  (positions.all fun pc => recorder.keep (before pc) && before pc ≤ pc) &&
  ((List.range 512).all fun t => [false,true].all fun won => rows.all fun r =>
    let ps := r.pcs t won
    (positions.all fun pc =>
      !(ps.any fun k => before pc ≤ k && k ≤ pc) || possible r t pc) &&
    (ps.all fun pc =>
      (pc != 1356 || r == .drain) &&
      (!(pc ∈ [2681,4095,5048]) || (key r && t/128 < 2 && pc == base r 2681 4095 5048))))

private theorem coverage : (decodeKernelText text).toOption.map program = some true := by
  native_decide

private theorem addresses : (decodeKernelText text).toOption.map (fun d =>
    access.sweep description.crew d.body 50000 description.control budget.liveness) = some true := by
  native_decide

variable {ℓ : KLaunch} {d : KDecoded} {q : Exec.Protocol.Schedule Cut Exec.Protocol.LocalWord Nat}
  {runs : Thread ℓ → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {t pc k : Nat} {won : Bool} {r : Row} {z : Instr Nat} {g : Guard Nat}

theorem observed (hd : decodeKernelText text = .ok d) (block : ℓ.block = (512,1,1)) (single : ℓ.cluster = (1,1,1))
    (checked : Checked d q) (hr : (ℓ.prog d).Runs runs) : access.Passes tape :=
  (Watch.certified (FA4.of_decode addresses hd)).passes (checked.blocks ℓ block single) checked.ready hr

private theorem member (h : d.body[pc]? = some (g,z)) (mat : issued z) :
    pc ∈ positions d := List.mem_filterMap.mpr
  ⟨((g,z),pc),List.mk_mem_zipIdx_iff_getElem?.mpr h,by simp [mat]⟩

variable (hd : decodeKernelText text = .ok d)
include hd

theorem start (h : d.body[pc]? = some (g,z)) (mat : issued z) :
    recorder.keep (before pc) ∧ before pc ≤ pc := by
  have fact := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (FA4.of_decode coverage hd)).1 _ (member h mat)
  exact ⟨(Bool.and_eq_true_iff.mp fact).1,of_decide_eq_true (Bool.and_eq_true_iff.mp fact).2⟩

theorem row (ht : t < 512) (hr : r ∈ rows) (hk : k ∈ r.pcs t won) :
    (∀ {pc g z}, d.body[pc]? = some (g,z) → issued z → before pc ≤ k → k ≤ pc → possible r t pc) ∧
    (k = 1356 → r = .drain) ∧
    (k ∈ [2681,4095,5048] → key r ∧ t/128 < 2 ∧ k = base r 2681 4095 5048) := by
  have all := (Bool.and_eq_true_iff.mp (FA4.of_decode coverage hd)).2
  obtain ⟨ops,endpoints⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp all t (List.mem_range.mpr ht)) won
      (by cases won <;> simp)) r hr)
  refine ⟨?_,?_⟩
  · intro pc g z line active lo hi
    have h := List.all_eq_true.mp ops _ (member line active)
    exact (Bool.or_eq_true_iff.mp h).resolve_left (by
      simp
      exact ⟨k,hk,lo,hi⟩)
  simpa [or_iff_not_imp_left,and_assoc] using List.all_eq_true.mp endpoints k hk

end Table
end Lachesis.FA4Clc.Proof.Matrix
