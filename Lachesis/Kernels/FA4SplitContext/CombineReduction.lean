import Kernels.FA4SplitContext.CombineBroadcast
import Kernels.FA4SplitContext.CombineLoop

/-! # The entire reduction between the logarithm copy and the ring loop

The three reply tables correspond to the log words and the two floating
reductions. The proposed integer replies are derived from the log table.
The only fact about its entries needed for the loop bound is padding.
-/

namespace Lachesis.FA4SplitContext
open Front Flow

namespace Combine
open Prepare

def indexBytes {S : Launches} (t : S.Thread) := localBytes t (4*(t.2.2.val/32)+1024) 4

def reduction {S : Launches} (t : S.Thread) (c : Call) (k : KLaunch) (r h : Nat)
    (log : Nat → Nat) (v u : Nat → Nat → Nat) :=
  let z := t.2.2.val
  let fp := localBytes t (4*slot (producer z)) 4
  let e := S.prog.env t
  let output := source c k .lse (4*c.logIndex r h 0) 4
  let answers := Result log v u e.lane
  barrier e 243 :: read 250 fp (log e.lane) ::
    (peakRounds e log v ++ (integerRounds e log ++ (sumRounds e log v u ++
      store 299 fp (fun w => ∃ l, answers l w) ::
      (leader z (write 304 (indexBytes t) (lastSplit log e.lane)) ++
       (leader z (store 322 output (fun l => ∃ w, answers l w)) ++
       [barrier e 323,read 324 (indexBytes t) (lastSplit log 0)])))))

end Combine

namespace History
open Combine Prepare
variable {c : Call} {S : Launches} {p f a : Launched} (H : History c S p f a)
  {t : S.Thread} {m n r h d : Nat} {tail : List (Entry (Option Nat × Loc))}
  (ht : t.1.val = 2)
include H ht

theorem combine_index :
    (S.prog.env t).bytes (.sp .shared) 4 4 (1024+4*(t.2.2.val/32)+1024) =
      some (indexBytes t) := by
  obtain ⟨lane,dyn⟩ := H.combine_thread ht
  rw [Nat.add_assoc]
  exact H.shared_bytes t (by decide) (by omega) (by decide) (by rw [dyn]; omega)

theorem combine_lse (hr : r < c.queries) (hh : h < 16) :
    (S.prog.env t).bytes (.sp .global) 4 4 (c.base .lse+4*c.logIndex r h 0) =
      some (source c p.ℓ .lse (4*c.logIndex r h 0) 4) ∧
    c.base .lse+4*c.logIndex r h 0 < 2^64 := by
  have bound : 4*c.logIndex r h 0+4 ≤ c.bytes .lse := by
    have le := Nat.mul_le_mul_right c.queries (show h+1 ≤ 16 from hh)
    rw [Nat.succ_mul] at le
    change _ ≤ 64*c.queries
    rw [Call.logIndex,Nat.mul_zero,Nat.zero_add]
    omega
  exact ⟨H.combine_word ht .lse rfl bound,Prepare.fits H.contract H.first_admits .lse (by omega)⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 10000 in
theorem combine_reduction (hr : r < c.queries) (hh : h < 16)
    (log : Nat → Nat) (v u : Nat → Nat → Nat)
    (bounded : ∀ i < 32, log i < 2^32) (pad : ∀ i < 32, d ≤ i → log i = FA4Causal.negInf)
    (next : Walk (S.prog.env t) n 325 (m+17)
      ((311,lastSplit log 0)::to_barrier c t.2.2.val 1024 r h) tail) :
    Walk (S.prog.env t) (n+82) 243 m (working c t.2.2.val 1024 r h)
      (reduction t c p.ℓ r h log v u ++ tail) := by
  have code := H.combine_text ht
  let e := S.prog.env t
  have lane := (H.combine_thread ht).1
  obtain ⟨writeLse,fitLse⟩ := H.combine_lse ht hr hh
  simp only [reduction,List.cons_append,List.nil_append,List.append_assoc]
  refine H.pull_log (n:=n+74) ht (bounded e.lane e.lane.isLt) ?_
  refine find_peak (n:=n+61) code bounded v ?_
  intro top top'
  refine choose_last (n:=n+49) code (combine_lane t) pad top ?_
  refine Combine.scale (n:=n+42) code ?_
  intro wt start scaled init
  refine sum_weights (n:=n+32) code top' scaled init u ?_
  intro s sum
  refine normalize (n:=n+26) code top' scaled sum ?_
  intro l w ans
  refine publish_weight (n:=n+20) (w:=w) (l:=l) code lane (by decide) (H.log_word ht)
    (H.combine_index ht) ⟨l,ans⟩ ?_
  refine publish_lse (n:=n+2) code hr hh H.contract.queries_le fitLse writeLse ⟨w,ans⟩ ?_
  refine sync (pc:=323) code (H.combine_peers ht).2 rfl rfl ?_
  refine Prepare.get (pc:=324) code rfl rfl ?_ (H.combine_index ht) (higher_lt ..) next
  exact address (x:=1024+4*(t.2.2.val/32)) rfl (by omega) (by omega)

end History
end Lachesis.FA4SplitContext

#print axioms Lachesis.FA4SplitContext.History.prefill
#print axioms Lachesis.FA4SplitContext.History.combine_reduction
