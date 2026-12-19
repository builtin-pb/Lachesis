import Proofs.FA4.Host
import Proofs.FA4Clc.Output.Statement

/-!
# Launching a causal tile grid on the forward host buffers

Keep the maps, allocation, query length, LSE strides and multiplier.
The logical key prefix may be shorter than its physical storage.
The CLC scheduler supplies the grid and the four section dividers.
-/

namespace Lachesis.FA4Clc

open Front
open FA4 (Host arg)

private def arguments (x : Host) (w n : Nat) : List Nat :=
  let pairs := x.nh * x.nb
  (FA4.launch {x with sk := n}).args.take 12 ++
    [0, 0, x.qBlocks, x.nh, 0, w, FA4.divider x.nh, 0, FA4.divider w, 0,
      FA4.divider (w * x.qBlocks), 0, FA4.divider (max (pairs % w) 1), 0, pairs / w, 0, 0, 0]

/-- One CTA per tile, with L2 sections of width `w`. The static host
record supplies the buffers. Parameter 1 passes the logical count `n`,
which can be zero even though the host maps have positive dimensions. -/
def grouped (x : Host) (w n : Nat) : KLaunch :=
  {FA4.launch x with grid := (x.qBlocks, x.nh, x.nb), args := arguments x w n}

variable {d : KDecoded}

variable {x : Host} {w n : Nat}

theorem grouped_map (hd : decodeKernelText text = .ok d) {i : Nat} (hi : i ∈ [5,6,7,8]) :
    FA4.mapAt (grouped x w n) d i = some (x.view i) := by
  rw [mapAt_eq hd]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl <;> rfl

theorem grouped_grid (hx : x.Range) (w n : Nat) :
    blocks (grouped x w n) = x.qBlocks ∧ heads (grouped x w n) = x.nh := by
  change x.qBlocks / 1 % 256^4 = _ ∧ x.nh / 1 % 256^4 = _
  rw [Nat.div_one,Nat.div_one]
  exact ⟨Nat.mod_eq_of_lt (by have := hx.rows_fit; omega),
    Nat.mod_eq_of_lt (by have := hx.head_lt; omega)⟩

theorem grouped_keys (hx : x.Range) (w : Nat) (hn : n ≤ x.sk) :
    FA4.Out.seqK (grouped x w n) = n := by
  change (n + 2^32 * (x.unused 1 % 256^12)) / 1 % 256^4 = _
  have := hx.keys.2
  omega

/-- The safety contract permits even a proper prefix of the grid along x.
The dividers and tensor dimensions still describe the full problem. -/
theorem prefix_contract {gx : Nat} (hd : decodeKernelText text = .ok d) (hx : x.Range) (hn : n ≤ x.sk)
    (nh : x.nh ≤ 65535) (nb : x.nb ≤ 65535) (hw : 0 < w) (fit : w*x.qBlocks < 2^32)
    (grid : 0 < gx ∧ gx ≤ x.qBlocks) :
    Contract {(grouped x w n) with grid := (gx,x.nh,x.nb)} d := by
  let ℓ := {(grouped x w n) with grid := (gx,x.nh,x.nb)}
  let pairs := x.nh*x.nb
  let last := max (pairs % w) 1
  have top : x.qBlocks < 2^31 := by have := hx.rows_fit; omega
  have hw' : w < 2^32 := (Nat.le_mul_of_pos_right w hx.blocks_pos).trans_lt fit
  have hlast : last < 2^32 := by unfold last; have := Nat.mod_lt pairs hw; omega
  have ht : x.qBlocks*pairs < 2^31 := by
    unfold pairs; rw [← Nat.mul_assoc]; exact hx.count_lt
  have hp := (Nat.div_le_self pairs w).trans_lt ((Nat.le_mul_of_pos_left pairs hx.blocks_pos).trans_lt ht)
  obtain ⟨block,heads⟩ := grouped_grid hx w n
  change blocks ℓ = x.qBlocks at block
  change FA4Clc.heads ℓ = x.nh at heads
  change Contract ℓ d
  have width : minor ℓ = w := by
    change w/1 % 256^4 = _
    rw [Nat.div_one]; exact Nat.mod_eq_of_lt hw'
  obtain ⟨a,ha⟩ := FA4.divider_of (ℓ:=ℓ) (i:=18) (pad:=0) rfl hx.heads_pos (by omega) (by decide)
  obtain ⟨b,hb⟩ := FA4.divider_of (ℓ:=ℓ) (i:=20) (pad:=0) rfl hw hw' (by decide)
  obtain ⟨c,hc⟩ := FA4.divider_of (ℓ:=ℓ) (i:=22) (pad:=0) rfl (Nat.mul_pos hw hx.blocks_pos) fit (by decide)
  obtain ⟨e,he⟩ := FA4.divider_of (ℓ:=ℓ) (i:=24) (d:=last) (pad:=0) rfl
    (by unfold last; omega) hlast (by decide)
  have hp' : FA4Clc.pairs ℓ = pairs := by unfold FA4Clc.pairs; rw [heads]; rfl
  refine ⟨?_,?_,?_,⟨ha,hb,hc,he⟩,?_⟩
  · rw [block,heads]
    refine hx.forward (grid:=(gx,x.nh,x.nb)) (args:=arguments x w n) ?_
      (fun hi => grouped_map (w:=w) (n:=n) hd hi) hx.seqQ_eq hx.lse_eq
    refine hx.admits_at (FA4.of_decode params_of hd) (FA4.of_decode no_globals hd)
      ⟨congrArg Prod.fst (FA4.of_decode dirs_of hd),(single_of hd).1⟩ (by decide)
      ⟨grid.1,grid.2.trans_lt top,hx.heads_pos,nh,hx.batches_pos,nb⟩ rfl ?_ fun i hi => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl|rfl|rfl|rfl <;> rfl
    have div {d : Nat} (h : 0 < d) (u : d < 2^32) : FA4.divider d < 256^12 :=
      (FA4.divider_spec h u 0 (by decide)).1
    have f₁ := div hx.heads_pos (by omega)
    have f₂ := div hw hw'
    have f₃ := div (Nat.mul_pos hw hx.blocks_pos) fit
    have f₄ := div (by unfold last; omega) hlast
    have old := hx.fits
    simp only [paramLayout,FA4.paramLayout,arguments,FA4.launch,List.map_cons,List.map_nil,
      List.take_succ_cons,List.take_zero,List.cons_append,List.nil_append,
      List.zip_cons_cons,List.zip_nil_left,List.forall_mem_cons,List.not_mem_nil,forall_false,
      implies_true,and_true] at old ⊢
    unfold last pairs at *
    repeat' apply And.intro
    all_goals omega
  · rw [block,heads]; exact ⟨grid.2,le_rfl⟩
  · rw [a,b,c,e,block,heads,width,hp']
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    change (pairs/w)/1 % 256^4 = pairs/w
    rw [Nat.div_one]; exact Nat.mod_eq_of_lt (by omega)
  · unfold tiles
    rw [block,hp']
    exact ht.le

/-- One CTA per tile. Grid dimensions y and z must fit the device.
A section's tile count must fit parameter 22. -/
theorem grouped_contract (hd : decodeKernelText text = .ok d) (hx : x.Range) (hn : n ≤ x.sk)
    (nh : x.nh ≤ 65535) (nb : x.nb ≤ 65535) (hw : 0 < w) (fit : w*x.qBlocks < 2^32) :
    Contract (grouped x w n) d :=
  prefix_contract hd hx hn nh nb hw fit ⟨hx.blocks_pos,le_rfl⟩

/-- A launch with a possibly padded key buffer meets the output shape
premises whenever the signed mask distances fit. -/
theorem grouped_shape (hd : decodeKernelText text = .ok d) (hx : x.Range) (w : Nat)
    (hn : n ≤ x.sk) (dist : x.sq + 128 ≤ n + 2^31) :
    Shape (grouped x w n) d := by
  obtain ⟨q,h⟩ := grouped_grid hx w n
  have nq : FA4.seqQ (grouped x w n) = x.sq := hx.seqQ_eq
  have nk := grouped_keys hx w hn
  refine ⟨⟨FA4.Out.Mapped.of_host (x:=x) (fun i hi => grouped_map hd hi) nq (nk.le.trans hn) h rfl,
    by rw [nq]; exact hx.rows.2,by rwa [nq,nk],by rw [nk]; exact hn.trans hx.keys.2⟩,?_,?_⟩
  · rw [q,h]; exact ⟨rfl,rfl⟩
  · rw [q,nq]; unfold Host.qBlocks; omega

#print axioms grouped_shape
#print axioms grouped_contract

end Lachesis.FA4Clc
