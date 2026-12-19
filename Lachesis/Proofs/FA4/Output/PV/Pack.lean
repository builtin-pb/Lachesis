import Proofs.FA4.Output.Soft
import Proofs.FA4.Output.PV.Lane
import Proofs.Kit.Value.Registers.Store

/-!
# The two f16 values in each stored P word

The compiler packs pairs of conversion words together in a 64-bit register
and splits them again. Trace the sources of the stores back to the actual
conversion results, pinned by their occurrence numbers on the softmax path.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front (KLaunch KDecoded Loc decodeKernelText)
open Lachesis.Flow
open Lachesis.FA4.Matrix
open Lachesis.Flow.Origin (occurrences result)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {c : Nat} {b : Block ℓ c} {x : ThreadTape d runs t}
  {i k n old prev m a sum w : Nat} {S P : Nat → Nat} {cs : List Line}

namespace Softmax

private def storeAt (p : Bool) (j : Nat) : Nat :=
  (Lane.mk .pack 0 j).pc (!p).toNat - first p

def source (op : Conversions) (cs : List Line) (k : Nat) : Origin :=
  let v := fun u => result cs (Graph.cvt op cs u)
  .part (pair (v (2*(k/2))) (v (2*(k/2)+1))) (32*(k%2)) 32

def packing (op : Conversions) (cs : List Line) (store : Nat → Nat) : Bool :=
  let keep := Std.HashSet.ofList (occurrences cs op.instruction)
  let t := Origin.tables keep.contains cs
  (List.range 64).all fun k => Origin.stores cs t (store (k/16)) (k%16) (source op cs k)

private theorem packing_ok (hd : decodeKernelText text = .ok d) (p : Bool) : packing casts (code d p) (storeAt p) := by
  have h : (decodeKernelText text).toOption.map (fun d =>
      [false,true].all (fun p => packing casts (code d p) (storeAt p))) = some true := by native_decide
  rw [hd] at h
  exact List.all_eq_true.mp (Option.some.inj h) p (by cases p <;> simp)

variable {op : Conversions}

private theorem converted {lo hi v : Nat} (h : Consumed op x i cs k lo hi)
    (h' : Origin.Gives x i (result cs (Graph.cvt op cs k)) v) :
    op.instruction.gives [hi,lo] v := by
  obtain ⟨as,r,v',hl,-,hr,hg⟩ := h
  simp only [Origin.result,hl,Option.map_some,Option.getD_some,Warp.writesOf,List.headD_cons,
    Origin.gives_source,TState.val,← Nat.add_assoc,hr,Option.some.injEq] at h'
  exact h' ▸ hg

theorem from_source {v : Nat} (hk : k < 64)
    (h : ∀ u < 64, Consumed op x i cs u (P (2*u)) (P (2*u+1)))
    (hv : Origin.Gives x i (source op cs k) v) :
    ∃ y, op.instruction.gives [P (2*k+1),P (2*k)] y ∧ v % 2^32 = y % 2^32 := by
  obtain ⟨_,he,rfl⟩ := Origin.gives_part.mp hv
  obtain ⟨lo,hi,hl,hh,rfl⟩ := he.pack
  rcases Nat.mod_two_eq_zero_or_one k with ho|ho
  · rw [show 2*(k/2) = k by omega] at hl
    refine ⟨_,converted (h k hk) hl,?_⟩
    rw [ho]
    unfold bits cat
    omega
  · rw [show 2*(k/2)+1 = k by omega] at hh
    refine ⟨_,converted (h k hk) hh,?_⟩
    rw [ho]
    unfold bits cat
    omega

/-- The very conversion in the P32 invariant supplies each store. -/
theorem Computed.pack (h : Computed b f x i S old prev m a n sum w P)
    (v : Visit b f x i) (H : History d f G) (hb : Matrix.Soft b t) (hk : k < 64) :
    ∃ y q e, convert.gives [P (2*k+1),P (2*k)] y ∧
      Touch f G t (b.lane .pack (k/16)) q e ∧
      Move f G t q e b (k/16) .pack (t.2.val%128) (64+128*b.g+k) ∧
      G.ev e = .unit q ⟨[Loc.cell c (t.2.val%128) (64+128*b.g+k)],.write .weak (y%2^32)⟩ := by
  let j := k/16
  have hj : j < 4 := by unfold j; omega
  let u := storeAt (b.z == 0) j
  have hu : u ≤ width (b.z == 0) ∧ b.atKey (first (b.z == 0)+u) = b.lane .pack j := by
    by_cases hz : b.z = 0 <;>
      simp [u,storeAt,first,width,warpPC,Block.atKey,Block.lane,Lane.site,Lane.pc,hz] <;>
      split_ifs <;> omega
  have hp := (v.atPos _ hu.1).trans hu.2
  have hr := List.getElem?_eq_getElem (lt_of_le_of_lt (Nat.add_le_add_left hu.1 i) v.before)
  obtain ⟨-,-,hc,hn,hw⟩ := b.valid_pack hb.group hj
  have hp' := hb.pack hj
  obtain ⟨q,e,z,hz,he,ht,hi⟩ :=
    H.lane_write hp' hw (by rw [hn]; omega : k%16 < _) hr hp
  have hs := packing_ok H.book.input.decode (b.z == 0)
  unfold packing at hs
  obtain ⟨p,hp,rfl⟩ := v.path.tc_store (List.all_eq_true.mp hs k (List.mem_range.mpr hk)) hr hz
  obtain ⟨y,hy,hz⟩ := from_source hk (fun u hu => (h.p32 u hu).2) hp
  rw [hb.cta,hc,show 128*b.g+64+16*j+k%16 = 64+128*b.g+k by unfold j; omega,hz] at he
  refine ⟨y,q,e,hy,ht,⟨hb.cta,rfl,⟨b.hz,b.hg,hb.group,hj⟩,hp',ht.1,⟨ht.edge.2,hi⟩,?_,?_⟩,he⟩
  · simp [Exec.operand?,Exec.acc?,he,Op.operand?,LaneOp.write]
  · simp [Lane.col,Lane.n]
    omega

#print axioms Computed.pack

end Softmax
end Lachesis.FA4.Out
