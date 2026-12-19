import Proofs.FA4Clc.Output.InputPlan
import Proofs.FA4Clc.Output.InputRing

/-!
# The input word delivered to the matrix warp

The signed origin belongs to the transfer. The same proof applies to
a V column once its byte index has been transposed.
-/

namespace Lachesis.FA4Clc.Proof

open Front Flow Flow.Barriers Exec.Protocol
open FA4 (Thread Profile)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t s : Thread ℓ} {i h a j k u n r q pos : Nat} {b : Input.Batch w} {m : Block w}
  {e y : E} {o : Bool} {v : Val} {op : AsyncOperand} {ls : List Loc}

open Input
open FA4 (mapAt mbFp)
open FA4.Out (address initByte word16 box_byte assemble supply)
open FA4.Matrix (tileBytes kMajor)

def Input.Batch.addr (b : Batch w) (d : KDecoded) (i h a r k : Nat) :=
  (mapAt ℓ d b.src.idx).bind (address · k (b.origin i+r) h a)

namespace TileRun
variable (H : TileRun w f tape G)
include H

theorem locate (t : Thread ℓ) (n : Nat) (hn : n < 232448) :
    (ℓ.env d t.1 t.2).locate (.sp .shared) 1 (1024+n) = some (FA4.shared t.1 n) := by
  have hx := Footprints.locate (c:=t.1.val) (t:=t.2.val) (a:=1024+n) (al:=1)
    H.matrix.space (.inl rfl) (by change 1024 ≤ _; omega) (by change _ < 1024+232448; omega)
      (by unfold PTX.ctaSharedWindow; omega) (Nat.mod_one _) (Nat.mod_one _)
  simpa only [Out.storage,Nat.add_sub_cancel_left] using! hx

private theorem copied {src dst fill : List Loc} {x z : Val} {off : Nat}
    (R : AtRow w b.i i h a) (home : s.1 = w.home) (warp : s.2.val/32 = 14) (won : f.wins s)
    (hg : (runs s)[n]? = some (tileRec src dst (mbFp s.1 off) fill 16384 x z))
    (hp : f.pos s n = b.load (j/4))
    (hj : j < 8) (hr : r < 128) (hk : k < 16) (hq : q < 2) :
    ∃ sh, (tileBytes s.1 (kMajor b.base j) false)[32*r+2*k+q]? = some (FA4.shared s.1 sh) ∧
      match b.addr d i h a r (16*j+k) with
      | some addr => ∃ p : Nat, dst[p]? = some (FA4.shared s.1 sh) ∧
        ∃ l, src[p]? = some l ∧ ℓ.allocLoc 1 (addr+q) = some l
      | none => FA4.shared s.1 sh ∈ fill := by
  have hit := (List.getElem?_eq_some_iff.mp hg).1
  obtain ⟨sd,ss,cs,mb,line,vd,vm,vc⟩ := load_operands H R home warp won (by omega : j/4 < 2) hit hp
  obtain ⟨_,step⟩ := Flow.took (e:=(ℓ.prog d).env s) (s:=(tape s).st n) line rfl ((tape s).fault_free hit) ((tape s).step hg)
  obtain ⟨map,ps,found,bytes,pair⟩ := step_cpTile_byte step
  rw [vc,vd] at bytes
  have hm := vm.trans found
  have mem := List.mem_append_left [8] b.src.idx_mem
  obtain ⟨map',hm',ht⟩ := H.contract.maps _ mem
  obtain rfl : map' = map := Option.some.inj (hm'.symm.trans hm)
  refine box_byte (t:=s) ht (H.shape.swizzle _ mem _ hm) hm bytes ?_ ?_ b.bounds.2
    (H.locate s) hj hr hk hq
  · intro g v l hv hl
    have heap : Tiles.HeapOnly d := (Out.storage_eq H.decode H.contract.cluster H.contract.smem).2
    cases g <;> simpa only [KLaunch.prog,heap.address] using! pair hv hl
  · unfold Batch.base
    split <;> simp only [FA4.Matrix.qBase,FA4.Matrix.kvBase] <;> omega

theorem sample (R : AtRow w b.i i h a) (get : Consume f G t b m o u y e)
    (he : G.ev e = .unit y ⟨ls,.read .weak (.feed op) v⟩)
    (index : ∀ q < 2, ls[2*pos+q]? = (tileBytes t.1 (kMajor b.base j) false)[32*r+2*k+q]?)
    (hj : j < 8) (hr : r < 128) (hk : k < 16) :
    v.part 16 pos = some (match b.addr d i h a r (16*j+k) with
      | some addr => initByte ℓ d addr + 256 * initByte ℓ d (addr+1)
      | none => 0) := by
  obtain ⟨t₀,ht,ht'⟩ := H.matrix.lane 448 (by decide)
  obtain ⟨s,⟨home,warp,won⟩,-⟩ := f.unique t₀
  rw [ht] at home
  rw [ht'] at warp
  have hu : j/4 < 2 := by omega
  have reach := H.reached home (H.stats.input.site (b.loader home warp won hu).1).1
  obtain ⟨_,check⟩ := H.checked
  obtain ⟨n,r₀,hg,hp,idx,hidx,off,src,dst,fill,x,z,rfl,perm,fromMap⟩ :=
    H.stats.input.at_load H.decode H.contract check H.run home warp won hu reach
  have reads : G.Reads e := by simp [Exec.Reads,Exec.acc?,he,Op.reads]
  have hit := (List.getElem?_eq_some_iff.mp hg).1
  refine assemble (addr:=b.addr d i h a r (16*j+k)) H.matrix.admitted H.valid he (fun q hq => ?_)
    fun a ha => by obtain ⟨_,_,hx⟩ := get.ev; simp [he,ha] at hx
  obtain ⟨sh,hslot,orig⟩ := H.copied R home warp won hg hp hj hr hk hq
  have fp : (G.fp e)[2*pos+q]? = some (FA4.shared s.1 sh) := by
    rw [Exec.fp,he,index q hq,get.home,← home]
    exact hslot
  refine supply H.matrix.events H.matrix.admitted H.valid H.stable hg fp orig
    (fun hr => FA4.Staging.input_read hidx hr fromMap) ?_ ?_
  · intro x j rd hj hw initial dest
    have F := fill_copy (b:=b) home warp won hu ⟨n,_,hit,hp,hj⟩ (by simp [Exec.asyncOp,hj]) hw initial perm
    exact H.stage_rf F get dest (List.mem_of_getElem? fp) reads
  intro x j hj hw dest
  have F := fill_zero (d:=d) (b:=b) home warp won hu ⟨n,_,hit,hp,hj⟩ (by simp [Exec.asyncOp,hj]) hw perm
  exact H.stage_rf F get dest (List.mem_of_getElem? fp) reads

#print axioms sample
end TileRun
end Lachesis.FA4Clc.Proof
