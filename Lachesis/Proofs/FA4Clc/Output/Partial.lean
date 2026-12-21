import Proofs.FA4Clc.Output.Example
import Proofs.FA4Clc.Statement
import Proofs.Kit.Value.Observe

/-!
# What a partial grid omits

For a logical row that no grid position names, the output ownership
proof excludes every noninitial writer of an LSE byte. A two-tile
example checks the consequence for both an empty and a nonempty row.
-/

namespace Lachesis.FA4Clc

open Front Flow Flow.Barriers Exec.Protocol
open FA4 (Thread seqQ lseAt)
open FA4.Out (CompleteExecution seqK scale val input score κ attnL Values)
open Proof (observations Payload)
open Proof.Out (Point query head batch)
open Lachesis.Float (bf16 f32)

variable {ℓ : KLaunch} {d : KDecoded} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {i h b : Nat}

/-- Without a grid position naming this row, its four initialized LSE
bytes are still a final value, regardless of cancellation. -/
theorem omitted_lse (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (run : CompleteExecution ℓ d G) (adm : G.Admitted)
    (hi : i < seqQ ℓ) (hh : h < heads ℓ) (hb : b < batches ℓ)
    (miss : ∀ p : Point, Inside ℓ.grid p → query ℓ p = i/256 → head ℓ p = h → batch ℓ p = b → False)
    {ls : List Loc} (bytes : bytesAt ℓ (lseAt ℓ i h b) 4 = some ls)
    {y : Nat} (small : y < 2^32)
    (init : ∀ j < 4, ∀ l, ℓ.allocLoc 1 (lseAt ℓ i h b+j) = some l →
      ℓ.init d l = .num (y / 256^j % 256)) : Ends G ls y := by
  obtain ⟨runs,hr,_,he⟩ := run
  obtain ⟨_,name,tape,_,win,v,_,checked,_,inj,hn,A,_,T,-⟩ := observations hd hc hr he adm
  have len := (mapM_getElem? bytes).1.trans List.length_range
  refine returns_inits ?_ ?_ (by rw [len]; exact small) ?_
  · rintro e l ⟨hl,hw,hit,-⟩
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hl
    have hj' : j < 4 := len ▸ (List.getElem?_eq_some_iff.mp hj).1
    have loc := (mapM_getElem? bytes).2 j
    rw [List.getElem?_range hj',hj] at loc
    have val := init j hj' l loc
    refine ⟨j,hj,?_⟩
    by_cases hi' : G.IsInit e
    · obtain ⟨l',w,ev⟩ := hi'
      simp only [Exec.In,Exec.fp,ev,List.mem_singleton] at hit
      subst l'
      rw [ev,he.initial_value ev]; exact congrArg _ val
    obtain ⟨k,a,rfl⟩ := bytesAt.heap bytes hl
    rcases T.classify hd hc checked hr he inj hn A (Payload.heap _ _ _ _) hi' (.inr hw) hit with r|s
    · exact (r.no_write hw).elim
    have w := s.writer
    generalize name e = z at w
    cases w with
    | @scalar t n p u visit hu _ valid byte =>
      obtain ⟨j',hj'',loc'⟩ := byte
      have eq := allocLoc_inj loc' loc
      have hp := visit.inside T.stores
      obtain ⟨_,hh',hb',_⟩ := hc.bounds hp
      have := (hc.lse _ valid _ hh' _ hb').1
      have := (hc.lse _ hi _ hh _ hb).1
      obtain ⟨row,rh,rb⟩ := hc.lseDistinct _ valid _ hh' _ hb' _ hi _ hh _ hb (by omega)
      unfold Proof.Out.row at row
      exact (miss p hp (by omega) rh rb).elim
    | tensor _ _ _ byte =>
      obtain ⟨m,hm,_,box,_,_,atB,loc'⟩ := byte
      obtain rfl := allocLoc_inj loc loc'
      exact ((hc.lse _ hi _ hh _ hb).2.2 8 (by decide) m hm j hj' ⟨_,_,_,_,box,atB,rfl⟩).elim
  · intro j k l hj hk
    obtain ⟨_,rfl⟩ := List.getElem?_eq_some_iff.mp hj
    obtain ⟨_,eq⟩ := List.getElem?_eq_some_iff.mp hk
    exact ((List.Nodup.getElem_inj_iff (bytesAt.distinct bytes)).mp eq).symm
  · intro l hl
    obtain ⟨_,_,rfl⟩ := bytesAt.heap bytes hl
    rw [he.space]; rfl

private theorem one_key (hs : TileShape ℓ d) (hi : 1 < seqQ ℓ)
    (hk : kept ℓ 1 = 1) (sc : scale ℓ = 8557550 / 2^26)
    (Q : ∀ k < 128, input bf16 ℓ d 5 1 k 0 0 = 191 / 256)
    (K : ∀ k < 128, input bf16 ℓ d 6 0 k 0 0 = 191 / 256)
    (hu : κ bf16 (1/2^126) ℓ d (kept ℓ 1) 1 0 0 ≤ 16.33) (o : Nat) :
    ¬estimate ℓ d 1 0 0 0 o 0x3f3f3f3f := by
  let L := attnL bf16 ℓ d (kept ℓ 1) 1 0 0
  have large : 2 ≤ L := by
    have dot : score bf16 ℓ d 1 0 0 0 = 128 * ((191:ℝ) / 256 * (191/256)) := by
      unfold score
      apply Eq.trans (b := ∑ _ ∈ Finset.range 128, (191:ℝ) / 256 * (191/256))
      · apply Finset.sum_congr rfl
        intro k h
        rw [Q k (Finset.mem_range.mp h),K k (Finset.mem_range.mp h)]
      norm_num
    unfold L attnL
    rw [hk,Finset.sum_range_one,FA4.Out.weight,Real.log_rpow (by norm_num),sc,dot]
    linarith only [Real.log_two_gt_d9]
  have word : val f32 0x3f3f3f3f ≤ 1 := by
    norm_num [val,Float.Ex.toRat,
      show f32.ex false 0x3f3f3f3f = .num false 0xbf3f3f 1 (-24) from rfl]
  have hb : (visits ℓ 1 : ℝ) ≤ 8192 := by exact_mod_cast (hs.visit_bounds hi).2.1
  intro h
  unfold estimate at h
  dsimp only at h
  rw [ite_eq_right (by omega : kept ℓ 1 ≠ 0)] at h
  have low := (abs_le.mp (h (by linarith only [hu])).2.2.2).1
  change -(FA4.Out.logError _ _ + |L|/2^22) ≤ val f32 0x3f3f3f3f - L at low
  rw [FA4.Out.logError,abs_of_nonneg (by linarith only [large] : 0 ≤ L)] at low
  linarith only [word,large,hb,hu,low]

/-- At 257 queries, 256 keys, one head and one batch the sole CTA takes
the last query tile. Both the empty first row and the one-key second row
keep their initial LSE bytes. Neither satisfies the output conclusion,
despite a complete admitted run, valid tensors and in-budget data. -/
theorem partial_grid (hd : decodeKernelText text = .ok d) :
    ∃ ℓ, Contract ℓ d ∧ TileShape ℓ d ∧ Values bf16 ℓ d ∧ Realizable (ℓ.prog d) ∧
      ℓ.grid = (1,1,1) ∧ blocks ℓ = 2 ∧ heads ℓ = 1 ∧ seqQ ℓ = 257 ∧ seqK ℓ = 256 ∧
      kept ℓ 0 = 0 ∧ kept ℓ 1 = 1 ∧ κ bf16 (1/2^126) ℓ d (kept ℓ 1) 1 0 0 ≤ 16.33 ∧
      ∀ (E : Type) (G : Exec _ E), CompleteExecution ℓ d G → G.Admitted →
        ¬WithinAt ℓ d G 0 0 0 0 ∧ ¬WithinAt ℓ d G 1 0 0 0 := by
  obtain ⟨x,hx,keys,data,sq,sk,nh,nb,_,shape,hv,sc,inputs,units⟩ :=
    nonzero_inputs (sq:=257) (sk:=256) (nh:=1) (nb:=1) hd
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let ℓ := {(grouped x 1 256) with grid := (1,x.nh,x.nb)}
  have q : x.sq = 257 := hx.seqQ_eq.symm.trans sq
  have h : x.nh = 1 := (grouped_grid hx 1 256).2.symm.trans nh
  change x.nb = 1 at nb
  have count : x.qBlocks = 2 := by rw [FA4.Host.qBlocks,q]
  have hc : Contract ℓ d := prefix_contract hd hx keys (by omega) (by omega)
    (by decide) (by omega) (by omega)
  have blocks' : blocks ℓ = 2 := (grouped_grid hx 1 256).1.trans count
  have hs : TileShape ℓ d :=
    ⟨⟨⟨shape.swizzle⟩,shape.dimensions⟩,shape.signed,shape.distance,shape.keys⟩
  have values : Values bf16 ℓ d := ⟨hv.scale,hv.finite,hv.operands,hv.magnitude⟩
  change seqQ ℓ = 257 at sq
  change seqK ℓ = 256 at sk
  change heads ℓ = 1 at nh
  have grid : ℓ.grid = (1,1,1) := by change (1,x.nh,x.nb) = _; rw [h,nb]
  have hn : kept ℓ 0 = 0 := by rw [kept,sq,sk]; decide
  have hk : kept ℓ 1 = 1 := by rw [kept,sq,sk]; decide
  have hu : κ bf16 (1/2^126) ℓ d (kept ℓ 1) 1 0 0 ≤ 16.33 := units 1 (by decide) 0 (by decide) 0 (by decide)
  refine ⟨ℓ,hc,hs,values,complete hd hc,grid,blocks',nh,sq,sk,hn,hk,hu,?_⟩
  intro E G run adm
  have stays (r : Nat) (hr : r < 2) {ls : List Loc} (bytes : bytesAt ℓ (lseAt ℓ r 0 0) 4 = some ls) :
      Ends G ls 0x3f3f3f3f := by
    refine omitted_lse hd hc run adm (by omega) (by omega) (show 0 < batches ℓ by
      unfold batches; rw [grid]; decide) ?_ bytes (by decide) ?_
    · intro p hp row _ _
      rw [grid] at hp
      obtain rfl : p = (0,0,0) := by
        rcases p with ⟨a,b,c⟩
        change a < 1 ∧ b < 1 ∧ c < 1 at hp
        simp only [Prod.mk.injEq]
        omega
      simp [query,Proof.Out.strip,Proof.Out.flat,dec,blocks'] at row
      omega
    · intro j hj l loc
      obtain ⟨k,A,ha,low,high,rfl⟩ := allocLoc_byte loc
      have init := data A (List.mem_of_getElem? (show x.allocs[k]? = some A from ha))
        (lseAt ℓ r 0 0+j-A.base) (by omega)
      simp only [KLaunch.init,Loc.init,ha,Option.bind_some,init]
      interval_cases j <;> rfl
  constructor
  · rintro ⟨_,ls,_,bytes,o,_,z,_,_,endL,ok⟩
    have eq := (endL _).mp (stays 0 (by decide) bytes)
    rw [estimate] at ok
    rw [ite_eq_left hn] at ok
    exact (by decide : (0x3f3f3f3f:Nat) ≠ 0xff800000) (eq.trans ok.2.2)
  · rintro ⟨_,ls,_,bytes,o,_,z,_,_,endL,ok⟩
    obtain rfl := (endL _).mp (stays 1 (by decide) bytes)
    exact one_key hs (by omega) hk sc
      (fun k hk => inputs 5 (by decide) 1 (by decide) k hk 0 (by decide) 0 (by decide))
      (fun k hk => inputs 6 (by decide) 0 (by decide) k hk 0 (by decide) 0 (by decide)) hu o ok

#print axioms omitted_lse
#print axioms partial_grid

end Lachesis.FA4Clc
