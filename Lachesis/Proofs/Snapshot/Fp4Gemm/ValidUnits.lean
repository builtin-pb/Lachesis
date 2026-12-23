import Proofs.Snapshot.Fp4Gemm.ValidCalls
import Proofs.Snapshot.Fp4Gemm.CellsCalls

/-! # What the units access

The calls that start a unit and pay no mbarrier: a strip's store, a copy of factors, a multiply and a load of Tensor Memory. The rows
and boxes they name lie in the buffers, which begin past the mbarriers; the cells are the pair's. -/
namespace Lachesis.Fp4.Valid
open Front Static Project Warp Flow

variable {ℓ : KLaunch} {t : Thread ℓ} {p : Nat} {s z : State} {r : StepOut Loc}
local notation "Eₜ" => Prog.env (ℓ.prog program) t

/-- What each access of a unit is, where the thread's own events are issues alone. -/
theorem worked (line : p ∉ [379,643,645]) {us : List (List (Access Loc Nat .unit))} {op : AsyncOp} {n : Nat}
    (hu : ∀ u ∈ us, ∀ a ∈ u, Moved a ∧ ∀ s, a.op = .copy s → ∃ b v, u[s]? = some b ∧ b.op = .read .weak (.feed .src) v) :
    Kinds t p ⟨[List.replicate n (.issue op)],us⟩ :=
  ⟨fun {k j a} h => by rcases k with _ | k <;> simp [List.getElem?_replicate] at h,fun u m => ⟨line,fun a ha => ⟨.moved (hu u m a ha).1,(hu u m a ha).2⟩⟩⟩

/-- A byte of the buffers. -/
theorem buffer_soft {u o : Nat} (h : 104 ≤ o) : Soft (octet u o) := fun g : _ < 104 => by omega

section
variable (h : Host ℓ) (line : p ∉ [379,643,645])
include h line

/-- The store of a strip from its stage. -/
theorem store_kind {i x y : Nat} (hi : i < 4) (run : Took Eₜ s (.cpBulk (.sp .global) (.sp .shared) (.imm 4398049394688) (.imm (place (rank t) (stagedAt i)))
      (.tile [[.imm x,.imm y]]) none none false) r z) : Kinds t p r := by
  have look := h.maps'.2.2.2.2
  have st : stagedAt i % 512 = 0 ∧ 104 ≤ stagedAt i ∧ stagedAt i + 8192 ≤ 228352 := by unfold stagedAt; omega
  obtain ⟨c,step⟩ := run
  obtain ⟨m,ps,ls,ld,v,hm,hps,hs,hd,rfl,_⟩ := step_cpTileStore (by change (ℓ.maps.lookup 4398049394688).isSome; rw [look]; rfl) step
  obtain rfl := Option.some.inj (look.symm.trans hm)
  refine worked line (n := 1) fun u hu a ha => ?_
  obtain rfl := List.mem_singleton.mp hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · refine ⟨⟨rfl,.inl ⟨fun l hl => ?_,nofun,nofun⟩⟩,nofun⟩
    obtain ⟨q,hq,e⟩ := mapM_mem hs _ hl
    obtain ⟨x,hx,e'⟩ := List.mem_filterMap.mp hq
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp e'
    obtain ⟨j,hj,rfl⟩ := ((output_lays (by change place (rank t) (stagedAt i) % 512 = 0; unfold place; omega)).mem hps).mp hx
    change (Eₜ).locate (.sp .shared) 1 (place (rank t) (stagedAt i) + j) = _ at e
    rw [place_add,h.located .own (by omega) (Nat.mod_one _) (Nat.mod_one _)] at e
    exact Option.some.inj e ▸ buffer_soft (by omega)
  · refine ⟨⟨rfl,.inl ⟨fun l hl => ?_,nofun,nofun⟩⟩,fun s e => by cases e; exact ⟨_,_,rfl,rfl⟩⟩
    obtain ⟨_,_,e⟩ := mapM_mem hd _ hl
    exact global_soft e

/-- Scale factors, from the ring to both CTAs' cells. -/
theorem factor_kind {i q : Nat} (hq : q < 12) (run : Took Eₜ s (factor (464 + 4 * q) (fillFrom (i % 5) q)) r z) : Kinds t p r := by
  have five : i % 5 < 5 := Nat.mod_lt _ (by decide)
  obtain ⟨own,_,each⟩ := h.copies_units hq run
  obtain ⟨_,us⟩ := r
  cases own
  refine worked line fun u hu a ha => ?_
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hu
  obtain ⟨src,v,dst,rfl,out,cells⟩ := each k u hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · exact ⟨⟨rfl,.inl ⟨fun l hl => by obtain ⟨o,g,rfl⟩ := out l hl; have := g.inside five; exact buffer_soft (by omega),nofun,nofun⟩⟩,nofun⟩
  · exact ⟨⟨rfl,.inr ⟨fun l hl => have ⟨_,_,e,_⟩ := (cells l).mp hl; ⟨_,_,_,e⟩,nofun⟩⟩,fun s e => by cases e; exact ⟨_,_,rfl,rfl⟩⟩

theorem multiply_kind {i k j sa sb acc : Nat} (hk : k < 5) (hj : j < 4) (ha : sa + 4 ≤ 512) (hb : sb + 8 ≤ 512) (run : Took Eₜ s (Fp4.multiply i k j sa sb acc) r z) :
    Kinds t p r := by
  obtain ⟨own,_,each⟩ := h.multiply_units hk hj ha hb run
  obtain ⟨_,us⟩ := r
  cases own
  refine worked line fun u hu a ha => ?_
  obtain ⟨q,hq⟩ := List.mem_iff_getElem?.mp hu
  have cell {u' : Nat} {P : Nat → Nat → Prop} (c : Covers a.fp u' P) : ∀ l ∈ a.fp, Cell l := fun l hl => have ⟨_,_,e,_⟩ := (c l).mp hl; ⟨_,_,_,e⟩
  obtain ⟨_,op⟩ := a
  rcases (each q u hq).2.2.2 _ ha with ⟨⟨_,rfl⟩,_,_,out⟩ | ⟨⟨_,rfl⟩ | ⟨_,_,rfl⟩,c⟩ | ⟨⟨_,rfl⟩,c⟩
  · exact ⟨⟨rfl,.inl ⟨fun l hl => by obtain ⟨o,g,rfl⟩ := out l hl; have := g.inside hk; exact buffer_soft (by omega),nofun,nofun⟩⟩,nofun⟩
  · exact ⟨⟨rfl,.inr ⟨cell c,nofun⟩⟩,nofun⟩
  · exact ⟨⟨rfl,.inr ⟨cell c,nofun⟩⟩,nofun⟩
  · exact ⟨⟨rfl,.inr ⟨c.elim cell cell,nofun⟩⟩,nofun⟩

omit h in
theorem tcload_kind {ds : List Nat} {a : Nat} (good : z.fault = false) (run : Took Eₜ s (.tcLd .s32x32b false ds (.imm a) 0 0) r z) : Kinds t p r := by
  obtain ⟨⟨mt,cs⟩,step⟩ := id run
  obtain ⟨_,ha,ls,found,_⟩ := tcLdStep_cases step
  cases Option.some.inj ha
  obtain ⟨mt,cs,_,_,rfl,_⟩ := Shape.fetch good found run
  refine ⟨Kinds.own (r := ⟨_,[]⟩) (by by_stage),fun u hu => ⟨line,fun a ha => ?_⟩⟩
  obtain rfl := List.mem_singleton.mp hu
  obtain ⟨⟨l,c⟩,m,rfl⟩ := List.mem_map.mp ha
  refine ⟨.moved ⟨rfl,.inr ⟨fun l' hl => ?_,nofun⟩⟩,nofun⟩
  obtain rfl := List.mem_singleton.mp hl
  obtain ⟨_,_,e⟩ := mapM_mem found _ (List.of_mem_zip m).1
  split at e
  · exact ⟨_,_,_,tmem_cell e⟩
  · cases e
end

end Lachesis.Fp4.Valid
