import Kernels.GemmFp4.CellsSpan

/-! # Footprints of each of the eight units of a factor copy -/
namespace Lachesis.GemmFp4
open Front Static Warp Flow
set_option maxHeartbeats 650000
set_option maxRecDepth 8000

variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc} {u : Nat}
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

private theorem indexed (sd : Nat → Side Loc) {k : Nat} {c : Side Loc} {q v : Nat}
    (hk : k < 8) (hz : ([sd 0,sd 1].flatMap fun c => CpShape.s32x128b.copies.map (c,·)).zipIdx[k]? = some ((c,q),v)) :
    c = sd (k/4) ∧ q = k%4 ∧ v = k := by
  simp only [List.getElem?_zipIdx] at hz
  obtain ⟨z,hz,eq⟩ := Option.map_eq_some_iff.mp hz
  cases eq
  have : ([sd 0,sd 1].flatMap fun c => CpShape.s32x128b.copies.map (c,·)) =
    [(sd 0,0),(sd 0,1),(sd 0,2),(sd 0,3),(sd 1,0),(sd 1,1),(sd 1,2),(sd 1,3)] := rfl
  rw [this] at hz
  interval_cases k <;> cases hz <;> exact ⟨rfl,rfl,rfl⟩


private theorem unroll {env : Env Reg Loc} {sd : Nat → Side Loc} {dc : Desc} {d lo : Nat}
    (sides : env.sides = some [sd 0, sd 1]) (lookup : Desc.of (descOf 16392 lo) = some dc)
    (run : Took env s (GemmFp4.factor d lo) r z) :
    r.own = [List.replicate 8 (.issue (.tcCp true))] ∧ r.unit.length = 8 ∧ ∀ {k : Nat} {us : List (Access Loc Nat .unit)}, r.unit[k]? = some us →
    k < 8 ∧ ∃ ls cs v,
    ((CpShape.s32x128b.words.mapM fun (r,j) => do
      let (w,a) ← (sd (k/4)).sh (env.window + dc.address false 4 r j); env.bytes w 4 4 a).map List.flatten) = some ls ∧
    (((CpShape.s32x128b.words.map fun (r,j) => tmemAt (tmemAt d 0 0) (CpShape.s32x128b.lane (k%4) r) j).mapM (env.locate (.sp .tmem) 1)).bind fun ls => ls.mapM (sd (k/4)).tm) = some cs ∧
    us = [feed ls .src v,⟨cs,.copy 0⟩] := by
  obtain ⟨told,pick,step⟩ := run
  simp only [GemmFp4.factor,Instr.step,sides,TState.val,lookup,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at step
  obtain ⟨_,size,us',hus,rfl,_⟩ := step
  obtain ⟨len,each⟩ := Front.mapM_getElem? hus
  have len : us'.length = 8 := by rw [len,List.length_zipIdx]; rfl
  refine ⟨by simp only [List.map_const',len]; rfl,len,fun {k us} hu => ?_⟩
  have hk : k < 8 := (List.getElem?_eq_some_iff.mp hu).1.trans_eq len
  change us'[k]? = some us at hu
  rw [← each k] at hu
  obtain ⟨⟨⟨c,q⟩,v⟩,hz,e⟩ := Option.bind_eq_some_iff.mp hu
  obtain ⟨sq,cq,vq⟩ := indexed sd hk hz
  subst c q v
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at e
  obtain ⟨ls,hls,ms,hms,cs,hcs,rfl⟩ := e
  exact ⟨hk,ls,cs,told.unit k 0,hls,Option.bind_eq_some_iff.mpr ⟨ms,hms,hcs⟩,rfl⟩

/-- **A unit of a copy, access by access.** -/
theorem Contract.copy_list (h : Contract ℓ text.program) {i f : Nat} (hf : f < 12) (run : Took Eₜ s (GemmFp4.factor (464 + 4 * f) (fillFrom (i % 5) f)) r z) :
    r.own = [List.replicate 8 (.issue (.tcCp true))] ∧ r.unit.length = 8 ∧ ∀ {k : Nat} {us : List (Access Loc Nat .unit)}, r.unit[k]? = some us →
      k < 8 ∧ ∃ x, us = [feed (chunkAt (2 * pair t + k / 4) (chunkOf (i % 5) f)) .src x,⟨chunkCells (2 * pair t + k / 4) (k % 4) (464 + 4 * f),.copy 0⟩] := by
  have five : i % 5 < 5 := Nat.mod_lt _ (by decide)
  have fits : chunkOf (i % 5) f % 4 = 0 ∧ chunkOf (i % 5) f + 512 ≤ 228352 := by unfold chunkOf bufSA bufSB; split <;> [omega; (split <;> omega)]
  obtain ⟨dc,hdc',ok⟩ := (Option.any_eq_true _ _).mp (chunks_lie _ five _ hf)
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨w,s'⟩,start⟩ := ok
  obtain ⟨own,len,each⟩ := unroll (sd := side t) (h.sides t) hdc' run
  refine ⟨own,len,fun {k us} hu => ?_⟩
  obtain ⟨hk,ls,cs,v,hls,hcs,rfl⟩ := each hu
  obtain ⟨src,dst⟩ := h.chunk_at (t := t) (q := k / 4) (w := k % 4) (col := 464 + 4 * f) ⟨w,s',start⟩ fits.1 fits.2 (by omega) (Nat.mod_lt _ (by decide)) (by omega)
  cases Option.some.inj (src.symm.trans hls)
  cases Option.some.inj (dst.symm.trans hcs)
  exact ⟨hk,v,rfl⟩

/-- **The eight units of a copy of factors.** -/
theorem Contract.copies_units (h : Contract ℓ text.program) {i f : Nat} (hf : f < 12) (run : Took Eₜ s (GemmFp4.factor (464 + 4 * f) (fillFrom (i % 5) f)) r z) :
    r.own = [List.replicate 8 (.issue (.tcCp true))] ∧ r.unit.length = 8 ∧ ∀ (k : Nat) u, r.unit[k]? = some u →
      ∃ src v dst, u = [⟨src,.read .weak (.feed .src) v⟩,⟨dst,.copy 0⟩] ∧ (∀ l ∈ src, ∃ o, Spans (i % 5) o 1 ∧ l = octet (2 * pair t + k / 4) o) ∧
        Covers dst (2 * pair t + k / 4) fun a b => a / 32 = k % 4 ∧ 464 + 4 * f ≤ b ∧ b < 464 + 4 * f + 4 := by
  obtain ⟨own,eight,each⟩ := h.copy_list hf run
  refine ⟨own,eight,fun k u hu => ?_⟩
  obtain ⟨hk,v,rfl⟩ := each hu
  refine ⟨_,v,_,rfl,fun l hl => ?_,covers_chunk (Nat.mod_lt _ (by decide))⟩
  simp only [chunkAt,List.mem_flatMap,List.mem_map,List.mem_range] at hl
  obtain ⟨r,hr,c,hc,rfl⟩ := hl
  exact ⟨_,by unfold Spans chunkOf bufA bufB bufSA bufSB; split <;> [omega; (split <;> omega)],rfl⟩

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Contract.copy_list
