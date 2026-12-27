import Kernels.GemmFp4.Pair
import Kernels.GemmFp4.Boxes

/-! # The matrix unit's calls have a step

The multiply is block-scaled and spans the pair: each CTA's unit reads its 128 rows of `A`, both CTAs' halves of `B` and its own
scale factors, and writes 128 lanes by 256 columns. A copy of factors puts 32 rows of 16 bytes in each of the 4 warps' lanes of
both CTAs. -/
namespace Lachesis.GemmFp4
open Front Static Flow
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

section
variable {L : Type} {e : Env Nat L} {s : State} {k : MmaKind} {d a b i en : Src Nat} {o : Nat} {aT : Option Nat}
  {ms : List (Src Nat)} {sc : Option ((Src Nat × Nat) × (Src Nat × Nat))} {x : Mma} {ss : List (Side L)}

theorem multiplies (hs : e.sides = some ss) (hx : e.mmaOf s k d o a aT b i ms sc en = some x) (ok : x.ok ss.length)
    (path : (x.arith e.arch).isSome) (reads : ∀ h < ss.length, (e.mmaReads x ss h).isSome)
    (cells : ∀ h : Nat, ∀ c, ss[h]? = some c → (e.mmaCells x c.tm ss.length h).isSome) :
    Can e s (.mma k d o a aT b i ms sc en) := by
  obtain ⟨f,hf⟩ := Option.isSome_iff_exists.mp path
  apply GemmFp4.issued
  simp only [Instr.step,hx,hs,guard,ok,ite_true,hf,Option.pure_def,Option.bind_eq_bind,Option.bind_some]
  refine bindOk ?_ (fun _ => rfl)
  refine mapM_isSome fun h hh => ?_
  have lt := List.mem_range.mp hh
  obtain ⟨rs,hr⟩ := Option.isSome_iff_exists.mp (reads h lt)
  obtain ⟨ds,hd⟩ := Option.isSome_iff_exists.mp (cells h _ (List.getElem?_eq_getElem lt))
  simp only [hr,List.getElem?_eq_getElem lt,hd,Option.bind_some,Option.isSome_some]

end

/-- A copy of rows of shared memory into Tensor Memory has a step where each unit's bytes and cells are placed. -/
theorem copies {L : Type} {e : Env Nat L} {s : State} {sh : CpShape} {d sd : Src Nat} {o a b : Nat} {dc : Desc} {ss : List (Side L)}
    (hd : s.val e d = some a) (hs : s.val e sd = some b) (hdc : Desc.of b = some dc) (sides : e.sides = some ss)
    (four : tmemCol (tmemAt a 0 o) % 4 = 0)
    (unit : ∀ c ∈ ss, ∀ q ∈ sh.copies, ∃ ls cs, ((sh.words.mapM fun (r,j) => do
        let (w,a) ← c.sh (e.window + dc.address false 4 r j); e.bytes w 4 4 a).map List.flatten) = some ls ∧
      (((sh.words.map fun (r,j) => tmemAt (tmemAt a 0 o) (sh.lane q r) j).mapM (e.locate (.sp .tmem) 1)).bind fun l => l.mapM c.tm) = some cs) :
    Can e s (.tcCp sh d o sd) := by
  apply GemmFp4.issued
  simp only [Instr.step,hd,hs,hdc,sides,Option.bind_eq_bind,Option.bind_some,guard,ite_eq_left four,Option.pure_def]
  refine bindOk ?_ (fun _ => rfl)
  refine mapM_isSome fun z hz => ?_
  obtain ⟨⟨c,q⟩,v⟩ := z
  obtain ⟨c,hc,mem⟩ := List.mem_flatMap.mp (List.fst_mem_of_mem_zipIdx hz)
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp mem
  cases eq
  obtain ⟨ls,cs,src,dst⟩ := unit c hc q hq
  simp only [Option.bind_eq_bind] at src dst ⊢
  rw [src,Option.bind_some,← Option.bind_assoc,dst]; rfl

variable {ℓ : KLaunch} {t : Thread ℓ} {s : State}
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

/-- An offset past the window's start is a place of the thread's own CTA. -/
theorem Contract.reach (h : Contract ℓ text.program) (o : Nat) : ((ℓ.prog text.program).env t).window + (1024 + o) = place (rank t) o := by
  rw [h.window t,place]; exact (Nat.add_assoc _ _ _).symm

/-- Row `r`, column `n` past column `c` of the CTA's Tensor Memory. -/
theorem cell_at {c r n : Nat} (hr : r < 128) (hn : c + n < 512) :
    ((ℓ.prog text.program).env t).locate (.sp .tmem) 1 (tmemAt c r n) = some (.cell t.1 r (c + n)) := by
  have := locate_tmemAt ℓ text.program t.1 t.2 (off := 0) (a := c) (row := r) (col := n) (by omega) hn
  simp only [Nat.mul_zero,Nat.zero_add] at this
  exact this

theorem Contract.cells_at (h : Contract ℓ text.program) {q : Nat} (hq : q < 2) {as : List Nat} (all : ∀ a ∈ as, a / 2^16 < 128 ∧ a % 2^16 < 512) :
    ((as.mapM ((Eₜ).locate (.sp .tmem) 1)).bind fun ls => ls.mapM (side t q).tm) = some (as.map fun a => .cell (2 * pair t + q) (a / 2^16) (a % 2^16)) := by
  rw [mapM_some (g := fun a => .cell t.1 (a / 2^16) (a % 2^16)) fun a ha => locate_cell ℓ text.program t.1 t.2 (all a ha).1 (all a ha).2,Option.bind_some,List.mapM_map]
  exact mapM_some fun a _ => h.side_tm hq _ _

/-- A chunk of factors in the ring, 32 rows of 16 bytes from `b`, and the cells that a warp's copy of it fills, four a row from column `col`. -/
def chunkAt (u b : Nat) : List Loc := (List.range 32).flatMap fun r => (List.range 16).map fun c => octet u (b + 16 * r + c)
def chunkCells (u w col : Nat) : List Loc := (List.range 32).flatMap fun r => (List.range 4).map fun j => .cell u (32 * w + r) (col + j)

/-- **What a unit of a copy reaches**: the chunk that its descriptor names, on its side, and the cells of its warp's lanes. -/
theorem Contract.chunk_at (h : Contract ℓ text.program) {dc : Desc} {b q w col : Nat} (plain : dc.swizzle = 0 ∧ dc.stride = 128 ∧ dc.start = 1024 + b) (al : b % 4 = 0) (fits : b + 512 ≤ 228352)
    (hq : q < 2) (hw : w < 4) (hc : col + 4 ≤ 512) :
    ((CpShape.s32x128b.words.mapM fun (r,j) => do
      let (w,a) ← (side t q).sh ((Eₜ).window + dc.address false 4 r j); (Eₜ).bytes w 4 4 a).map List.flatten) = some (chunkAt (2 * pair t + q) b) ∧
    (((CpShape.s32x128b.words.map fun (r,j) => tmemAt (tmemAt col 0 0) (CpShape.s32x128b.lane w r) j).mapM ((Eₜ).locate (.sp .tmem) 1)).bind fun ls => ls.mapM (side t q).tm) =
      some (chunkCells (2 * pair t + q) w col) := by
  obtain ⟨z,s,start⟩ := plain
  have words : CpShape.s32x128b.words = (List.range 32).flatMap fun r => (List.range 4).map (Prod.mk r) := rfl
  rw [words]
  constructor
  · refine (congrArg (Option.map List.flatten) (mapM_grid (g := fun r j => bytes (2 * pair t + q) (b + 16 * r + 4 * j) 4) fun r j hr hj => ?_)).trans ?_
    swap
    · refine congrArg some ?_
      unfold chunkAt
      rw [← List.flatMap_id,List.flatMap_assoc]
      refine List.flatMap_congr fun r _ => ?_
      simp [List.range_succ,bytes,Dynamic.bytes,Nat.add_assoc]
    · have eq : dc.address false 4 r j = 1024 + (b + 16 * r + 4 * j) := by
        unfold Desc.address
        simp only [z,s,start,Bool.false_eq_true,ite_false,ite_true]
        rw [show 4 * j / 16 = 0 by omega]; omega
      dsimp only
      rw [eq,h.reach,h.side_sh hq (o := b + 16 * r + 4 * j) (by omega),Option.bind_eq_bind,Option.bind_some]
      exact h.stretch (o := b + 16 * r + 4 * j) (.pair _ hq) (by decide) (by omega) (by decide) (by omega)
  · have at_ {r j : Nat} (hr : r < 32) (hj : j < 4) : tmemAt (tmemAt col 0 0) (CpShape.s32x128b.lane w r) j / 2^16 = 32 * w + r ∧
        tmemAt (tmemAt col 0 0) (CpShape.s32x128b.lane w r) j % 2^16 = col + j := by
      rw [show tmemAt col 0 0 = col by unfold tmemAt; omega]; simp only [CpShape.lane,tmemAt]; omega
    rw [h.cells_at hq fun a ha => ?_]
    · refine congrArg some ?_
      unfold chunkCells
      rw [List.map_map,List.map_flatMap]
      refine List.flatMap_congr fun r hr => ?_
      rw [List.map_map]
      refine List.map_congr_left fun j hj => ?_
      simp only [Function.comp,at_ (List.mem_range.mp hr) (List.mem_range.mp hj)]
    · obtain ⟨⟨r,j⟩,hp,rfl⟩ := List.mem_map.mp ha
      obtain ⟨r,hr,hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨j,hj,e⟩ := List.mem_map.mp hp
      cases e
      dsimp only
      have := at_ (List.mem_range.mp hr) (List.mem_range.mp hj); have := List.mem_range.mp hr; have := List.mem_range.mp hj; omega

/-- A descriptor of 32 rows of 16 bytes in a row, inside the array. -/
def lined (a : Nat) : Bool := (Desc.of a).any fun d => d.swizzle == 0 && d.stride == 128 && d.start % 16 == 0 &&
  decide (1024 ≤ d.start ∧ d.start + 512 ≤ 1024 + 228352)

theorem lines : (∀ s < 5, ∀ j < 4, lined (descOf 16392 (77952 + 128 * s + 32 * j))) ∧
    ∀ s < 5, ∀ j < 8, lined (descOf 16392 (78592 + 256 * s + 32 * j)) := by decide +kernel

/-- **Every copy of scale factors has a step.** -/
theorem Contract.factor (h : Contract ℓ text.program) {col lo : Nat} (few : col + 4 ≤ 512 ∧ col % 4 = 0) (ok : lined (descOf 16392 lo)) : Can (Eₜ) s (factor col lo) := by
  obtain ⟨dc,hdc,ok⟩ := (Option.any_eq_true _ _).mp ok
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨z,s'⟩,al⟩,lo',hi⟩ := ok
  refine copies rfl rfl hdc (h.sides t) (by unfold tmemCol tmemAt; omega) fun c hc q hq => ?_
  obtain ⟨k,hk,rfl⟩ : ∃ k < 2, c = side t k := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl <;> exact ⟨_,by decide,rfl⟩
  exact ⟨_,_,h.chunk_at (b := dc.start - 1024) ⟨z,s',by omega⟩ (by omega) (by omega) hk (List.mem_range.mp hq) few.1⟩

/-! ## The multiply -/

/-- The multiply the kernel issues, from its accumulator, two descriptors and the columns of the factors. -/
def product (d a b sa sb : Nat) (acc : Bool) : Mma :=
  { dtype := 1, atype := 1, btype := 1, transA := false, transB := false, n := 256, m := 256, sat := false,
    kind := .mxf4nvf4, aTmem := false, d := d, a := a, b := b, accumulate := acc, masks := [], scales := some ⟨sa,sb,0,0,0⟩ }

/-- The path is one the records measured. -/
theorem measured : ((product 0 0 0 0 0 false).arith Env.b300).isSome = true := by decide +kernel

theorem mma_of {L : Type} {e : Env Nat L} {d a b sa sb acc : Nat} (hd : d < 2^32) (ha : sa < 2^32) (hb : sb < 2^32) :
    e.mmaOf s .mxf4nvf4 (.imm d) 0 (.imm a) none (.imm b) (.imm 272630912) [] (some ((.imm sa,0),.imm sb,0)) (.imm acc) =
      some (product d a b sa sb (acc != 0)) := by
  have form : IDesc.scaled 272630912 = some (⟨1,1,1,false,false,256,256,false⟩,0,0,0) := by rfl
  have at_ {n : Nat} (hn : n < 2^32) : tmemAt n 0 0 = n := by unfold tmemAt; omega
  simp only [Env.mmaOf,TState.val,form,at_ hd,at_ ha,at_ hb,Option.bind_eq_bind,Option.bind_some,Option.pure_def,List.mapM_nil]
  rfl

/-! ### What it reaches, place by place

Each list is in the order of its elements. -/

/-- The bytes that a multiply's operand reads in CTA `u`: of each of 128 rows of the buffer at `b`, the 32 bytes from `32·j`. -/
def rowsAt (u b j : Nat) : List Loc := (List.range 128).flatMap fun r => (List.range 32).map fun c => octet u (b + swizzled 8 (128 * r + (32 * j + c)))

theorem through {A B C : Type} {o : Option (A × B)} {w : A} {a : B} {f : A → B → Option C} (h : o = some (w,a)) : (do let (w,a) ← o; f w a) = f w a := by
  subst h; rfl

/-- Where a matrix descriptor's operand begins. -/
def begins (a o : Nat) : Bool := (Desc.of a).any fun d => d.swizzle == 128 && d.base == 0 && d.stride == 1024 && d.start == 1024 + o

theorem operands_begin : (∀ s < 5, ∀ j < 4, begins (descOf 1073758272 (67712 + 1024 * s + 2 * j)) (bufA s + 32 * j)) ∧
    ∀ s < 5, ∀ j < 4, begins (descOf 1073758272 (72832 + 1024 * s + 2 * j)) (bufB s + 32 * j) := by decide +kernel

/-- The rows that a descriptor names, on a side. -/
theorem Contract.rows_at (h : Contract ℓ text.program) {a b j q : Nat} (ok : begins a (b + 32 * j)) (al : b % 1024 = 0) (hj : j < 4) (hq : q < 2) (fits : b + 16384 ≤ 228352) :
    ((Desc.of a).bind fun dc => ((List.range 128).flatMap fun r => (List.range 32).flatMap fun k => (List.range 1).map fun j =>
      (Eₜ).window + dc.address false 1 r k + j).mapM fun a => do let (w,a) ← (side t q).sh a; (Eₜ).locate w 1 a) = some (rowsAt (2 * pair t + q) b j) := by
  obtain ⟨dc,hdc,ok⟩ := (Option.any_eq_true _ _).mp ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨w,b0⟩,s'⟩,start⟩ := ok
  rw [hdc,Option.bind_some]
  have at_ {r k : Nat} (hr : r < 128) (hk : k < 32) : dc.address false 1 r k = 1024 + (b + swizzled 8 (128 * r + (32 * j + k))) := by
    have line : dc.start + 1024 * (r / 8) + 128 * (r % 8) + k = (1024 + b) + (128 * r + (32 * j + k)) := by omega
    have eq : dc.address false 1 r k = ((1024 + b) + (128 * r + (32 * j + k))) ^^^ ((((1024 + b) + (128 * r + (32 * j + k))) / 128 + 8) % 8 * 16) := by
      unfold Desc.address
      simp [w,b0,s',line,Nat.mul_comm 16]
    rw [eq,Nat.add_mod_right]
    exact (swizzled_shift (by decide) (by decide) (by omega)).trans (Nat.add_assoc ..)
  have flat : ((List.range 128).flatMap fun r => (List.range 32).flatMap fun k => (List.range 1).map fun j => (Eₜ).window + dc.address false 1 r k + j) =
      (List.range 128).flatMap fun r => (List.range 32).map fun k => (Eₜ).window + dc.address false 1 r k := by
    refine congrArg (List.flatMap · _) (funext fun r => ?_)
    simp only [List.range_one,List.map_cons,List.map_nil,Nat.add_zero]
    exact List.map_eq_flatMap.symm
  rw [flat]
  refine mapM_grid fun r k hr hk => ?_
  have small := swizzled_lt (w := 8) (x := 128 * r + (32 * j + k)) (total := 16384) (by decide) (by decide) (by decide) (by omega)
  dsimp only
  rw [at_ hr hk,h.reach]
  exact (through (f := fun w a => (Eₜ).locate w 1 a) (h.side_sh hq (o := b + swizzled 8 (128 * r + (32 * j + k))) (by omega))).trans
    (h.located (o := b + swizzled 8 (128 * r + (32 * j + k))) (.pair q hq) (by omega) (Nat.mod_one _) (Nat.mod_one _))

/-- The cells of a multiply in CTA `u`: its accumulator from column `d`, its factors of `A` and of `B`. -/
def sumCells (u d : Nat) : List Loc := (List.range 128).flatMap fun r => (List.range 256).map fun n => .cell u r (d + n)
def factorCellsA (u a : Nat) : List Loc := (List.range 128).map fun i => .cell u i (a + i / 32)
def factorCellsB (u b : Nat) : List Loc := (List.range 4).flatMap fun p => (List.range 256).map fun j => .cell u (32 * p + j % 32) (b + j / 32)

theorem sumCells_full (u d : Nat) : (sumCells u d).isEmpty = false :=
  List.isEmpty_eq_false_iff_exists_mem.mpr ⟨_,List.mem_of_getElem? (grid_get (r := 0) (c := 0) (by decide) (by decide))⟩

theorem Contract.sum_list (h : Contract ℓ text.program) {d a b sa sb q : Nat} {acc : Bool} (hd : d + 256 ≤ 512) (hq : q < 2) :
    (Eₜ).mmaCells (product d a b sa sb acc) (side t q).tm 2 q = some (sumCells (2 * pair t + q) d) := by
  have cells : (product d a b sa sb acc).cells 2 q = (List.range 128).flatMap fun r => (List.range 256).map (Prod.mk r) := by
    rw [Mma.cells_of_masks rfl,show (product d a b sa sb acc).m / 2 = 128 from show 256 / 2 = 128 by decide]; rfl
  unfold Env.mmaCells
  rw [cells]
  refine mapM_grid (m := 128) (n := 256) (a := Prod.mk) (g := fun r n => Loc.cell (2 * pair t + q) r (d + n)) fun r n hr hn => ?_
  change (do (side t q).tm (← (Eₜ).locate (.sp .tmem) 1 (tmemAt d r n)) : Option Loc) = _
  rw [cell_at hr (by omega)]; exact h.side_tm hq _ _

/-- **What a unit of the multiply reads, in order**: `A`'s rows in its CTA, `B`'s in both, the accumulator where it adds to it, and the factors. -/
theorem Contract.reads_at (h : Contract ℓ text.program) {d a b sa sb q j bA bB : Nat} {acc : Bool} (hd : d + 256 ≤ 512) (ta : begins a (bA + 32 * j)) (tb : begins b (bB + 32 * j)) (hj : j < 4)
    (alA : bA % 1024 = 0 ∧ bA + 16384 ≤ 228352) (alB : bB % 1024 = 0 ∧ bB + 16384 ≤ 228352) (ha : sa + 4 ≤ 512) (hb : sb + 8 ≤ 512) (hq : q < 2) :
    (Eₜ).mmaReads (product d a b sa sb acc) [side t 0,side t 1] q = some ((rowsAt (2 * pair t + q) bA j,.src) :: (rowsAt (2 * pair t) bB j,.src) ::
      (rowsAt (2 * pair t + 1) bB j,.src) :: ((if acc then [(sumCells (2 * pair t + q) d,.acc)] else []) ++
        [(factorCellsA (2 * pair t + q) sa,.tmem),(factorCellsB (2 * pair t + q) sb,.tmem)])) := by
  have m : (product d a b sa sb acc).m / [side t 0,side t 1].length = 128 := show 256 / 2 = 128 by decide
  have n : (product d a b sa sb acc).n / [side t 0,side t 1].length = 128 := show 256 / 2 = 128 by decide
  have k : (product d a b sa sb acc).kind.k * (product d a b sa sb acc).kind.bits / 8 / (product d a b sa sb acc).kind.bytes = 32 :=
    show MmaKind.k .mxf4nvf4 * MmaKind.bits .mxf4nvf4 / 8 / MmaKind.bytes .mxf4nvf4 = 32 by decide
  have j1 : (product d a b sa sb acc).kind.bytes = 1 := show MmaKind.bytes .mxf4nvf4 = 1 by decide
  have own : ([side t 0,side t 1] : List (Side Loc))[q]? = some (side t q) := by rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;> rfl
  have part {a r c : Nat} (hr : r < 128) (hc : a + c < 512) : tmemAt a r c / 2^16 = r ∧ tmemAt a r c % 2^16 = a + c := by unfold tmemAt; omega
  have fa := h.cells_at (t := t) hq (as := (List.range 128).map fun r => tmemAt sa r (r / 32)) fun x hx => by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hr
    obtain ⟨e,e'⟩ := part (a := sa) (c := r / 32) this (by omega); omega
  have fb := h.cells_at (t := t) hq (as := (List.range 4).flatMap fun p => (List.range 256).map fun j => tmemAt sb (32 * p + j % 32) (j / 32)) fun x hx => by
    obtain ⟨p,hp,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hr; have := List.mem_range.mp hp
    obtain ⟨e,e'⟩ := part (a := sb) (r := 32 * p + r % 32) (c := r / 32) (by omega) (by omega); omega
  have a_ : ((List.range 128).map fun r => tmemAt sa r (r / 32)).map (fun a => Loc.cell (2 * pair t + q) (a / 2^16) (a % 2^16)) = factorCellsA (2 * pair t + q) sa := by
    rw [List.map_map]
    refine List.map_congr_left fun r hr => ?_
    have := part (a := sa) (c := r / 32) (List.mem_range.mp hr) (by have := List.mem_range.mp hr; omega)
    simp only [Function.comp,this]
  have b_ : ((List.range 4).flatMap fun p => (List.range 256).map fun j => tmemAt sb (32 * p + j % 32) (j / 32)).map (fun a => Loc.cell (2 * pair t + q) (a / 2^16) (a % 2^16)) =
      factorCellsB (2 * pair t + q) sb := by
    rw [List.map_flatMap]
    refine List.flatMap_congr fun p hp => ?_
    rw [List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have := List.mem_range.mp hp; have := List.mem_range.mp hj
    simp only [Function.comp,part (a := sb) (r := 32 * p + j % 32) (c := j / 32) (by omega) (by omega)]
  rw [a_] at fa; rw [b_] at fb
  have go {α β : Type} {o : Option α} {a : α} {f : α → Option β} (eq : o = some a) : o.bind f = f a := by rw [eq]; rfl
  simp only [Env.mmaReads,own,Option.bind_eq_bind,Option.bind_some,m,n,k]
  rw [ite_eq_right (show ¬(product d a b sa sb acc).aTmem = true from nofun)]
  simp only [j1,show (product d a b sa sb acc).a = a from rfl,show (product d a b sa sb acc).b = b from rfl,
    show (product d a b sa sb acc).transA = false from rfl,show (product d a b sa sb acc).transB = false from rfl]
  refine (go (congrArg (Option.map (·,AsyncOperand.src)) (h.rows_at ta alA.1 hj hq alA.2))).trans ((go (a := [(rowsAt (2 * pair t) bB j,.src),(rowsAt (2 * pair t + 1) bB j,.src)]) ?_).trans ?_)
  · rw [List.mapM_cons,List.mapM_cons,List.mapM_nil]
    refine (go (congrArg (Option.map (·,AsyncOperand.src)) (h.rows_at tb alB.1 hj (q := 0) (by decide) alB.2))).trans
      ((go (a := [(rowsAt (2 * pair t + 1) bB j,.src)]) ?_).trans rfl)
    exact (go (congrArg (Option.map (·,AsyncOperand.src)) (h.rows_at tb alB.1 hj (q := 1) (by decide) alB.2))).trans rfl
  have sums := h.sum_list (t := t) (a := a) (b := b) (sa := sa) (sb := sb) (acc := acc) hd hq
  cases acc with
  | false => exact (go fa).trans ((go fb).trans rfl)
  | true =>
    refine (go (a := [(sumCells (2 * pair t + q) d,.acc)]) ?_).trans ((go fa).trans ((go fb).trans rfl))
    exact (congrArg (Option.map _) sums).trans (by rw [Option.map_some,sumCells_full]; rfl)

/-- **Every multiply has a step.** -/
theorem Contract.multiply (h : Contract ℓ text.program) {i k j sa sb : Nat} (hk : k < 5) (hj : j < 4) (ha : sa + 4 ≤ 512) (hb : sb + 8 ≤ 512) {acc : Nat} :
    Can ((ℓ.prog text.program).env t) s (GemmFp4.multiply i k j sa sb acc) := by
  have hd : 208 * (i % 2) + 256 ≤ 512 := by omega
  refine multiplies (h.sides t) (mma_of (s := s) (by omega) (by omega) (by omega)) ?_ ?_
    (fun q hq => by rw [h.reads_at hd (operands_begin.1 k hk j hj) (operands_begin.2 k hk j hj) hj (by unfold bufA; omega) (by unfold bufB; omega) ha hb hq]; rfl) fun q c hc => ?_
  · refine Eq.trans (b := (product (208 * (i % 2)) 0 0 sa sb (acc != 0)).ok 2) rfl ?_
    rcases Nat.mod_two_eq_zero_or_one i with e | e <;>
      simp [e,Mma.ok,Mma.splitD,product,MmaKind.bits,MmaKind.block,MmaKind.k,tmemLane,tmemCol,tmemCols] <;> omega
  · rw [show ((ℓ.prog text.program).env t).arch = Env.b300 from h.arch]
    exact measured
  · have hq : q < 2 := (List.getElem?_eq_some_iff.mp hc).1
    obtain rfl : c = side t q := by rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;> cases hc <;> rfl
    exact Option.isSome_iff_exists.mpr ⟨_,h.sum_list hd hq⟩

end Lachesis.GemmFp4
