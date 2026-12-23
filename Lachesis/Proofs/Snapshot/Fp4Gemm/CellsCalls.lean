import Proofs.Snapshot.Fp4Gemm.ValidShape
import Proofs.Snapshot.Fp4Gemm.CellsPlaces
import Proofs.Snapshot.Fp4Gemm.Static.Multiplied

/-! # What a copy of factors and a multiply reach

`Host.copy_list` and `Host.multiply_list` write out the units of the two calls, every footprint a list in the order of its elements. A copy
of factors starts eight units, one for each warp's lanes in each CTA of the pair: each reads a chunk of 32 rows of 16 bytes and fills its 32
rows of four columns. A multiply starts two, one for each CTA: a unit reads rows of a stage's buffers, which lie swizzled (`rowsAt`), and its
CTA's factors, of `A` a diagonal of four columns and of `B` eight whole ones, reads the accumulator where it adds to it, and writes it.
`Host.copies_units` and `Host.multiply_units` say which bytes and cells these are. -/
namespace Lachesis.Fp4
open Front Static Project Project.Defined Warp Flow

variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc} {u : Nat}
local notation "Eₜ" => Prog.env (ℓ.prog program) t

/-! ## The stages' bytes -/

/-- `n` bytes from `o` in one of a stage's buffers. -/
def Spans (s o n : Nat) : Prop := bufA s ≤ o ∧ o + n ≤ bufA s + 16384 ∨ bufB s ≤ o ∧ o + n ≤ bufB s + 16384 ∨
  bufSA s ≤ o ∧ o + n ≤ bufSA s + 2048 ∨ bufSB s ≤ o ∧ o + n ≤ bufSB s + 4096

instance {s o n : Nat} : Decidable (Spans s o n) := by unfold Spans; infer_instance

/-- A byte lies in one stage. -/
theorem Spans.one {s s' o : Nat} (hs : s < 5) (hs' : s' < 5) (a : Spans s o 1) (b : Spans s' o 1) : s = s' := by
  unfold Spans bufA bufB bufSA bufSB at *; omega

theorem Spans.inside {s o : Nat} (hs : s < 5) (a : Spans s o 1) : 33792 ≤ o ∧ o < 228352 := by unfold Spans bufA bufB bufSA bufSB at *; omega

/-! ## The units, access by access -/

theorem side_at {q : Nat} {c : Side Loc} (hc : [side t 0,side t 1][q]? = some c) : q < 2 ∧ c = side t q := by
  rcases q with _ | _ | q <;> simp at hc <;> exact ⟨by omega,hc.symm⟩

theorem five_of {A : Type} {l : List A} (h : l.length = 5) : ∃ a b c d e, l = [a,b,c,d,e] := by
  match l,h with | [a,b,c,d,e],_ => exact ⟨a,b,c,d,e,rfl⟩
theorem six_of {A : Type} {l : List A} (h : l.length = 6) : ∃ a b c d e f, l = [a,b,c,d,e,f] := by
  match l,h with | [a,b,c,d,e,f],_ => exact ⟨a,b,c,d,e,f,rfl⟩

/-- A read that feeds an operand. -/
abbrev feed (fp : List Loc) (o : AsyncOperand) (x : Val) : Access Loc Nat .unit := ⟨fp,.read .weak (.feed o) x⟩

/-- **A unit of a multiply, access by access**: `A`'s rows in its CTA, `B`'s in both, the accumulator where it adds to it, the
factors, and the accumulator's write, which holds the elements of the result (`Mma.outs`). -/
theorem Host.multiply_list (h : Host ℓ) {i g j sa sb acc : Nat} (hg : g < 5) (hj : j < 4) (ha : sa + 4 ≤ 512) (hb : sb + 8 ≤ 512)
    (run : Took Eₜ s (Fp4.multiply i g j sa sb acc) r z) :
    r.own = [List.replicate 2 (.issue (.mma (208 * (i % 2)) (256,256)))] ∧ r.unit.length = 2 ∧ ∀ {q : Nat} {us : List (Access Loc Nat .unit)}, r.unit[q]? = some us →
    let u := 2 * pair t + q; let d := 208 * (i % 2)
    q < 2 ∧ ∃ xa x₀ x₁ ya yb, ∃ w : Nat, ∃ ys, (acc = 0 ∧ ys = [] ∨ acc ≠ 0 ∧ ∃ y, ys = [y]) ∧
      us = feed (rowsAt u (bufA g) j) .src xa :: feed (rowsAt (2 * pair t) (bufB g) j) .src x₀ :: feed (rowsAt (2 * pair t + 1) (bufB g) j) .src x₁ ::
        (ys.map (feed (sumCells u d) .acc) ++ [feed (factorCellsA u sa) .tmem ya,feed (factorCellsB u sb) .tmem yb,⟨sumCells u d,.write .weak w⟩]) ∧
      let X := product d (descOf 1073758272 (67712 + 1024 * g + 2 * j)) (descOf 1073758272 (72832 + 1024 * g + 2 * j)) sa sb (acc != 0)
      ∃ θ, X.arith (Eₜ).arch = some θ ∧ ∀ {n v : Nat}, (X.outs θ (xa :: x₀ :: x₁ :: (ys ++ [ya,yb])) 2 q)[n]? = some (some v) → (Val.num w).part 32 n = some v := by
  have hd : 208 * (i % 2) + 256 ≤ 512 := by omega
  obtain ⟨(cs : List (List Val × List Nat)),step⟩ := run
  simp only [Fp4.multiply,Instr.step,h.sides,mma_of (s := s) (e := Eₜ) (show 208 * (i % 2) < 2^32 by omega) (show sa < 2^32 by omega) (show sb < 2^32 by omega),
    Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,sizes,θ,path,us',hus,rfl,_⟩ := step
  obtain ⟨len,each⟩ := Front.mapM_getElem? hus
  simp only [Option.guard_eq_some'] at sizes
  have size : cs.length = 2 := sizes.2
  have len : us'.length = 2 := by rw [len,List.length_zip,size]; rfl
  refine ⟨by simp only [List.map_const',len]; rfl,len,fun {q us} hu => ?_⟩
  have hq : q < 2 := (List.getElem?_eq_some_iff.mp hu).1.trans_eq len
  change us'[q]? = some us at hu
  rw [← each q] at hu
  obtain ⟨⟨q',vs,ws⟩,hz,e⟩ := Option.bind_eq_some_iff.mp hu
  obtain ⟨hz,_⟩ := List.getElem?_zip_eq_some.mp hz
  obtain rfl : q = q' := by rcases q with _ | _ | q <;> simp at hz <;> omega
  simp only [Option.bind_eq_some_iff,Option.some.injEq,Option.guard_eq_some'] at e
  obtain ⟨rd,hrd,y,hy,ds,hds,_,ok,rfl⟩ := e
  obtain ⟨_,rfl⟩ := side_at hy
  have sum (acc : Bool) := h.sum_list (t := t) (a := descOf 1073758272 (67712 + 1024 * g + 2 * j)) (b := descOf 1073758272 (72832 + 1024 * g + 2 * j)) (sa := sa) (sb := sb)
    (acc := acc) hd hq
  obtain rfl := Option.some.inj ((sum _).symm.trans hds)
  rw [sumCells_full]
  refine ⟨hq,?_⟩
  obtain rfl := Option.some.inj ((h.reads_at hd (operands_begin.1 g hg j hj) (operands_begin.2 g hg j hj) hj (by unfold bufA; omega) (by unfold bufB; omega) ha hb hq).symm.trans hrd)
  obtain ⟨ok,long,small⟩ := ok
  by_cases on : acc = 0
  · subst on
    have size : vs.length = 5 := by simpa using ok
    obtain ⟨xa,x₀,x₁,ya,yb,rfl⟩ := five_of size
    rw [show ((0 : Nat) != 0) = false from rfl]
    exact ⟨xa,x₀,x₁,ya,yb,_,[],.inl ⟨rfl,rfl⟩,rfl,θ,path,Mma.packed_cell long small⟩
  · have yes : (acc != 0) = true := by simpa using on
    rw [yes] at ok path long small ⊢
    have size : vs.length = 6 := by simpa using ok
    obtain ⟨xa,x₀,x₁,y,ya,yb,rfl⟩ := six_of size
    exact ⟨xa,x₀,x₁,ya,yb,_,[y],.inr ⟨on,y,rfl⟩,rfl,θ,path,Mma.packed_cell long small⟩

/-- Where the `q`-th copy's chunk lies at stage `s`: `A`'s four chunks, then `B`'s eight, the first and the second half of a tile's rows in turn. -/
def chunkOf (s q : Nat) : Nat := if q < 4 then bufSA s + 512 * q else bufSB s + 512 * (if q % 2 = 0 then (q-4) / 2 else (q-5) / 2 + 4)

/-- Where a plain descriptor's rows begin. -/
def lies (a o : Nat) : Bool := (Desc.of a).any fun d => d.swizzle == 0 && d.stride == 128 && d.start == 1024 + o

theorem chunks_lie : ∀ s < 5, ∀ q < 12, lies (descOf 16392 (fillFrom s q)) (chunkOf s q) := by decide +kernel

/-- **A unit of a copy, access by access.** -/
theorem Host.copy_list (h : Host ℓ) {i f : Nat} (hf : f < 12) (run : Took Eₜ s (Fp4.factor (464 + 4 * f) (fillFrom (i % 5) f)) r z) :
    r.own = [List.replicate 8 (.issue (.tcCp true))] ∧ r.unit.length = 8 ∧ ∀ {k : Nat} {us : List (Access Loc Nat .unit)}, r.unit[k]? = some us →
      k < 8 ∧ ∃ x, us = [feed (chunkAt (2 * pair t + k / 4) (chunkOf (i % 5) f)) .src x,⟨chunkCells (2 * pair t + k / 4) (k % 4) (464 + 4 * f),.copy 0⟩] := by
  have five : i % 5 < 5 := Nat.mod_lt _ (by decide)
  have fits : chunkOf (i % 5) f % 4 = 0 ∧ chunkOf (i % 5) f + 512 ≤ 228352 := by unfold chunkOf bufSA bufSB; split <;> [omega; (split <;> omega)]
  obtain ⟨dc,hdc',ok⟩ := (Option.any_eq_true _ _).mp (chunks_lie _ five _ hf)
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨w,s'⟩,start⟩ := ok
  obtain ⟨(vs : List Val),step⟩ := run
  simp only [Fp4.factor,Instr.step,h.sides,TState.val,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at step
  obtain ⟨_,hdc,_,size,us',hus,rfl,_⟩ := step
  cases hdc'.symm.trans hdc
  have size : vs.length = 8 := by simp [CpShape.copies] at size; exact size.1
  obtain ⟨len,each⟩ := Front.mapM_getElem? hus
  have len : us'.length = 8 := by rw [len,List.length_zip,size]; rfl
  refine ⟨by simp only [List.map_const',len]; rfl,len,fun {k us} hu => ?_⟩
  have hk : k < 8 := (List.getElem?_eq_some_iff.mp hu).1.trans_eq len
  change us'[k]? = some us at hu
  rw [← each k] at hu
  obtain ⟨⟨⟨c,q⟩,v⟩,hz,e⟩ := Option.bind_eq_some_iff.mp hu
  obtain ⟨hz,_⟩ := List.getElem?_zip_eq_some.mp hz
  obtain ⟨sq,cq⟩ : c = side t (k/4) ∧ q = k%4 := by
    have : ([side t 0,side t 1].flatMap fun c => CpShape.s32x128b.copies.map (c,·)) =
      [(side t 0,0),(side t 0,1),(side t 0,2),(side t 0,3),(side t 1,0),(side t 1,1),(side t 1,2),(side t 1,3)] := rfl
    rw [this] at hz
    interval_cases k <;> cases hz <;> exact ⟨rfl,rfl⟩
  subst sq cq
  simp only [Option.bind_eq_some_iff,Option.some.injEq,Option.map_eq_some_iff] at e
  obtain ⟨_,⟨ls,hls,rfl⟩,ms,hms,cs,hcs,rfl⟩ := e
  obtain ⟨src,dst⟩ := h.chunk_at (t := t) (q := k / 4) (w := k % 4) (col := 464 + 4 * f) ⟨w,s',start⟩ fits.1 fits.2 (by omega) (Nat.mod_lt _ (by decide)) (by omega)
  have src := (congrArg (Option.map List.flatten) hls).symm.trans src
  have dst := (congrArg (Option.bind · fun l => l.mapM (side t (k / 4)).tm) hms).symm.trans dst
  rw [Option.some.inj src,Option.some.inj (hcs.symm.trans dst)]
  exact ⟨hk,v,rfl⟩

/-! ## The bytes and cells they reach -/

/-- The footprint is the cells of CTA `u`, of its 128 rows, that `P` names by row and column. -/
def Covers (fp : List Loc) (u : Nat) (P : Nat → Nat → Prop) : Prop := ∀ l, l ∈ fp ↔ ∃ a b, l = .cell u a b ∧ a < 128 ∧ P a b

theorem covers_chunk {w col : Nat} (hw : w < 4) : Covers (chunkCells u w col) u fun a b => a / 32 = w ∧ col ≤ b ∧ b < col + 4 := by
  intro l
  simp only [chunkCells,List.mem_flatMap,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨r,hr,j,hj,rfl⟩; exact ⟨_,_,rfl,by omega,by omega,by omega,by omega⟩
  · rintro ⟨a,b,rfl,ha,e,lo,hi⟩; exact ⟨a % 32,by omega,b - col,by omega,by congr 1 <;> omega⟩

theorem covers_sum {d : Nat} : Covers (sumCells u d) u fun _ b => d ≤ b ∧ b < d + 256 := by
  intro l
  simp only [sumCells,List.mem_flatMap,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨r,hr,j,hj,rfl⟩; exact ⟨_,_,rfl,hr,by omega,by omega⟩
  · rintro ⟨a,b,rfl,ha,lo,hi⟩; exact ⟨a,ha,b - d,by omega,by congr 1; omega⟩

theorem covers_a {c : Nat} : Covers (factorCellsA u c) u fun a b => b = c + a / 32 := by
  intro l
  simp only [factorCellsA,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨r,hr,rfl⟩; exact ⟨_,_,rfl,hr,rfl⟩
  · rintro ⟨a,_,rfl,ha,rfl⟩; exact ⟨a,ha,rfl⟩

theorem covers_b {c : Nat} : Covers (factorCellsB u c) u fun _ b => c ≤ b ∧ b < c + 8 := by
  intro l
  simp only [factorCellsB,List.mem_flatMap,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨p,hp,j,hj,rfl⟩; exact ⟨_,_,rfl,by omega,by omega,by omega⟩
  · rintro ⟨a,b,rfl,ha,lo,hi⟩; exact ⟨a / 32,by omega,32 * (b - c) + a % 32,by omega,by congr 1 <;> omega⟩

/-- **The eight units of a copy of factors.** -/
theorem Host.copies_units (h : Host ℓ) {i f : Nat} (hf : f < 12) (run : Took Eₜ s (Fp4.factor (464 + 4 * f) (fillFrom (i % 5) f)) r z) :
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

/-- **What a unit of a multiply does** at each cell it reaches, and which shared bytes it reads. -/
theorem Host.multiply_units (h : Host ℓ) {i g j sa sb acc : Nat} (hg : g < 5) (hj : j < 4) (ha : sa + 4 ≤ 512) (hb : sb + 8 ≤ 512) (run : Took Eₜ s (Fp4.multiply i g j sa sb acc) r z) :
    r.own = [List.replicate 2 (.issue (.mma (208 * (i % 2)) (256,256)))] ∧ r.unit.length = 2 ∧ ∀ (q : Nat) u, r.unit[q]? = some u →
      let A := fun a b => b = sa + a / 32
      let B := fun _ b => sb ≤ b ∧ b < sb + 8
      let D := fun _ b => 208 * (i % 2) ≤ b ∧ b < 208 * (i % 2) + 256
      (∃ (n : Nat) (fp : List Loc) (v : Val), u[n]? = some ⟨fp,.read .weak (.feed .tmem) v⟩ ∧ Covers fp (2 * pair t + q) A) ∧
      (∃ (n : Nat) (fp : List Loc) (v : Val), u[n]? = some ⟨fp,.read .weak (.feed .tmem) v⟩ ∧ Covers fp (2 * pair t + q) B) ∧
      (∃ (n : Nat) (fp : List Loc) (w : Nat), u[n]? = some ⟨fp,.write .weak w⟩ ∧ Covers fp (2 * pair t + q) D) ∧
      ∀ x ∈ u, ((∃ v, x.op = .read .weak (.feed .src) v) ∧ ∃ q < 2, ∀ l ∈ x.fp, ∃ o, Spans g o 1 ∧ l = octet (2 * pair t + q) o) ∨
        ((∃ w : Nat, x.op = .write .weak w) ∨ acc ≠ 0 ∧ ∃ v, x.op = .read .weak (.feed .acc) v) ∧ Covers x.fp (2 * pair t + q) D ∨
        (∃ v, x.op = .read .weak (.feed .tmem) v) ∧ (Covers x.fp (2 * pair t + q) A ∨ Covers x.fp (2 * pair t + q) B) := by
  obtain ⟨own,two,each⟩ := h.multiply_list hg hj ha hb run
  refine ⟨own,two,fun q u hu => ?_⟩
  obtain ⟨hq,xa,x₀,x₁,ya,yb,w,ys,adds,list,_⟩ := each hu
  have rows {u b : Nat} (stage : ∀ x < 16384, Spans g (b + x) 1) : ∀ l ∈ rowsAt u b j, ∃ o, Spans g o 1 ∧ l = octet u o := fun l hl => by
    simp only [rowsAt,List.mem_flatMap,List.mem_map,List.mem_range] at hl
    obtain ⟨r,hr,c,hc,rfl⟩ := hl
    exact ⟨_,stage _ (swizzled_lt (by decide) (by decide) (by decide) (by omega)),rfl⟩
  have rowsA {u : Nat} := rows (u := u) (b := bufA g) fun x hx => .inl ⟨by omega,by omega⟩
  have rowsB {u : Nat} := rows (u := u) (b := bufB g) fun x hx => .inr (.inl ⟨by omega,by omega⟩)
  have at_ {x : Access Loc Nat .unit} (m : x ∈ u) := List.mem_iff_getElem?.mp m
  dsimp only
  refine ⟨?_,?_,?_,fun x hx => ?_⟩
  · obtain ⟨n,e⟩ := at_ (x := feed (factorCellsA (2 * pair t + q) sa) .tmem ya) (by rw [list]; simp); exact ⟨n,_,_,e,covers_a⟩
  · obtain ⟨n,e⟩ := at_ (x := feed (factorCellsB (2 * pair t + q) sb) .tmem yb) (by rw [list]; simp); exact ⟨n,_,_,e,covers_b⟩
  · obtain ⟨n,e⟩ := at_ (x := ⟨sumCells (2 * pair t + q) (208 * (i % 2)),.write .weak w⟩) (by rw [list]; simp); exact ⟨n,_,_,e,covers_sum⟩
  simp only [list,List.mem_cons,List.mem_append,List.mem_map,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | ⟨y,hy,rfl⟩ | rfl | rfl | rfl
  · exact .inl ⟨⟨_,rfl⟩,q,hq,rowsA⟩
  · exact .inl ⟨⟨_,rfl⟩,0,by decide,rowsB⟩
  · exact .inl ⟨⟨_,rfl⟩,1,by decide,rowsB⟩
  · refine .inr (.inl ⟨.inr ⟨?_,_,rfl⟩,covers_sum⟩)
    rcases adds with ⟨_,rfl⟩ | ⟨on,_⟩ <;> [cases hy; exact on]
  · exact .inr (.inr ⟨⟨_,rfl⟩,.inl covers_a⟩)
  · exact .inr (.inr ⟨⟨_,rfl⟩,.inr covers_b⟩)
  · exact .inr (.inl ⟨.inl ⟨_,rfl⟩,covers_sum⟩)

/-- The load of a strip: a lane of the first four warps reads 32 cells of its own row. -/
theorem strip_units {i k : Nat} (hk : k < 8) (low : t.2.val < 128) (good : z.fault = false)
    (run : Took Eₜ s (.tcLd .s32x32b false (List.range' 684 32) (.imm (2097152 * (t.2.val / 32) + 208 * (i % 2) + 32 * k)) 0 0) r z) :
    r.own[0]? = some [.issue .tcLd] ∧ r.unit.length = 1 ∧ ∀ u ∈ r.unit, ∀ x ∈ u, ∃ v b, x = ⟨[.cell t.1 t.2.val b],.read .weak (.feed .tmem) v⟩ ∧
      208 * (i % 2) + 32 * k ≤ b ∧ b < 208 * (i % 2) + 32 * k + 32 := by
  obtain ⟨⟨_,_⟩,step⟩ := id run
  obtain ⟨_,ha,ls,found,_⟩ := tcLdStep_cases step
  cases Option.some.inj ha
  obtain ⟨mt,cs,_,_,rfl,_⟩ := Shape.fetch good found run
  refine ⟨rfl,rfl,fun u hu x hx => ?_⟩
  obtain rfl := List.mem_singleton.mp hu
  obtain ⟨⟨l,c⟩,m,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,hb,e⟩ := mapM_mem found _ (List.of_mem_zip m).1
  simp only [List.mem_flatMap,List.mem_map,List.mem_range,List.length_range'] at hb
  obtain ⟨j,hj,n,hn,rfl⟩ := hb
  have lane : (Eₜ).lane.val = t.2.val % 32 := rfl
  simp only [TcShape.off,lane,reduceCtorEq,false_and,ite_false,Bool.false_eq_true] at hn e
  have at_ : tmemAt ((2097152 * (t.2.val / 32) + 208 * (i % 2) + 32 * k + 0) % 2^32) (t.2.val % 32) (1 * j + n + 0) = 65536 * t.2.val + (208 * (i % 2) + 32 * k + j) := by
    unfold tmemAt; omega
  rw [at_] at e
  split at e
  swap; · cases e
  have loc := Valid.tmem_cell e
  rw [show tmemLane (65536 * t.2.val + (208 * (i % 2) + 32 * k + j)) = t.2.val by unfold tmemLane; omega,
    show tmemCol (65536 * t.2.val + (208 * (i % 2) + 32 * k + j)) = 208 * (i % 2) + 32 * k + j by unfold tmemCol; omega] at loc
  subst loc
  exact ⟨c.1,_,rfl,by omega,by omega⟩

end Lachesis.Fp4
