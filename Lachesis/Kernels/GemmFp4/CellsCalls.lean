import Kernels.GemmFp4.CellsSpan

/-! # Reads and packed write of each multiply on the two CTAs -/
namespace Lachesis.GemmFp4
open Front Static Warp Flow
set_option maxHeartbeats 900000
set_option maxRecDepth 30000

variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc} {u : Nat}
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

/-- **A unit of a multiply, access by access**: `A`'s rows in its CTA, `B`'s in both, the accumulator where it adds to it, the
factors, and the accumulator's write, which holds the elements of the result (`Mma.outs`). -/
theorem Contract.multiply_list (h : Contract ℓ text.program) {i g j sa sb acc : Nat} (hg : g < 5) (hj : j < 4) (ha : sa + 4 ≤ 512) (hb : sb + 8 ≤ 512)
    (run : Took Eₜ s (GemmFp4.multiply i g j sa sb acc) r z) :
    r.own = [List.replicate 2 (.issue (.mma (208 * (i % 2)) (256,256)))] ∧ r.unit.length = 2 ∧ ∀ {q : Nat} {us : List (Access Loc Nat .unit)}, r.unit[q]? = some us →
    let u := 2 * pair t + q; let d := 208 * (i % 2)
    q < 2 ∧ ∃ xa x₀ x₁ ya yb, ∃ w : Nat, ∃ ys, (acc = 0 ∧ ys = [] ∨ acc ≠ 0 ∧ ∃ y, ys = [y]) ∧
      us = feed (rowsAt u (bufA g) j) .src xa :: feed (rowsAt (2 * pair t) (bufB g) j) .src x₀ :: feed (rowsAt (2 * pair t + 1) (bufB g) j) .src x₁ ::
        (ys.map (feed (sumCells u d) .acc) ++ [feed (factorCellsA u sa) .tmem ya,feed (factorCellsB u sb) .tmem yb,⟨sumCells u d,.write .weak w⟩]) ∧
      Packed xa x₀ x₁ ya yb ys.head? (.num w) := by
  have hd : 208 * (i % 2) + 256 ≤ 512 := by omega
  obtain ⟨told,pick,step⟩ := run
  simp only [GemmFp4.multiply,Instr.step,h.sides,mma_of (s := s) (e := Eₜ) (show 208 * (i % 2) < 2^32 by omega) (show sa < 2^32 by omega) (show sb < 2^32 by omega),
    Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,sizes,θ,path,us',hus,rfl,_⟩ := step
  obtain ⟨len,each⟩ := Front.mapM_getElem? hus
  have len : us'.length = 2 := by rw [len]; rfl
  refine ⟨by simp only [List.map_const',len]; rfl,len,fun {q us} hu => ?_⟩
  have hq : q < 2 := (List.getElem?_eq_some_iff.mp hu).1.trans_eq len
  change us'[q]? = some us at hu
  rw [← each q] at hu
  obtain ⟨q',hz,e⟩ := Option.bind_eq_some_iff.mp hu
  obtain rfl : q = q' := by change (List.range 2)[q]? = some q' at hz; rw [List.getElem?_range hq] at hz; exact Option.some.inj hz
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at e
  obtain ⟨rd,hrd,y,hy,ds,hds,rfl⟩ := e
  obtain ⟨_,rfl⟩ := side_at hy
  have sum (acc : Bool) := h.sum_list (t := t) (a := descOf 1073758272 (67712 + 1024 * g + 2 * j)) (b := descOf 1073758272 (72832 + 1024 * g + 2 * j)) (sa := sa) (sb := sb)
    (acc := acc) hd hq
  obtain rfl := Option.some.inj ((sum _).symm.trans hds)
  rw [sumCells_full]
  refine ⟨hq,?_⟩
  obtain rfl := Option.some.inj ((h.reads_at hd (operands_begin.1 g hg j hj) (operands_begin.2 g hg j hj) hj (by unfold bufA; omega) (by unfold bufB; omega) ha hb hq).symm.trans hrd)
  rw [show (Eₜ).arch = Env.b300 from h.arch] at path
  by_cases on : acc = 0
  · subst on
    rw [show ((0 : Nat) != 0) = false from rfl]
    refine ⟨told.unit q 0,told.unit q 1,told.unit q 2,told.unit q 3,told.unit q 4,_,[],.inl ⟨rfl,rfl⟩,rfl,208 * (i % 2),descOf 1073758272 (67712 + 1024 * g + 2 * j),descOf 1073758272 (72832 + 1024 * g + 2 * j),sa,sb,q,pick.num,θ,path,rfl⟩
  · have yes : (acc != 0) = true := by simpa using on
    rw [yes] at path ⊢
    refine ⟨told.unit q 0,told.unit q 1,told.unit q 2,told.unit q 4,told.unit q 5,_,[told.unit q 3],.inr ⟨on,_,rfl⟩,rfl,208 * (i % 2),descOf 1073758272 (67712 + 1024 * g + 2 * j),descOf 1073758272 (72832 + 1024 * g + 2 * j),sa,sb,q,pick.num,θ,path,rfl⟩

/-- **What a unit of a multiply does** at each cell it reaches, and which shared bytes it reads. -/
theorem Contract.multiply_units (h : Contract ℓ text.program) {i g j sa sb acc : Nat} (hg : g < 5) (hj : j < 4) (ha : sa + 4 ≤ 512) (hb : sb + 8 ≤ 512) (run : Took Eₜ s (GemmFp4.multiply i g j sa sb acc) r z) :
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

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Contract.multiply_list
