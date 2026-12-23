import Proofs.Kit.Kit

/-! # A multiply's values through the record

A row of the left operand and a column of the right one supply their elements in increasing significance. Each element can therefore be established at its own bit offset in the actual read. The accumulator and the result are indexed by the elements written (`Mma.cells`), skipping any in masked lanes. Where the measured arithmetic fixes a result, the instruction's guard fixes that cell of the packed destination write.
-/

namespace Lachesis

/-- A run of `K` adjacent `w`-bit slices is the vector cut from their enclosing slice. -/
theorem Val.parts {v : Val} {w K r : Nat} {a : Nat → Nat} (hK : 0 < K)
    (h : ∀ k < K, v.part w (K*r+k) = some (a k)) :
    ∃ y, v.part (K*w) r = some y ∧
      (⟨(List.range K).map fun k => bits y (w*k) w,Numerics.operand_length⟩ :
        { xs : List Nat // xs.length = K }) = ⟨(List.range K).map a,Numerics.operand_length⟩ := by
  have hv := h 0 hK
  cases v <;> try contradiction
  rename_i n
  refine ⟨_,rfl,Subtype.ext ?_⟩
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  have hw : w*k+w ≤ K*w := by
    rw [← Nat.mul_succ,Nat.mul_comm K w]
    exact Nat.mul_le_mul_left w hk
  have he := h k hk
  simp only [Val.part,bits,Option.some.injEq] at he ⊢
  rw [bits_mod _ _ _ _ hw,Nat.div_div_eq_div_mul,← pow_add,
    show K*w*r+w*k = w*(K*r+k) by ring]
  exact he

/-- Read one packed element from an enclosing word. A store may already
have discarded high bits beyond that word. -/
theorem Val.subpart {v : Val} {a w r y j : Nat} (hj : j < a)
    (h : v.part (a*w) r = some (y % 2^(a*w))) :
    v.part w (a*r+j) = some (y / 2^(w*j) % 2^w) := by
  have he : w*j+w ≤ a*w := by
    rw [← Nat.mul_succ,Nat.mul_comm a w]
    exact Nat.mul_le_mul_left w hj
  cases v <;> try contradiction
  simp only [Val.part,bits,Option.some.injEq] at h ⊢
  rw [← bits_mod y _ _ _ he,← h,bits_mod _ _ _ _ he,Nat.div_div_eq_div_mul,← pow_add,
    show a*w*r+w*j = w*(a*r+j) by ring]

#print axioms Val.subpart

namespace Mma

variable {x : Mma} {f : List Nat → List Nat → (a b : { xs : List Nat // xs.length = x.kind.k }) → Nat → Option Nat}
  {row col c n : Nat} {A B : Val} {a b : Nat → Nat}

/-- A CTA's cells of D, row by row, where no lane is masked. -/
theorem cells_side {k h : Nat} (hm : x.masks = []) (hr : row < x.m/k) (hc : col < x.n) :
    (x.cells k h)[x.n*row+col]? = some (row,col) := by
  rw [cells_of_masks hm,List.flatMap_def,flatten_getElem? (n := x.n) (fun _ h => by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    simp) hc]
  simp [List.getElem?_range hr,List.getElem?_range hc]

/-- The result at the `i`th element that the `h`-th of `k` CTAs writes, row `row`'s column `col`, with and without
accumulation. Column `col` of B is in the read of the CTA that holds it. -/
theorem outs_cell {vs : List Val} {i k h : Nat} (hsc : x.scales = none) (hk : x.kind.block = none) (hcell : (x.cells k h)[i]? = some (row, col))
    (hA : vs[0]? = some A) (hB : vs[1+col/(x.n/k)]? = some B)
    (ha : ∀ q < x.kind.k, A.part (x.kind.bits) (x.kind.k*row+q) = some (a q))
    (hb : ∀ q < x.kind.k, B.part (x.kind.bits) (x.kind.k*(col%(x.n/k))+q) = some (b q))
    (hC : (if x.accumulate then (vs[1+k]?).bind (·.part 32 i) else some 0) = some c) :
    (x.outs f vs k h)[i]? = some (f [] [] ⟨(List.range x.kind.k).map a,Numerics.operand_length⟩
      ⟨(List.range x.kind.k).map b,Numerics.operand_length⟩ c) := by
  have pos : 0 < x.kind.k := by cases x.kind <;> decide
  obtain ⟨_,hp,hpa⟩ := Val.parts pos ha
  obtain ⟨_,hq,hpb⟩ := Val.parts pos hb
  unfold outs
  simp only [MmaKind.width_unscaled hk,List.getElem?_map,List.getElem?_zipIdx,hcell,
    Option.map_some,Option.bind_some,Option.bind_eq_bind,Nat.zero_add,hA,hB,hp,hq,hsc]
  rw [hpa,hpb]
  split at hC
  next h =>
    obtain ⟨v,hv,hc'⟩ := Option.bind_eq_some_iff.mp hC
    rw [ite_eq_left h,hv,Option.bind_some,hc',Option.bind_some]
  next h => rw [ite_eq_right h,Option.some.inj hC]

private theorem packed_cell {ws : List Nat} {os : List (Option Nat)} {j : Nat}
    (hlen : ws.length = os.length)
    (hz : ∀ p ∈ os.zip ws, p.2 < 2 ^ 32 ∧ p.1.all (· == p.2))
    (ho : os[j]? = some (some n)) :
    (Val.num (ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0)).part 32 j = some n := by
  have hb : ∀ w ∈ ws, w < 2^32 := by
    intro w hw
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hw
    have hi' : i < os.length := hlen ▸ (List.getElem?_eq_some_iff.mp hi).1
    have h : (os.zip ws)[i]? = some (os[i],w) :=
      List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem hi',hi⟩
    exact (hz _ (List.mem_of_getElem? h)).1
  have hj : j < ws.length := hlen.symm ▸ (List.getElem?_eq_some_iff.mp ho).1
  have hw := List.getElem?_eq_getElem hj
  have h : (os.zip ws)[j]? = some (some n,ws[j]) := List.getElem?_zip_eq_some.mpr ⟨ho,hw⟩
  have he := (hz _ (List.mem_of_getElem? h)).2
  simp only [Option.all_some,beq_iff_eq] at he
  simp only [Val.part,bits_pack ws hb _ _ hw,he]

/-- **One cell of the write that a multiply makes in the `h`-th CTA it spans**, from the recorded reads of A, of the B
that holds its column, and of C. The masks need only leave the cell written, and nothing is assumed of the rest of the
result. -/
theorem cell_side {R L : Type} [DecidableEq R] {env : Env R L} {s s' : TState R} {r : StepOut L}
    {k : MmaKind} {d sa sb i en : Src R} {o : Nat} {aT : Option Nat} {ms : List (Src R)} {sc : Option ((Src R × Nat) × (Src R × Nat))}
    {cs : List (List Val × List Nat)} {fa fb fd : List L} {oa ob : AsyncOperand} {pos D h : Nat} {ss : List (Side L)}
    (hp : env.sides = some ss) (hh : h < ss.length) (hx : env.mmaOf s k d o sa aT sb i ms sc en = some x)
    (hs : Instr.step env s (.mma k d o sa aT sb i ms sc en) cs = some (r,s'))
    (hf : x.arith env.arch = some f) (hcell : (x.cells ss.length h)[x.n*row+col]? = some (row,col)) (hsc : x.scales = none)
    (hA : (r.unit[h]?).bind (·[0]?) = some ⟨fa,.read .weak (.feed oa) A⟩)
    (hB : (r.unit[h]?).bind (·[1+col/(x.n/ss.length)]?) = some ⟨fb,.read .weak (.feed ob) B⟩)
    (hD : (r.unit[h]?).bind (·[pos]?) = some ⟨fd,.write .weak D⟩)
    (ha : ∀ q < x.kind.k, A.part (x.kind.bits) (x.kind.k*row+q) = some (a q))
    (hb : ∀ q < x.kind.k, B.part (x.kind.bits) (x.kind.k*(col%(x.n/ss.length))+q) = some (b q))
    (hC : if x.accumulate then ∃ (C : Val) (fp : List L) (op : AsyncOperand),
      (r.unit[h]?).bind (·[1+ss.length]?) = some ⟨fp,.read .weak (.feed op) C⟩ ∧
      C.part 32 (x.n*row+col) = some c else c = 0)
    (hout : f [] [] ⟨(List.range x.kind.k).map a,Numerics.operand_length⟩
      ⟨(List.range x.kind.k).map b,Numerics.operand_length⟩ c = some n) :
    (Val.num D).part 32 (x.n*row+col) = some n := by
  simp only [Instr.step,Option.bind_eq_bind,hx,hp,Option.bind_some,Option.bind_eq_some_iff,guard,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at hs
  obtain ⟨_,hok,g,hg,us,hus,rfl,rfl⟩ := hs
  obtain rfl := Option.some.inj (hf.symm.trans hg)
  have passed {p : Prop} [Decidable p] {u : Unit} (hp : (if p then some () else failure) = some u) : p := by
    split at hp
    · assumption
    · cases hp
  have hok := passed hok
  obtain ⟨len,get⟩ := Front.mapM_getElem? hus
  have hcs : h < cs.length := hok.2 ▸ hh
  have inside : h < us.length := by rw [len,List.length_zip,List.length_range,hok.2,min_self]; exact hh
  have hu : us[h]? = some us[h] := List.getElem?_eq_getElem inside
  have got := get h
  rw [hu,show ((List.range ss.length).zip cs)[h]? = some (h,cs[h]) from
    List.getElem?_zip_eq_some.mpr ⟨List.getElem?_range hh,List.getElem?_eq_getElem hcs⟩] at got
  rcases hcw : cs[h] with ⟨vs,ws⟩
  simp only [hcw,Option.bind_some,Option.bind_eq_some_iff] at got
  obtain ⟨rd,_,_,_,ds,_,_,hg',eq⟩ := got
  obtain ⟨hv,hlen,hz⟩ := passed hg'
  have eq := Option.some.inj eq
  simp only [hu,Option.bind_some] at hA hB hC hD
  rw [← eq] at hA hB hC hD
  let reads : List (Access L Nat .unit) :=
    (rd.zip vs).map fun ((fp,op),v) => ⟨fp,.read .weak (.feed op) v⟩
  let write : List (Access L Nat .unit) :=
    if ds.isEmpty then [] else [⟨ds,.write .weak (ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0)⟩]
  have read {j : Nat} {fp : List L} {op : AsyncOperand} {v : Val}
      (hv : (reads ++ write)[j]? = some ⟨fp,.read .weak (.feed op) v⟩) : vs[j]? = some v := by
    by_cases hj : j < reads.length
    · rw [List.getElem?_append_left hj] at hv
      unfold reads at hv
      rw [List.getElem?_map] at hv
      obtain ⟨⟨⟨_,_⟩,_⟩,he,he'⟩ := Option.map_eq_some_iff.mp hv
      cases he'
      exact (List.getElem?_zip_eq_some.mp he).2
    · rw [List.getElem?_append_right (by omega)] at hv
      have hm := List.mem_of_getElem? hv
      unfold write at hm
      split at hm <;> simp at hm
  have hcin : (if x.accumulate then (vs[1+ss.length]?).bind (·.part 32 (x.n*row+col)) else some 0) = some c := by
    split at hC
    next h =>
      obtain ⟨C,fp,op,hC,he⟩ := hC
      rw [ite_eq_left h,read hC]
      exact he
    next h => rw [ite_eq_right h,hC]
  have ho := outs_cell (f := f) (h := h) hsc (unscaled hok.1 hsc) hcell (read hA) (read hB) ha hb hcin
  rw [hout] at ho
  rcases List.mem_append.mp (List.mem_of_getElem? hD) with h | h
  · simp at h
  · split at h
    · contradiction
    · simp at h
      obtain ⟨-,rfl⟩ := h
      exact packed_cell hlen hz ho

/-- The same on one CTA. -/
theorem cell {R L : Type} [DecidableEq R] {env : Env R L} {s s' : TState R} {r : StepOut L}
    {k : MmaKind} {d sa sb i en : Src R} {o : Nat} {aT : Option Nat} {ms : List (Src R)} {sc : Option ((Src R × Nat) × (Src R × Nat))}
    {cs : List (List Val × List Nat)} {fa fb fd : List L} {oa ob : AsyncOperand} {pos D : Nat}
    (hp : env.pair = none) (hx : env.mmaOf s k d o sa aT sb i ms sc en = some x)
    (hs : Instr.step env s (.mma k d o sa aT sb i ms sc en) cs = some (r,s'))
    (hf : x.arith env.arch = some f) (hmask : x.masks = []) (hsc : x.scales = none)
    (hr : row < x.m) (hc : col < x.n)
    (hA : (r.unit[0]?).bind (·[0]?) = some ⟨fa,.read .weak (.feed oa) A⟩)
    (hB : (r.unit[0]?).bind (·[1]?) = some ⟨fb,.read .weak (.feed ob) B⟩)
    (hD : (r.unit[0]?).bind (·[pos]?) = some ⟨fd,.write .weak D⟩)
    (ha : ∀ k < x.kind.k, A.part (x.kind.bits) (x.kind.k*row+k) = some (a k))
    (hb : ∀ k < x.kind.k, B.part (x.kind.bits) (x.kind.k*col+k) = some (b k))
    (hC : if x.accumulate then ∃ (C : Val) (fp : List L) (op : AsyncOperand),
      (r.unit[0]?).bind (·[2]?) = some ⟨fp,.read .weak (.feed op) C⟩ ∧
      C.part 32 (x.n*row+col) = some c else c = 0)
    (hout : f [] [] ⟨(List.range x.kind.k).map a,Numerics.operand_length⟩
      ⟨(List.range x.kind.k).map b,Numerics.operand_length⟩ c = some n) :
    (Val.num D).part 32 (x.n*row+col) = some n :=
  cell_side (ss := [.own]) (h := 0) (by simp [Env.sides,hp]) (by simp) hx hs hf (cells_side hmask (by simpa using hr) hc) hsc hA
    (by simpa [Nat.div_eq_of_lt hc] using hB) hD ha (by simpa [Nat.mod_eq_of_lt hc] using hb) (by simpa using hC) hout

#print axioms cell_side
#print axioms cell

end Mma
end Lachesis
