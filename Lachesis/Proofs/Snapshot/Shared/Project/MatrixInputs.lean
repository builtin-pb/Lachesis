import Proofs.Snapshot.Shared.Project.Matrix

/-! # What a multiply reads

One inversion of the model's list serves every kernel: which operands there are, in which order, and which bytes or cells. -/
namespace Lachesis.Project
open Front Flow

variable {L : Type} {e : Env Nat L} {x : Mma} {ss : List (Side L)} {h : Nat}
  {rd : List (List L × AsyncOperand)} {fp : List L} {c : Side L}

/-- The bytes of `m` rows of a shared operand of type `code`, in a side's CTA. -/
def rowsOf (e : Env Nat L) (kind : MmaKind) (c : Side L) (d : Nat) (tr : Bool) (m code : Nat) : Option (List L) :=
  (Desc.of d).bind fun dc => ((List.range m).flatMap fun r =>
    ((List.range (kind.k * kind.bits / 8 / kind.bytes)).filter fun k =>
        k * kind.bytes % 16 * kind.bits < 16 * kind.width code).flatMap fun k =>
      (List.range kind.bytes).map fun j => e.window + dc.address tr kind.bytes r k + j).mapM
      fun a => (c.sh a).bind fun p => e.locate p.1 1 p.2

def MatrixRows (e : Env Nat L) (kind : MmaKind) (c : Side L)
    (d : Nat) (tr : Bool) (m : Nat) (fp : List L) : Prop := ∃ code, rowsOf e kind c d tr m code = some fp

/-- Cells the thread names in its own CTA, in a side's. -/
def MatrixCells (e : Env Nat L) (c : Side L) (fp : List L) : Prop :=
  ∃ (ns : List Nat) (ls : List L), ns.mapM (e.locate (.sp .tmem) 1) = some ls ∧ ls.mapM c.tm = some fp

private theorem each {A B : Type} {f : A → Option B} {op : AsyncOperand} : ∀ {xs : List A} {ys : List (B × AsyncOperand)},
    (xs.mapM fun a => (f a).map (·,op)) = some ys → ∃ zs, ys = zs.map (·,op) ∧ List.Forall₂ (fun a z => f a = some z) xs zs
  | [], _, h => by cases h; exact ⟨[],rfl,.nil⟩
  | x :: xs, _, h => by
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Option.map_eq_some_iff] at h
    obtain ⟨_,⟨z,hz,rfl⟩,_,tl,rfl⟩ := h
    obtain ⟨zs,rfl,all⟩ := each tl
    exact ⟨z :: zs,rfl,.cons hz all⟩

/-- The model's list, a step for each operand. -/
theorem listed : e.mmaReads x ss h = (ss[h]?).bind fun c =>
    (if x.aTmem then ((e.span x.a (x.m/ss.length) (x.kind.k*x.kind.bits/32)).bind (·.mapM c.tm)).map (·,AsyncOperand.tmem)
      else (rowsOf e x.kind c x.a x.transA (x.m/ss.length) x.atype).map (·,.src)).bind fun A =>
    (ss.mapM fun c => (rowsOf e x.kind c x.b x.transB (x.n/ss.length) x.btype).map (·,AsyncOperand.src)).bind fun Bs =>
    (if x.accumulate then (e.mmaCells x c.tm ss.length h).map fun ds => if ds.isEmpty then [] else [(ds,AsyncOperand.acc)] else some []).bind fun acc =>
    (match x.scales with
      | none => some []
      | some s => (((List.range (x.m/ss.length)).map fun r => tmemAt s.a r (r/32)).mapM (e.locate (.sp .tmem) 1)).bind (·.mapM c.tm) |>.bind fun fa =>
        (((List.range 4).flatMap fun p => (List.range x.n).map fun j => tmemAt s.b (32*p+j%32) (j/32)).mapM (e.locate (.sp .tmem) 1)).bind (·.mapM c.tm)
          |>.bind fun fb => some [(fa,AsyncOperand.tmem),(fb,AsyncOperand.tmem)]).bind fun fs => some (A :: Bs ++ acc ++ fs) := by
  unfold Env.mmaReads
  refine Option.bind_congr fun c _ => ?_
  by_cases a : x.aTmem = true <;> by_cases b : x.accumulate = true <;> cases s : x.scales <;>
    simp only [a,b,ite_true,ite_false,Bool.false_eq_true,Option.bind_eq_bind,Option.pure_def,Option.bind_assoc,Option.bind_some,rowsOf]

/-- **What a multiply's unit reads, in order**: its side's rows of `A`, each side's columns of `B`, the accumulator if it adds,
and scale factors. -/
theorem matrixReads (reads : e.mmaReads x ss h = some rd) : ∃ (c : Side L) (A : List L × AsyncOperand) (Bs : List (List L))
    (acc fs : List (List L × AsyncOperand)), ss[h]? = some c ∧ rd = A :: Bs.map (·,.src) ++ acc ++ fs ∧
    (x.aTmem = true ∧ A.2 = .tmem ∧ MatrixCells e c A.1 ∨
      x.aTmem = false ∧ A.2 = .src ∧ MatrixRows e x.kind c x.a x.transA (x.m/ss.length) A.1) ∧
    List.Forall₂ (fun c => MatrixRows e x.kind c x.b x.transB (x.n/ss.length)) ss Bs ∧
    (x.accumulate = false ∧ acc = [] ∨ x.accumulate = true ∧ ∃ ds, e.mmaCells x c.tm ss.length h = some ds ∧
      acc = if ds.isEmpty then [] else [(ds,.acc)]) ∧
    (x.scales = none → fs = []) ∧ ∀ p ∈ fs, p.2 = .tmem ∧ MatrixCells e c p.1 := by
  rw [listed] at reads
  obtain ⟨c,hc,reads⟩ := Option.bind_eq_some_iff.mp reads
  obtain ⟨A,ha,reads⟩ := Option.bind_eq_some_iff.mp reads
  obtain ⟨_,hbs,reads⟩ := Option.bind_eq_some_iff.mp reads
  obtain ⟨acc,hd,reads⟩ := Option.bind_eq_some_iff.mp reads
  obtain ⟨fs,hf,reads⟩ := Option.bind_eq_some_iff.mp reads
  obtain ⟨Bs,rfl,hb⟩ := each hbs
  cases reads
  have cells {ns : List Nat} {fp : List L} (h : ((ns.mapM (e.locate (.sp .tmem) 1)).bind (·.mapM c.tm)) = some fp) : MatrixCells e c fp :=
    have ⟨ls,a,b⟩ := Option.bind_eq_some_iff.mp h; ⟨ns,ls,a,b⟩
  refine ⟨c,A,Bs,acc,fs,hc,rfl,?_,hb.imp fun _ _ h => ⟨_,h⟩,?_,fun no => ?_,fun p hp => ?_⟩
  · split at ha <;> obtain ⟨fp,eq,rfl⟩ := Option.map_eq_some_iff.mp ha
    · exact .inl ⟨by assumption,rfl,cells eq⟩
    exact .inr ⟨by simpa using (by assumption : ¬x.aTmem = true),rfl,_,eq⟩
  · split at hd
    · obtain ⟨ds,eq,rfl⟩ := Option.map_eq_some_iff.mp hd
      exact .inr ⟨by assumption,ds,eq,rfl⟩
    cases hd
    exact .inl ⟨by simpa using (by assumption : ¬x.accumulate = true),rfl⟩
  · rw [no] at hf; cases hf; rfl
  split at hf
  · cases hf; cases hp
  obtain ⟨fa,one,hf⟩ := Option.bind_eq_some_iff.mp hf
  obtain ⟨fb,two,hf⟩ := Option.bind_eq_some_iff.mp hf
  cases hf
  rcases List.mem_cons.mp hp with rfl|hp
  · exact ⟨rfl,cells one⟩
  cases List.mem_singleton.mp hp
  exact ⟨rfl,cells two⟩

/-- A shared read is the side's `A` or one of the sides' `B`s. -/
theorem matrixRows (reads : e.mmaReads x ss h = some rd) (mem : (fp,.src) ∈ rd) :
    ∃ c ∈ ss, (ss[h]? = some c ∧ x.aTmem = false ∧ MatrixRows e x.kind c x.a x.transA (x.m / ss.length) fp) ∨
      MatrixRows e x.kind c x.b x.transB (x.n / ss.length) fp := by
  obtain ⟨c,A,Bs,acc,fs,hc,rfl,ha,hb,hd,_,hf⟩ := matrixReads reads
  simp only [List.cons_append,List.mem_cons,List.mem_append,List.mem_map] at mem
  rcases mem with rfl|(⟨B,mem,eq⟩|mem)|mem
  · rcases ha with ⟨_,no,_⟩|⟨no,_,rows⟩
    · cases no
    exact ⟨c,List.mem_of_getElem? hc,.inl ⟨hc,no,rows⟩⟩
  · cases eq
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
    have ⟨len,all⟩ := List.forall₂_iff_get.mp hb
    exact ⟨ss[i],List.getElem_mem (by omega),.inr (all i (by omega) hi)⟩
  · rcases hd with ⟨_,rfl⟩|⟨_,ds,_,rfl⟩
    · cases mem
    split at mem <;> simp at mem
  cases (hf _ mem).1

theorem MatrixRows.byte {d tr m} {kind : MmaKind} (rows : MatrixRows e kind c d tr m fp)
    {dc : Desc} (dec : Desc.of d = some dc) {l : L} (mem : l ∈ fp) :
    ∃ r < m, ∃ k < kind.k * kind.bits / 8 / kind.bytes, ∃ j < kind.bytes,
      ∃ w a, c.sh (e.window + dc.address tr kind.bytes r k + j) = some (w,a) ∧
        e.locate w 1 a = some l := by
  obtain ⟨_,rows⟩ := rows
  obtain ⟨_,desc,all⟩ := Option.bind_eq_some_iff.mp rows
  cases Option.some.inj (desc.symm.trans dec)
  obtain ⟨p,hp,eq⟩ := mapM_mem all l mem
  obtain ⟨r,hr,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨k,hk,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨w,a⟩,toC,here⟩ := Option.bind_eq_some_iff.mp eq
  exact ⟨r,List.mem_range.mp hr,k,List.mem_range.mp (List.mem_filter.mp hk).1,j,List.mem_range.mp hj,w,a,toC,here⟩

/-- A shared read is of bytes its side finds. -/
theorem MatrixRows.reach {d tr m} {kind : MmaKind} (rows : MatrixRows e kind c d tr m fp) {l : L} (mem : l ∈ fp) :
    ∃ n w a, c.sh n = some (w,a) ∧ e.locate w 1 a = some l := by
  obtain ⟨_,dec,_⟩ := Option.bind_eq_some_iff.mp rows.choose_spec
  obtain ⟨_,_,_,_,_,_,w,a,at_⟩ := rows.byte dec mem
  exact ⟨_,w,a,at_⟩

end Lachesis.Project
