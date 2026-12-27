import Kernels.GatedDelta.Spell
import Kernels.GatedDelta.ProductCells
import Kernels.GatedDelta.ProductSteps

/-! # A list of steps spells the cues of its steps -/

namespace Lachesis.GatedDelta
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {i n m : Nat} {S : List Line}

/-! ## The uses of a product -/

/-- The buffer of a number of the text, in shared or in Tensor Memory. -/
def Zone.at (tensor : Bool) (o : Nat) : Zone :=
  (([.query,.key,.value,.inverse,.weights,.output,.gate,.prod,.beta,.state,.mixed,.rounded,.kk,.solved,.rest,.decayed] : List Zone).find? fun z =>
    z.tensor == tensor && Nat.ble z.base o && Nat.blt o (z.base + z.size*z.depth)).getD .state

namespace Slice
variable (x : Slice)

def issued : AsyncOp := .mma x.dst (x.shape.id.m,x.shape.id.n)

/-- Both operands are read somewhere in their stage; the result is added to its columns, or written there. -/
def uses (j : Nat) : List Use :=
  [{ zone := .at x.fromTensor x.left, j := j, how := some x.issued, operand := some (if x.fromTensor then .tmem else .src) },
   { zone := .at false x.right, j := j, how := some x.issued, operand := some .src }] ++
  (if x.acc then [{ zone := .at true x.dst, j := j, part := .rows (x.shape.id.m/4) x.shape.id.n x.dst, how := some x.issued, operand := some .acc }] else []) ++
  [{ zone := .at true x.dst, j := j, part := .rows (x.shape.id.m/4) x.shape.id.n x.dst, how := some x.issued, write := true }]

/-- The operand from `o`, `len` long, lies in the stage `r` of its buffer. -/
def within (tensor : Bool) (o len r : Nat) : Bool :=
  let z := Zone.at tensor o
  z.tensor == tensor && Nat.ble (z.base + z.size*(r % z.depth)) o && Nat.ble (o+len) (z.base + z.size*(r % z.depth) + z.size) && Nat.ble 1 z.depth &&
    (tensor || Nat.beq (z.base%128) 0 && Nat.beq (z.size%128) 0)

/-- What the product of stage `r` needs for its uses. -/
def right_ (r : Nat) : Bool :=
  within x.fromTensor x.left (if x.fromTensor then 8 else 8096) r && within false x.right (if x.shape.id.transB then 10240 else 8096) r &&
    (!x.fromTensor || Nat.ble (x.left+8) x.dst || Nat.ble (x.dst+x.shape.id.n) x.left) && Nat.beq (x.left%2) 0 && Nat.beq (x.right%2) 0 &&
    within true x.dst x.shape.id.n r

private theorem swizzle_in {L i lo hi : Nat} (e : L % 2 = 0) (h0 : lo % 128 = 0) (h1 : hi % 128 = 0) (le : lo ≤ L) (lt : L < hi) (hi' : i < 2) :
    lo ≤ (L ^^^ (16 * ((L / 128 + 8 - 0) % (128 / 16)))) + i ∧ (L ^^^ (16 * ((L / 128 + 8 - 0) % (128 / 16)))) + i < hi := by
  generalize hm : 16 * ((L / 128 + 8 - 0) % (128 / 16)) = m
  have a : (L ^^^ m) / 2^7 = L / 2^7 := by rw [Nat.xor_div_two_pow,show m / 2^7 = 0 by omega,Nat.xor_zero]
  have b : (L ^^^ m) % 2^1 = 0 := by rw [Nat.xor_mod_two_pow,e,show m % 2^1 = 0 by omega,Nat.xor_zero]
  omega

theorem panel_in {c o lo hi : Nat} {tr : Bool} (even : o%2 = 0) (h0 : lo % 128 = 0) (h1 : hi % 128 = 0) (le : lo ≤ o) (lt : o + (if tr then 10240 else 8096) ≤ hi) :
    ∀ l ∈ shCells c o tr, ∃ b, (lo ≤ b ∧ b < hi) ∧ l = sm c b := by
  intro l hl
  obtain ⟨r,hr,hl⟩ := List.mem_flatMap.1 hl
  obtain ⟨j,hj,hl⟩ := List.mem_flatMap.1 hl
  obtain ⟨i,hi',rfl⟩ := List.mem_map.1 hl
  rw [List.mem_range] at hr hj hi'
  have : 1024+lo ≤ (desc tr o).address tr 2 r j + i ∧ (desc tr o).address tr 2 r j + i < 1024+hi := by
    cases tr <;> simp only [desc,Desc.address,adr,Bool.false_eq_true,↓reduceIte,show ¬128 = 0 by decide] at lt hr ⊢ <;>
      apply swizzle_in <;> omega
  exact ⟨_,⟨by omega,by omega⟩,rfl⟩

theorem within_le {tensor : Bool} {o len r : Nat} (h : within tensor o len r = true) :
    let z := Zone.at tensor o
    z.tensor = tensor ∧ z.base + z.size*(r % z.depth) ≤ o ∧ o+len ≤ z.base + z.size*(r % z.depth) + z.size ∧ (tensor = false → z.base%128 = 0 ∧ z.size%128 = 0) := by
  simp only [within,Bool.and_eq_true,beq_iff_eq,Nat.ble_eq,Bool.or_eq_true,Nat.beq_eq] at h ⊢
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,-⟩,h4⟩ := h
  exact ⟨h1,h2,h3,fun e => h4.resolve_left (by simp [e])⟩

theorem dRow (r : Nat) : x.op.dRow r = if x.shape = .square then 32*(r/16)+r%16 else r := by
  obtain ⟨s,_,_,_,_⟩ := x
  cases s <;> simp [Mma.dRow,op,Shape.id]

theorem mem_dCells {c : Nat} {l : Loc} : l ∈ x.dCells c ↔ ∃ r < 128, r % 32 < x.shape.id.m/4 ∧ ∃ o, x.dst ≤ o ∧ o < x.dst + x.shape.id.n ∧ l = .cell c r o := by
  have row {r : Nat} (h : r < x.shape.id.m) : x.op.dRow r < 128 ∧ x.op.dRow r % 32 < x.shape.id.m/4 := by
    rw [dRow]
    cases e : x.shape <;> rw [e] at h <;> simp only [Shape.id,reduceCtorEq,ite_true,ite_false] at h ⊢ <;> omega
  constructor
  · intro h
    obtain ⟨r,hr,h⟩ := List.mem_flatMap.1 h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.1 h
    rw [List.mem_range] at hr hj
    exact ⟨_,(row hr).1,(row hr).2,_,by omega,by omega,rfl⟩
  · rintro ⟨r,h1,h2,o,h3,h4,rfl⟩
    obtain ⟨r',hr,e⟩ : ∃ r' < x.shape.id.m, x.op.dRow r' = r := by
      simp only [dRow]
      cases e : x.shape <;> rw [e] at h2 <;> simp only [Shape.id,reduceCtorEq,ite_true,ite_false] at h2 ⊢
      · exact ⟨16*(r/32)+r%32,by omega,by omega⟩
      · exact ⟨r,h1,rfl⟩
      · exact ⟨r,h1,rfl⟩
    refine List.mem_flatMap.2 ⟨r',List.mem_range.2 hr,List.mem_map.2 ⟨o-x.dst,List.mem_range.2 (by omega),?_⟩⟩
    rw [e,Nat.add_sub_cancel' h3]

private theorem map_fst {α γ : Type} (l : List α) (f : α × Nat → γ) (g : α → γ) (e : ∀ y, f y = g y.1) : l.zipIdx.map f = l.map g := by
  rw [show f = g ∘ Prod.fst from funext e,← List.map_map,List.zipIdx_map_fst]

/-- **The uses are the product's.** -/
theorem uses_ok {j r : Nat} (h : x.right_ r = true)
    (ha : r % (Zone.at x.fromTensor x.left).depth = (n+j) % (Zone.at x.fromTensor x.left).depth)
    (hb : r % (Zone.at false x.right).depth = (n+j) % (Zone.at false x.right).depth)
    {u : Told} {v : Pick} : Uses t n (x.uses j) (x.record t.1 u v) := by
  simp only [right_,Bool.and_eq_true,Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨h1,h2⟩,off⟩,even⟩,even'⟩,-⟩ := h
  have wa := within_le h1
  have wb := within_le h2
  dsimp only at wa wb
  rw [ha] at wa
  rw [hb] at wb
  have inA : ∀ l ∈ x.aCells t.1, Use.Cells { zone := .at x.fromTensor x.left, j := j } t n l := by
    intro l hl
    unfold aCells at hl
    unfold Use.Cells
    simp only [wa.1]
    split at hl
    · next e =>
      rw [e] at wa ⊢
      obtain ⟨r,hr,o,ho,rfl⟩ := mem_rectangle.1 hl
      simp only [ite_true] at wa ⊢
      exact ⟨r,hr,_,⟨by omega,by omega⟩,rfl⟩
    · next e =>
      have e : x.fromTensor = false := by simpa using e
      have z := wa.2.2.2 e
      rw [e] at wa z ⊢
      simp only [Bool.false_eq_true,ite_false] at wa ⊢
      have : (Zone.at false x.left).size * ((n+j) % (Zone.at false x.left).depth) % 128 = 0 := by rw [Nat.mul_mod,z.2,Nat.zero_mul]
      exact panel_in even (by omega) (by omega) wa.2.1 (by simpa using wa.2.2.1) l hl
  have inB : ∀ l ∈ x.bCells t.1, Use.Cells { zone := .at false x.right, j := j } t n l := by
    intro l hl
    unfold Use.Cells
    simp only [wb.1,Bool.false_eq_true,ite_false]
    have z := wb.2.2.2 rfl
    have : (Zone.at false x.right).size * ((n+j) % (Zone.at false x.right).depth) % 128 = 0 := by rw [Nat.mul_mod,z.2,Nat.zero_mul]
    exact panel_in even' (by omega) (by omega) wb.2.1 wb.2.2.1 l hl
  have e : (x.record t.1 u v).touches = [] ++ (((x.reads t.1).map fun y => (⟨some x.issued,y.1,some y.2,false,true⟩ : Touch)) ++ [⟨some x.issued,x.dCells t.1,none,true,true⟩]) := by
    simp only [Rec.touches,record,Rec.starts,List.flatten_cons,List.flatten_nil,List.append_nil,List.filterMap_cons,List.filterMap_nil,List.zipIdx_cons,List.zipIdx_nil,List.flatMap_cons,List.flatMap_nil,
      List.map_append,List.map_cons,List.map_nil,List.map_map,Function.comp_def,List.nil_append]
    refine congrArg₂ _ ?_ rfl
    exact map_fst _ _ (fun y : List Loc × AsyncOperand => (⟨some x.issued,y.1,some y.2,false,true⟩ : Touch)) fun _ => rfl
  have D (l : Loc) : (Use.Cells { zone := .at true x.dst, j := j, part := .rows (x.shape.id.m/4) x.shape.id.n x.dst } t n l) ↔ l ∈ x.dCells t.1 := (mem_dCells x).symm
  refine .of e (by simp) le_rfl (fun τ hτ => ?_) (fun w hw ww l hl => ?_) ?_
  · rcases List.mem_append.mp hτ with hτ | hτ
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hτ
      unfold reads at hy
      rcases List.mem_append.mp hy with hy | hy
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
        rcases hy with rfl | rfl
        · exact ⟨_,List.mem_append_left _ (List.mem_append_left _ (.head _)),rfl,rfl,rfl,by simp,inA⟩
        · exact ⟨_,List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _))),rfl,rfl,rfl,by simp,inB⟩
      · split at hy
        · next acc =>
          obtain rfl := List.mem_singleton.mp hy
          exact ⟨_,List.mem_append_left _ (List.mem_append_right _ (by rw [ite_eq_left acc]; exact List.mem_singleton_self _)),rfl,rfl,rfl,by simp,by exact fun l hl => (D l).mpr hl⟩
        · cases hy
    · obtain rfl := List.mem_singleton.mp hτ
      exact ⟨_,List.mem_append_right _ (.head _),rfl,rfl,rfl,fun _ => rfl,by exact fun l hl => (D l).mpr hl⟩
  · unfold uses at hw
    rcases List.mem_append.mp hw with hw | hw
    · exfalso
      rcases List.mem_append.mp hw with hw | hw
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hw; rcases hw with rfl | rfl <;> cases ww
      · split at hw
        · obtain rfl := List.mem_singleton.mp hw; cases ww
        · cases hw
    · obtain rfl := List.mem_singleton.mp hw
      exact ⟨_,List.mem_append_right _ (.head _),rfl,(D l).mp hl⟩
  · refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr (List.pairwise_of_forall_mem_list fun _ _ _ _ _ _ _ _ => .inl ⟨rfl,rfl⟩),List.pairwise_singleton _ _,fun τ hτ τ' hτ' => ?_⟩
    obtain rfl := List.mem_singleton.mp hτ'
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hτ
    intro l _ hl hl'
    obtain ⟨r,-,-,o,lo,hi,rfl⟩ := (mem_dCells x).mp hl'
    have sh {tr : Bool} {p : Nat} : ¬ Loc.cell t.1 r o ∈ shCells t.1 p tr := fun h => by
      obtain ⟨_,-,h⟩ := List.mem_flatMap.1 h
      obtain ⟨_,-,h⟩ := List.mem_flatMap.1 h
      obtain ⟨_,-,h⟩ := List.mem_map.1 h
      cases h
    unfold reads at hy
    rcases List.mem_append.mp hy with hy | hy
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl | rfl
      · exfalso
        change _ ∈ x.aCells t.1 at hl
        unfold aCells at hl
        split at hl
        · next e =>
          obtain ⟨_,-,z,hz,h⟩ := mem_rectangle.1 hl
          cases h
          simp only [e,Bool.not_true,Bool.false_or,Bool.or_eq_true,Nat.ble_eq] at off
          omega
        · exact sh hl
      · exact (sh hl).elim
    · split at hy
      · obtain rfl := List.mem_singleton.mp hy; exact .inr (.inl rfl)
      · cases hy

end Slice

/-! ## Steps -/

/-- What the act is as a cue, `pos` being its number in the body. -/
def Act.cue (pos : Nat) : Act → Cue
  | .await x back j u => ⟨pos,.wait x back j u,[]⟩
  | .commit x back j u seat => ⟨pos,.tell x back j u (.fixed seat) (some .commit),[]⟩
  | .fence f => ⟨pos,.fence f,[]⟩
  | .product _ j x => ⟨pos,.none,(x 0).uses j⟩

/-- The two have the same uses: they differ at most in where the operands start within their buffers. -/
def Slice.like (x y : Slice) : Bool :=
  decide (x.shape = y.shape) && Nat.beq x.dst y.dst && (x.acc == y.acc) && decide (Zone.at x.fromTensor x.left = Zone.at y.fromTensor y.left) && decide (Zone.at false x.right = Zone.at false y.right)

/-- The operands of a product's stages lie in the stages of the buffers, the chunks counting from multiples of `g`. -/
def Act.right_ (g : Nat) : Act → Bool
  | .product depth j x => Nat.blt 0 depth && Nat.beq (depth%g) 0 && (List.range depth).all fun r => !Nat.beq (r%g) (j%g) || (x r).right_ r && (x r).like (x 0) &&
      Nat.beq (depth % (Zone.at (x r).fromTensor (x r).left).depth) 0 && Nat.beq (depth % (Zone.at false (x r).right).depth) 0
  | _ => true

/-- The cues of a lane that wins the elections, or of one that does not. -/
def Step.cues (elect : Bool) : Nat → List Step → List Cue
  | _, [] => []
  | pos, s::ss => (if s.vote.isNone || elect then [s.act.cue pos] else []) ++ cues elect (pos+1) ss

theorem Slice.uses_eq {x y : Slice} {j : Nat} (h : x.like y = true) : x.uses j = y.uses j := by
  simp only [Slice.like,Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h
  have f : x.fromTensor = y.fromTensor := by unfold fromTensor; rw [h1]
  unfold Slice.uses Slice.issued
  rw [h1,h2,h3,h4,h5,f]

/-- Its marks are what the steps contribute. -/
theorem Step.cues_ticks {e : Bool} {ss : List Step} (pos : Nat) : ((Step.cues e pos ss).map fun c => (i,n,c)).filterMap (Line.tick t) = ss.flatMap (Step.ticks e i n) := by
  induction ss generalizing pos with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨vote,a⟩ := s
    rw [Step.cues,List.map_append,List.filterMap_append,ih,List.flatMap_cons]
    refine congrArg (· ++ _) ?_
    unfold Step.ticks
    dsimp only
    split
    · cases a <;> rfl
    · rfl

namespace Tree.Spells

theorem act {pos g : Nat} {a : Act} {q : Tree} (hg : n%g = 0) (h : a.right_ g = true) (sub : Spells t [] S q) : Spells t [] ((i,n,a.cue pos) :: S) (a.tree t.1 i n q) := by
  cases a with
  | await => exact .wait sub
  | commit => exact .signals sub
  | fence => exact .fence sub
  | product depth j x =>
    simp only [Act.right_,Bool.and_eq_true,Nat.blt_eq] at h
    have h' := List.all_eq_true.mp h.2 _ (List.mem_range.mpr (Nat.mod_lt (n+j) h.1.1))
    have e : (n+j) % depth % g = j % g := by
      rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h.1.2)),Nat.add_mod,hg,Nat.zero_add,Nat.mod_mod]
    rw [show Nat.beq ((n+j) % depth % g) (j%g) = true by rw [Nat.beq_eq]; exact e,Bool.not_true,Bool.false_or] at h'
    simp only [Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq] at h'
    have sm {z : Nat} (hz : depth % z = 0) : (n+j) % depth % z = (n+j) % z := Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hz)
    refine .cue (.calm rfl) (fun m u v r e _ _ _ => ⟨⟨rfl,trivial⟩,?_⟩) fun _ _ _ => sub
    obtain rfl : r = _ := e
    change Uses t n ((x 0).uses j) _
    rw [← Slice.uses_eq h'.1.1.2]
    exact Slice.uses_ok _ h'.1.1.1 (sm h'.1.2) (sm h'.2)

theorem steps {q : Tree} {g : Nat} (hg : n%g = 0) (sub : Spells t [] S q) {ss : List Step} (h : ss.all (fun s => s.act.right_ g) = true) (pos : Nat) :
    Spells t [] ((Step.cues (decide (elected t)) pos ss).map (fun c => (i,n,c)) ++ S) (ss.foldr (Step.tree t i n) q) := by
  induction ss generalizing pos with
  | nil => exact sub
  | cons s ss ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    have ih := ih h.2 (pos+1)
    obtain ⟨vote,a⟩ := s
    cases vote with
    | none => exact act hg h.1 ih
    | some pc =>
      refine .meet (by simp) (by simp) fun _ _ => ?_
      by_cases e : elected t
      · simp only [Step.cues,e,decide_true,Bool.or_true,ite_true] at ih ⊢
        exact act hg h.1 ih
      · simp only [Step.cues,e,decide_false,Option.isNone_some,Bool.or_false,Bool.false_eq_true,ite_false,List.nil_append] at ih ⊢
        exact ih

end Tree.Spells
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Tree.Spells.steps
