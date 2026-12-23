import Proofs.Snapshot.Fp8Gemm.Numeric.Within
import Proofs.Snapshot.Fp8Gemm.Valid.Valid

/-! # The kernel's executions compute

What the bound asks of an execution beside its output holds of every complete one: numbers are kept in bytes, apart from
the cells of Tensor Memory, which only multiplies write numbers to. -/
namespace Lachesis.Gemm.Numeric
open Front Project Flow Result

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {win : Nat → Nat → Fin 32} (F : Valid.Known v win) {e r s w g : E} {l : Loc} {m : Nat}

include v in
/-- Every location but a cell is a byte. -/
theorem byte_wide (no : ∀ u r c, l ≠ .cell u r c) : (G.space l).bits = 8 := by
  have ⟨_,_,_,_,_,_,_,sp,_⟩ := v.index.part.events
  rw [sp]
  cases l with
  | cell => exact absurd rfl (no _ _ _)
  | byte _ o _ =>
    rcases o with _|⟨_,_|_⟩
    · change (if _ then Space.param else Space.global).bits = 8
      split <;> rfl
    · rfl
    rfl
  | _ => rfl

include F

/-- A number in a cell is a multiply's. -/
theorem number_cell {u r c : Nat} (wr : G.Writes e) (at_ : G.In e (.cell u r c)) (num : G.wv e = .num m) :
    ∃ (g : E) (fp : List Loc), G.ev e = .unit g ⟨fp,.write .weak m⟩ := by
  have ni : ¬G.IsInit e := by
    intro init
    obtain ⟨l',z,hw⟩ := init
    obtain rfl : l' = .cell u r c := by simpa [Exec.In,Exec.fp,hw,eq_comm] using at_
    have : G.wv e = .unheld := by
      rw [Exec.wv,hw]
      exact v.index.part.events.initial_value hw
    rw [num] at this; cases this
  have wrote {g : E} {y : Access Loc E .unit} (ev : G.ev e = .unit g y) (kind : (∃ w : Nat, y.op = .write .weak w) ∨ ∃ x, y.op = .read .weak (.feed .acc) x) :
      ∃ (g : E) (fp : List Loc), G.ev e = .unit g ⟨fp,.write .weak m⟩ := by
    obtain ⟨fp,op⟩ := y
    rcases kind with ⟨n,rfl⟩|⟨_,rfl⟩
    · simp [Exec.wv,Exec.acc?,ev] at num
      exact ⟨g,fp,by rw [ev,num]⟩
    simp [Exec.Writes,Exec.acc?,ev,Op.writes] at wr
  obtain ⟨u',rfl,n,acc⟩ := Cells.cover F.full at_ (.inr wr) ni
  cases acc with
  | grant pair lead zero live line name ev =>
    have := (Valid.grant_value F.full (.grant pair lead zero live line name ev) at_).2
    rw [num] at this; cases this
  | mul _ _ _ _ _ _ _ _ ev _ kind => exact wrote ev (kind.imp_right fun k => k.1)
  | load _ _ _ _ _ _ _ ev => simp [Exec.Writes,Exec.acc?,ev,Op.writes] at wr
  | free cta zero live line name ev =>
    obtain ⟨n,rfl⟩ := F.free_finds (row := r) (col := c) (.free cta zero live line name ev) WithTop.top_ne_zero ev
    simp [Exec.wv,Exec.acc?,ev,Op.mapR,Upd.eval] at num

theorem stored (po : G.po r s) (wr : G.Writes s) (at_ : G.In s l) (num : G.wv s = .num m) : (G.space l).bits = 8 := by
  refine byte_wide (v := v) ?_
  rintro u r c rfl
  obtain ⟨_,_,ev⟩ := number_cell F wr at_ num
  obtain ⟨_,_,_,_,_,_,_,_,ev',_⟩ := po
  cases ev.symm.trans ev'

theorem copying {p q : E × Loc} (step : Copies G p q) (num : G.wv q.1 = .num m) : (G.space q.2).bits = 8 := by
  refine byte_wide (v := v) ?_
  intro u r c eq
  obtain ⟨_,_,_,wr,_,to_,how⟩ := step
  obtain ⟨_,_,ev⟩ := number_cell F wr (eq ▸ List.mem_of_getElem? to_) num
  rcases how with ⟨_,_,ev'⟩|⟨⟨_,_,_,_,_,_,_,_,ev',_⟩,_⟩ <;> cases ev.symm.trans ev'

/-- An operand that a multiply names is a number. -/
theorem operand_number {o : AsyncOperand} (ho : o = .src ∨ o = .acc) (op : G.operand? e = some o) : (G.rv e).obj = false := by
  cases act : G.acc? e with
  | none => rw [Exec.operand?,act] at op; cases op
  | some x =>
    obtain ⟨p,x⟩ := x
    rw [Exec.operand?,act] at op
    change x.operand? = some o at op
    have pl : Valid.plain x = true := by
      cases x with
      | read _ u _ =>
        cases u with
        | feed o' => cases op; rcases ho with rfl|rfl <;> rfl
        | _ => cases op
      | _ => cases op
    refine ((F.kinds e).2 _ act pl).1 ?_
    rw [Exec.Reads,act]
    cases x <;> first | rfl | cases op

theorem source_wide (op : G.operand? e = some .src) (at_ : G.In e l) : (G.space l).bits = 8 := by
  refine byte_wide (v := v) ?_
  rintro u r c rfl
  have mem : G.IsMemOp e := by
    cases act : G.acc? e with
    | none => rw [Exec.operand?,act] at op; cases op
    | some x =>
      left
      rw [Exec.operand?,act] at op
      rw [Exec.Reads,act]
      obtain ⟨_,x⟩ := x
      cases x <;> first | rfl | cases op
  have ni : ¬G.IsInit e := by
    rintro ⟨_,_,ev⟩; simp [Exec.operand?,Exec.acc?,ev] at op
  obtain ⟨u',rfl,n,acc⟩ := Cells.cover F.full at_ mem ni
  cases acc with
  | grant _ _ _ _ _ _ ev => simp [Exec.operand?,Exec.acc?,ev,Op.mapR,Op.operand?] at op
  | @mul _ _ _ _ _ _ _ y _ _ _ _ _ _ _ _ ev _ kind =>
    obtain ⟨fp,x⟩ := y
    rcases kind with ⟨n,rfl⟩|⟨⟨_,rfl⟩,_⟩ <;> simp [Exec.operand?,Exec.acc?,ev,Op.operand?] at op
  | load _ _ _ _ _ _ _ ev => simp [Exec.operand?,Exec.acc?,ev,Op.operand?] at op
  | free _ _ _ _ _ ev => simp [Exec.operand?,Exec.acc?,ev,Op.mapR,Op.operand?] at op

omit F in
/-- An input's byte starts as a number. -/
theorem starts {n : Nat} {l : Loc} (held : Held ℓ program n) (at_ : ℓ.allocLoc 1 n = some l) : Known ℓ program l := by
  obtain ⟨κ,A,_,_,rfl⟩ := KLaunch.allocLoc_heap at_
  unfold Held at held
  rw [at_] at held
  simp only [Option.any_some,bne_iff_ne] at held
  obtain ⟨y,small,hy⟩ := KLaunch.init_byte (ℓ := ℓ) (d := program) (l := .heap κ (n-A.base)) (by simp [Loc.ByteAt]) held
  exact ⟨⟨_,_,rfl⟩,y,small,hy⟩

omit F in
/-- A scale's bytes start as numbers. -/
theorem scale_starts {base count i t : Nat} {per : Bool} (held : ∀ j < 4*count, Held ℓ program (base+j)) (ht : t < 4)
    (lt : (if per then i else 0) < count) : ∃ l, scale ℓ base per i t = some l ∧ Known ℓ program l := by
  have here := held (4*(if per then i else 0)+t) (by omega)
  rw [← Nat.add_assoc] at here
  cases at_ : ℓ.allocLoc 1 (base+4*(if per then i else 0)+t) with
  | none => unfold Held at here; rw [at_] at here; cases here
  | some l => exact ⟨l,at_,starts here at_⟩

/-- **A complete execution of the kernel computes**, given what a multiply writes and that the last writes' bytes differ. -/
theorem computed
    (once : ∀ w l, G.Writes w → ¬G.IsInit w → G.In w l → G.space l = .global → (G.fp w).Nodup)
    (multiplied : ∀ {w g dst shape}, G.Writes w → G.Issued w g (.mma dst shape) → ∀ {r c : Nat}, r < 128 → c < 128 →
      ∀ {A B : Nat → Nat} {x z : Nat},
      (∃ y, G.SameUnit y w ∧ G.operand? y = some .src ∧ (G.fp y).length = 128*32 ∧ ∀ κ < 32, (G.rv y).part 8 (32*r+κ) = some (A κ)) →
      (∃ y, G.SameUnit y w ∧ G.operand? y = some .src ∧ (G.fp y).length = 64*32 ∧ G.ctaOf y % 2 = c/64 ∧
        ∀ κ < 32, (G.rv y).part 8 (32*(c%64)+κ) = some (B κ)) →
      ((∀ y, G.SameUnit y w → G.operand? y ≠ some .acc) ∧ x = 0 ∨
        ∃ y, G.SameUnit y w ∧ G.operand? y = some .acc ∧ (G.rv y).part 32 (128*r+c) = some x) →
      link ⟨(List.range 32).map A,Numerics.operand_length⟩ ⟨(List.range 32).map B,Numerics.operand_length⟩ x = some z →
      (G.wv w).part 32 (128*r+c) = some z)
    (blocks : ∀ w u dst shape, G.Writes w → G.Issued w u (.mma dst shape) → ∀ l, G.In w l → ∃ u r c, l = .cell u r c) : Computed ℓ program G where
  admitted := v.admitted
  bytes _ _ _ := copying F
  start s l init at_ := by
    obtain ⟨l',z,hw⟩ := init
    obtain rfl : l' = l := by simpa [Exec.In,Exec.fp,hw,eq_comm] using at_
    exact ⟨by rw [Exec.fp,hw],by rw [Exec.wv,hw]; exact v.index.part.events.initial_value hw⟩
  known := by
    have A : tensor ℓ program 128 = a := by unfold tensor; rw [h.maps.2.1]; rfl
    have B : tensor ℓ program 384 = b := by unfold tensor; rw [h.maps.2.2.2.1]; rfl
    obtain ⟨_,_,ha,hb,sa,sb⟩ := h.inputs
    refine ⟨fun i k l e => ?_,fun j k l e => ?_,fun i hi t ht => ?_,fun j hj t ht => ?_⟩
    · rw [A] at e
      unfold entry at e
      split at e
      · rename_i lt
        exact starts (by rw [Nat.add_assoc]; exact ha _ (by nlinarith)) e
      cases e
    · rw [B] at e
      unfold entry at e
      split at e
      · rename_i lt
        exact starts (by rw [Nat.add_assoc]; exact hb _ (by nlinarith)) e
      cases e
    · refine scale_starts h.inputs.2.2.2.2.1 ht ?_
      unfold scalesA
      by_cases one : word ℓ 1288 1 = 1 <;> simp [one,hi]
    refine scale_starts h.inputs.2.2.2.2.2 ht ?_
    unfold scalesB
    by_cases one : word ℓ 1304 1 = 1 <;> simp [one,hj]
  final w l wr at_ sp := by
    have ⟨_,_,_,_,_,_,_,sp',_⟩ := v.index.part.events
    constructor
    · have kind := (F.kinds w).1 wr l at_
      rw [sp'] at sp
      cases l with
      | heap => exact kind (by rintro ⟨_,_,_,eq⟩; cases eq)
      | byte _ o _ =>
        rcases o with _|⟨_,_|_⟩
        · exact kind (by rintro ⟨_,_,_,eq⟩; cases eq)
        · cases sp
        cases sp
      | _ => cases sp
    by_cases init : G.IsInit w
    · obtain ⟨l',z,hw⟩ := init
      rw [Exec.fp,hw]; exact List.nodup_singleton _
    exact once w l wr init at_ sp
  heap i j := by
    have ⟨_,_,_,_,_,_,_,sp,_⟩ := v.index.part.events
    rw [sp]; rfl
  operands y op := ⟨operand_number F (.inl rfl) op,fun _ => source_wide F op⟩
  adds y op := operand_number F (.inr rfl) op
  mats wr iss l at_ := by
    obtain ⟨_,_,_,rfl⟩ := blocks _ _ _ _ wr iss l at_
    have ⟨_,_,_,_,_,_,_,sp,_⟩ := v.index.part.events
    rw [sp]; rfl
  stores _ _ _ _ po wr at_ num := stored F po wr at_ num
  multiplied := multiplied

end Lachesis.Gemm.Numeric
