import Proofs.Kit.Kit
import Proofs.Kit.Events
import Kernels.GemmFp4.Multiplied
import Kernels.GemmFp4.BoundCarried

/-! # What the bound asks of an execution beside its output

The inputs start as bytes, copies pass through bytes, what a matrix unit reads and what the output ends as are numbers. The
remaining fields describe the widths and kinds of accesses. -/
namespace Lachesis.GemmFp4.Numeric
open Front

variable (ℓ : KLaunch) (d : KDecoded) {E : Type} (X : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)

/-- Location `l` starts as a byte. -/
def Known (l : Loc) : Prop := (∃ i j, l = .heap i j) ∧ ∃ m < 2^8, ℓ.init d l = .num m

/-- The footprint and value kinds that must be shown for the kernel's accesses. -/
structure Widths {I : Ids} {E : Type} (X : Exec I E) : Prop where
  /-- A copied number lies in a byte, or in a cell of Tensor Memory, which nothing copies on. -/
  bytes : ∀ p q m, Copies X p q → X.wv q.1 = .num m → (X.space q.2).bits = 8 ∨ ∀ s, ¬Copies X q s
  final : ∀ w l, X.Writes w → X.In w l → X.space l = .global → (X.wv w).obj = false ∧ (X.fp w).Nodup
  stores : ∀ r s l m, X.po r s → X.Writes s → X.In s l → X.wv s = .num m → (X.space l).bits = 8
  /-- A matrix unit's operands are numbers: bytes of shared memory, and cells. -/
  shared : ∀ y, X.operand? y = some .src → (X.rv y).obj = false ∧ ∀ l, X.In y l → (X.space l).bits = 8
  cells : ∀ y, X.operand? y = some .tmem ∨ X.operand? y = some .acc → (X.rv y).obj = false ∧ ∀ l, X.In y l → (X.space l).bits = 32
  /-- What a copy into cells reads lies in bytes. -/
  fed : ∀ w l i fp r, X.In w l → (X.space l).bits = 32 → X.ev w = .unit i ⟨fp,.copy r⟩ → ∀ l', X.In r l' → (X.space l').bits = 8

structure Computed : Prop extends Widths X where
  admitted : X.Admitted
  start : ∀ s l, X.IsInit s → X.In s l → X.fp s = [l] ∧ X.wv s = ℓ.init d l
  /-- `A`'s and `B`'s bytes, their factors' and `alpha`'s start as numbers. -/
  numbers : ∀ x ∈ [(tensor ℓ d 2,M ℓ),(tensor ℓ d 4,N ℓ)], ∀ i c l, two ℓ x.1 x.2 i c = some l → Known ℓ d l
  factors : ∀ x ∈ [(tensor ℓ d 6,M ℓ),(tensor ℓ d 8,N ℓ)], ∀ i b l, scale ℓ x.1 x.2 i b = some l → Known ℓ d l
  alpha : ∀ t < 4, ∃ l, ℓ.allocLoc 1 (alpha ℓ + t) = some l ∧ Known ℓ d l
  heap : ∀ i j, X.space (.heap i j) = .global

theorem starts {ℓ : KLaunch} {d : KDecoded} {l : Loc} (h : Settled ℓ d) {x : Nat × Nat} (mem : x ∈ loaded ℓ d) {j : Nat} (hj : j < x.2) (at_ : ℓ.allocLoc 1 (x.1 + j) = some l) : Known ℓ d l := by
  have held := h x mem j hj
  obtain ⟨κ,A,_,_,rfl⟩ := KLaunch.allocLoc_heap at_
  rw [at_] at held
  simp only [Option.any_some,bne_iff_ne] at held
  obtain ⟨y,small,hy⟩ := KLaunch.init_byte (ℓ := ℓ) (d := d) (l := .heap κ (x.1 + j - A.base)) (by simp [Loc.ByteAt]) held
  exact ⟨⟨_,_,rfl⟩,y,small,hy⟩


theorem computed {ℓ : KLaunch} {d : KDecoded} {E : Type} {X : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
    {runs} (h : Contract ℓ d) (settled : Settled ℓ d) (hx : (ℓ.prog d).Executes runs X) (ad : X.Admitted)
    (widths : Widths X) : Computed ℓ d X where
  toWidths := widths
  admitted := ad
  start e l init at_ := by
    obtain ⟨l',z,he⟩ := init
    obtain rfl : l' = l := by simpa [Exec.In,Exec.fp,he,eq_comm] using at_
    exact ⟨by rw [Exec.fp,he],by rw [Exec.wv,he]; exact hx.initial_value he⟩
  heap i j := by rw [hx.space]; rfl
  numbers := by
    intro x mem i c l e
    have six := h.sizes.2.2.2.2.2
    unfold two at e
    split at e
    · rename_i lt
      have in' : (x.1,x.2 * (K ℓ / 2)) ∈ loaded ℓ d := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl | rfl <;> simp [loaded]
      refine starts settled in' (j := K ℓ / 2 * i + c) ?_ (by rw [← Nat.add_assoc]; exact e)
      have := Nat.mul_le_mul_right (K ℓ / 2) (show i + 1 ≤ x.2 from lt.1)
      rw [Nat.succ_mul,Nat.mul_comm i] at this
      dsimp only; omega
    · cases e
  factors := by
    intro x mem i b l e
    unfold scale at e
    split at e
    · rename_i lt
      have in' : (x.1,512 * (tiles x.2 128 * tiles (K ℓ) 64)) ∈ loaded ℓ d := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl | rfl <;> simp [loaded]
      refine starts settled in' (j := 512 * (tiles (K ℓ) 64 * (i / 128) + b / 4) + 16 * (i % 32) + 4 * (i % 128 / 32) + b % 4) ?_ (by simpa only [Nat.add_assoc] using e)
      have := Nat.mul_le_mul_right (tiles (K ℓ) 64) (show i / 128 + 1 ≤ tiles x.2 128 from lt.1)
      rw [Nat.succ_mul,Nat.mul_comm (i / 128)] at this
      have := lt.2
      dsimp only; omega
    · cases e
  alpha t ht := by
    have in' : (GemmFp4.alpha ℓ,4) ∈ loaded ℓ d := by simp [loaded]
    have held := settled _ in' t ht
    cases at_ : ℓ.allocLoc 1 (GemmFp4.alpha ℓ + t) with
    | none => rw [at_] at held; cases held
    | some l => exact ⟨l,rfl,starts settled in' ht at_⟩

section
variable {ℓ : KLaunch} {d : KDecoded} {E : Type} {X : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E} (C : Computed ℓ d X)
  {y : E} {n : Nat} {g : Option Loc}

theorem byte_lt (known : ∀ l, g = some l → Known ℓ d l) : byte ℓ d g < 2^8 := by
  cases g with
  | none => exact show (0:Nat) < 2^8 by norm_num
  | some l => obtain ⟨_,m,small,e⟩ := known l rfl; simp only [byte,Option.map_some,e]; exact small

include C in
/-- A supplied byte is the launch's. -/
theorem Computed.carried (num : (X.rv y).obj = false) (wide : ∀ l, X.In y l → (X.space l).bits = 8) (known : ∀ l, g = some l → Known ℓ d l)
    (sup : Supplied X y n g) : (X.rv y).part 8 n = some (byte ℓ d g) := by
  rw [supplied C.admitted C.bytes sup num wide (fun l e => by obtain ⟨⟨_,_,rfl⟩,_⟩ := known l e; rw [C.heap]; rfl)
    (b := fun l => byte ℓ d (some l)) (fun s l e init at_ _ => by
      obtain ⟨fp,wv⟩ := C.start s l init at_
      obtain ⟨_,m,small,val⟩ := known l e
      refine ⟨0,by rw [fp]; rfl,?_⟩
      rw [wv,val,byte,Option.map_some,val]
      simpa [Val.part,bits] using small)]
  cases g <;> rfl

include C in
/-- A cell holds the four bytes that its copy read. -/
theorem Computed.cell_codes {g : Nat → Option Loc} (num : (X.rv y).obj = false) (wide : ∀ l, X.In y l → (X.space l).bits = 32) (known : ∀ t l, g t = some l → Known ℓ d l)
    (fill : Filled X y n g) : ∃ U, (X.rv y).part 32 n = some U ∧ ∀ t < 4, bits U (8 * t) 8 = byte ℓ d (g t) := by
  obtain ⟨w,l,c,j,at_,rf,⟨i,fp,ev⟩,to_,_,sup⟩ := fill
  have here := wide l (List.mem_of_getElem? at_)
  have rd := (C.admitted.wf.rf_wf _ _ _ rf).2.1
  rcases C.admitted.wf.rv_wf y rd with ⟨bad,-⟩|⟨-,parts⟩
  · rw [num] at bad; cases bad
  obtain ⟨data,part⟩ := parts w l rf
  have wv : X.wv w = X.rv c := by simp [Exec.wv,Exec.acc?,ev]
  rw [wv] at data part
  have bytes_ := C.fed w l i fp c (List.mem_of_getElem? to_) here ev
  obtain ⟨m,isNum⟩ : ∃ m, X.rv c = .num m := by
    cases e : X.rv c with
    | num m => exact ⟨m,rfl⟩
    | _ =>
      rw [e] at data
      first
      | (cases data; done)
      | (have := C.carried (y := c) (by rw [e]; rfl) bytes_ (fun l e' => known 0 l e') (sup 0 (by decide))
         rw [e] at this; cases this)
  refine ⟨m / 2^(32*j) % 2^32,?_,fun t ht => ?_⟩
  · have := part n j (m / 2^(32*j) % 2^32) at_ to_ (by rw [here,isNum]; rfl)
    rwa [here] at this
  have := C.carried (y := c) data bytes_ (known t) (sup t ht)
  rw [isNum] at this
  have e : m / 2^(8*(4*j+t)) % 2^8 = byte ℓ d (g t) := by simpa [Val.part,bits] using this
  rw [← e]
  unfold bits
  rw [bits_mod _ _ _ _ (by omega),Nat.div_div_eq_div_mul,← pow_add,show 32*j+8*t = 8*(4*j+t) by ring]

include C in
/-- A row of an operand's 32 bytes, as its 64 numbers. -/
theorem Computed.row_digits {base lines I q a : Nat} (src : X.operand? y = some .src) (known : ∀ i c l, two ℓ base lines i c = some l → Known ℓ d l)
    (sup : ∀ c < 32, Supplied X y (32 * a + c) (two ℓ base lines I (32 * q + c))) : ∀ κ < 64, (X.rv y).part 4 (64 * a + κ) = some (digit ℓ d base lines I (64 * q + κ)) := by
  intro κ hκ
  have h := C.carried (C.shared y src).1 (C.shared y src).2 (known _ _) (sup (κ/2) (by omega))
  have small := byte_lt (known I (32 * q + κ/2))
  have := Val.subpart (a := 2) (w := 4) (r := 32 * a + κ/2) (y := byte ℓ d (two ℓ base lines I (32 * q + κ/2))) (j := κ%2) (Nat.mod_lt _ (by decide))
    (by rw [Nat.mod_eq_of_lt small]; exact h)
  rw [show 2 * (32 * a + κ/2) + κ%2 = 64 * a + κ by omega] at this
  rw [this,digit,show (64 * q + κ)/2 = 32 * q + κ/2 by omega,show (64 * q + κ)%2 = κ%2 by omega]
  rfl
end
end Lachesis.GemmFp4.Numeric
