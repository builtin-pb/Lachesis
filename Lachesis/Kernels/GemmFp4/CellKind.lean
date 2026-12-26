import Kernels.GemmFp4.CellsCalls
import Kernels.GemmFp4.ScaleCopy

/-! # Where the matrix instructions read and write -/
namespace Lachesis.GemmFp4
open Front Static Warp Flow
set_option maxRecDepth 30000
set_option maxHeartbeats 1800000

/-- A byte of an mbarrier's word. -/
def gauge (o : Nat) : Prop := o < 104

/-- A byte that holds data: of a tensor, a parameter, or shared memory outside the mbarriers. -/
def Soft : Loc → Prop
  | .byte _ none _ | .heap .. => True
  | .byte _ (some (_,none)) o => ¬gauge o
  | _ => False

def Cell (l : Loc) : Prop := ∃ u r c, l = .cell u r c

/-- An access that moves data. -/
def moves {R : Type} {p : Perf} : Op R p → Bool
  | .read _ .ret _ | .read _ (.feed .src) _ | .read _ (.feed .tmem) _ | .read _ (.feed .acc) _ | .write .. | .copy _ => true
  | _ => false

/-- Data moved from or to bytes, which feed no operand of Tensor Memory, or cells, which feed no source. -/
def Moved {R : Type} {p : Perf} (a : Access Loc R p) : Prop := moves a.op = true ∧
  ((∀ l ∈ a.fp, Soft l) ∧ a.op.operand? ≠ some .tmem ∧ a.op.operand? ≠ some .acc ∧
    (a.op.writes → ∀ i j, Loc.heap i j ∈ a.fp → a.fp.Nodup) ∨ (∀ l ∈ a.fp, Cell l) ∧ a.op.operand? ≠ some .src)


/-- Units copy only what was read by their source operand. -/
def Moves (r : StepOut Loc) : Prop :=
  (∀ st ∈ r.own, ∀ b : Access Loc Empty .thread, Ev.acc b ∉ st) ∧
  ∀ u ∈ r.unit, ∀ a ∈ u, Moved a ∧ ∀ s, a.op = .copy s → ∃ b v, u[s]? = some b ∧ b.op = .read .weak (.feed .src) v

variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc}
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

theorem worked {us : List (List (Access Loc Nat .unit))} {op : AsyncOp} {n : Nat}
    (hu : ∀ u ∈ us, ∀ a ∈ u, Moved a ∧ ∀ s, a.op = .copy s → ∃ b v, u[s]? = some b ∧ b.op = .read .weak (.feed .src) v) :
    Moves ⟨[List.replicate n (.issue op)],us⟩ :=
  ⟨by simp,hu⟩

theorem buffer_soft {u o : Nat} (h : 104 ≤ o) : Soft (octet u o) := fun g : _ < 104 => by omega

variable (h : Contract ℓ text.program)
include h

/-- Scale factors, from the ring to both CTAs' cells. -/
theorem factor_kind {i q : Nat} (hq : q < 12) (run : Took Eₜ s (factor (464 + 4 * q) (fillFrom (i % 5) q)) r z) : Moves r := by
  have five : i % 5 < 5 := Nat.mod_lt _ (by decide)
  obtain ⟨own,_,each⟩ := h.copies_units hq run
  obtain ⟨_,us⟩ := r
  cases own
  refine worked fun u hu a ha => ?_
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hu
  obtain ⟨src,v,dst,rfl,out,cells⟩ := each k u hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · exact ⟨⟨rfl,.inl ⟨fun l hl => by obtain ⟨o,g,rfl⟩ := out l hl; have := g.inside five; exact buffer_soft (by omega),nofun,nofun,nofun⟩⟩,nofun⟩
  · exact ⟨⟨rfl,.inr ⟨fun l hl => have ⟨_,_,e,_⟩ := (cells l).mp hl; ⟨_,_,_,e⟩,nofun⟩⟩,fun s e => by cases e; exact ⟨_,_,rfl,rfl⟩⟩

theorem multiply_kind {i k j sa sb acc : Nat} (hk : k < 5) (hj : j < 4) (ha : sa + 4 ≤ 512) (hb : sb + 8 ≤ 512) (run : Took Eₜ s (GemmFp4.multiply i k j sa sb acc) r z) :
    Moves r := by
  obtain ⟨own,_,each⟩ := h.multiply_units hk hj ha hb run
  obtain ⟨_,us⟩ := r
  cases own
  refine worked fun u hu a ha => ?_
  obtain ⟨q,hq⟩ := List.mem_iff_getElem?.mp hu
  have cell {u' : Nat} {P : Nat → Nat → Prop} (c : Covers a.fp u' P) : ∀ l ∈ a.fp, Cell l := fun l hl => have ⟨_,_,e,_⟩ := (c l).mp hl; ⟨_,_,_,e⟩
  obtain ⟨_,op⟩ := a
  rcases (each q u hq).2.2.2 _ ha with ⟨⟨_,rfl⟩,_,_,out⟩ | ⟨⟨_,rfl⟩ | ⟨_,_,rfl⟩,c⟩ | ⟨⟨_,rfl⟩,c⟩
  · exact ⟨⟨rfl,.inl ⟨fun l hl => by obtain ⟨o,g,rfl⟩ := out l hl; have := g.inside hk; exact buffer_soft (by omega),nofun,nofun,nofun⟩⟩,nofun⟩
  · exact ⟨⟨rfl,.inr ⟨cell c,nofun⟩⟩,nofun⟩
  · exact ⟨⟨rfl,.inr ⟨cell c,nofun⟩⟩,nofun⟩
  · exact ⟨⟨rfl,.inr ⟨c.elim cell cell,nofun⟩⟩,nofun⟩

end Lachesis.GemmFp4
