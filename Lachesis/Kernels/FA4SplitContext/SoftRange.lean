import Kernels.FA4SplitContext.SoftSitesLow
import Kernels.FA4SplitContext.SoftLink

/-! # The possible object accesses of a low shared word -/
namespace Lachesis.FA4SplitContext.Tile.Low
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {i k j x pc n b : Nat} {allow : Bool}

def relevant {R : Type} {τ} (op : Op R τ) := op.writes || op.obj || op.blocks

def apart (off : Nat) := off < 208 ∨ 224 ≤ off

inductive Actor (pc k : Nat) : Nat → Op Empty .thread → Prop where
  | fresh (off count) (head : k=0) : Actor pc k off (.fresh count)
  | arrived (off n tx v) (head : k=0)
      (src : apart off ∨ correction pc ∧ n=1 ∧ tx=0) :
      Actor pc k off (.rmw (.strong (.relaxed,.release) .cta) (.mb n tx) (some .ret) v)
  | query (off o q v) (sample : (Op.read (.strong o .cta) q v : Op Empty .thread).query) :
      Actor pc k off (.read (.strong o .cta) q v)

def Fired (pc : Nat) (r : Record) :=
  ∃ h rest, r.own = h :: rest ∧ ∀ y ∈ h, y=.issue .bulkMb ∨ y=.issue .commit ∧ armed pc

structure Route (x pc : Nat) (r : Record) : Prop where
  own : ∀ k st, r.own[k]? = some st → ∀ b, Ev.acc b ∈ st → relevant b.op →
    (∀ l ∈ b.fp, Outside keep l) ∨
      ∃ off, off%8=0 ∧ b.fp=shared x off 8 ∧ Actor pc k off b.op ∧ st = [.acc b]
  unit : ∀ us ∈ r.unit, ∀ b ∈ us, relevant b.op →
    (∀ l ∈ b.fp, Outside keep l) ∨
      ∃ off n tx v, off%8=0 ∧ apart off ∧ Fired pc r ∧ b = .signal (shared x off 8) (.mb n tx) v

theorem Route.nil : Route x pc ⟨[],[]⟩ := by constructor <;> simp

theorem Route.out (h : Only keep r) : Route x pc r :=
  ⟨fun _ st hs b hb _ => .inl (h.own st (List.mem_of_getElem? hs) b hb),
   fun us hu b hb _ => .inl (h.unit us hu b hb)⟩

theorem Route.failed (h : Route x pc r) : Route x pc r.fail := by
  refine ⟨?_,?_⟩
  · intro k st hs b hb good
    change (r.own ++ [[.fail]])[k]? = some st at hs
    by_cases lt : k < r.own.length
    · rw [List.getElem?_append_left lt] at hs
      exact h.own k st hs b hb good
    rw [List.getElem?_append_right (by omega)] at hs
    obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? hs)
    simp at hb
  intro us hu b hb good
  rcases h.unit _ hu _ hb good with clear|⟨o,n,tx,v,al,side,⟨a,tail,eq,first⟩,signal⟩
  · exact .inl clear
  exact .inr ⟨o,n,tx,v,al,side,⟨a,tail ++ [[.fail]],by simp [StepOut.fail,eq],first⟩,signal⟩

theorem Route.single {fp op off}
    (align : off%8=0) (here : fp = shared x off 8) (act : Actor pc 0 off op) :
    Route x pc ⟨[[.acc ⟨fp,op⟩]],[]⟩ := by
  refine ⟨?_,by simp⟩
  intro k st hs b hb _
  have zero : k=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (List.getElem?_eq_some_iff.mp hs).1)
  subst k
  cases hs
  cases List.mem_singleton.mp hb
  exact .inr ⟨_,align,here,act,rfl⟩

theorem valid_word (H : History c S p f a) (ht : t.1.val=1)
    {w : Win} {fp : List Location} (win : w = .sp .shared ∨ w = .cluster)
    (yes : valid allow b) (mem : (S.prog.env t).mbar w b = some fp) :
    ∃ off, off%8=0 ∧ fp=shared t.2.1.val off 8 ∧ (apart off ∨ allow) := by
  simp only [valid,Bool.and_eq_true,Bool.or_eq_true,Nat.blt_eq,Nat.ble_eq,Nat.beq_eq] at yes
  obtain ⟨⟨⟨lo,hi⟩,al⟩,side⟩ := yes
  let off := b-1024
  have eq : b=1024+off := by unfold off; omega
  have align : off%8=0 := by omega
  have limit : off+8 ≤ 232448 := by omega
  refine ⟨off,align,?_,side.imp_left (by unfold apart; omega)⟩
  rw [eq] at mem
  rcases win with rfl|rfl
  · exact Option.some.inj (mem.symm.trans ((Matrix.device H ht).wait _ align limit))
  exact Option.some.inj (mem.symm.trans ((Matrix.device H ht).commit _ align limit))

end Lachesis.FA4SplitContext.Tile.Low
