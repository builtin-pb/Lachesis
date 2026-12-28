import Kernels.FA4SplitContext.MatrixRingOperand
import Kernels.FA4SplitContext.CorrWriterSite
import Kernels.FA4SplitContext.CorrChainScript

/-! # Only matrix A and B can address ordinary shared data in a product -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Reader
open Front Flow Exec Prepare
open Dispatch (Location Record)
open Corr.Fix (Block)
local notation "byte" => Corr.Fix.Output.atByte
open Leader (base)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t l : S.Thread} {B : Block c} {x i j m ob u k n pc : Nat}
  {R : Reader H B t} {r : Record} {e z : H.E} {b : Access Location H.E .unit}

theorem not_cell {col} (hit : H.X.In e (byte x ob))
    (unit : H.X.ev e=.unit z b) (eq : b.fp = cells j col n) : False := by
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone (byte x ob) :=
    by unfold Corr.Fix.Output.atByte; infer_instance
  rw [In,fp_unit unit,eq] at hit
  obtain ⟨_,mem,eq⟩ := List.mem_map.mp (lone.mem.mp hit)
  obtain ⟨_,_,_,_,rfl⟩ := mem_rectangle.mp mem
  cases eq

theorem addresses (hit : H.X.In e (byte x ob)) (unit : H.X.ev e=.unit z b)
    {tm ac col av bv A K} (shape : (multiply pc t.2.1.val
      (op tm ac col n av bv) A K).shape m r) (hr : (H.runs t)[i]?=some r)
    {d dims ws} (ev : H.X.ev z=.own t (t,i) 0 (.issue (.mma d dims ws))) :
    (b.fp=A ∧ ¬tm ∧ ∃ v, b.op=.read .weak (.feed .src) v) ∨
    (b.fp=K ∧ ∃ v, b.op=.read .weak (.feed .src) v) ∨ b.fp=A ∧ tm := by
  obtain ⟨name,_,_,hn,_⟩ := H.graph
  obtain ⟨_,_,eq,nm,_⟩ := Prog.own_name hn ev
  cases eq
  obtain ⟨_,_,_,_,_,a,_,get,found,link,same⟩ := Prog.unit_name hn unit
  cases nm.symm.trans link
  cases hr.symm.trans get
  obtain ⟨_,_,_,_,rfl⟩ := shape
  simp only [Access.mk.injEq] at same
  obtain ⟨us,hu,ha⟩ := Option.bind_eq_some_iff.mp found
  have member := List.mem_flatten.mpr ⟨us,List.mem_of_getElem? hu,List.mem_of_getElem? ha⟩
  have clear {fp tag v} (eq : a = ⟨fp,.read .weak (.feed tag) v⟩) :
      b.fp=fp ∧ b.op=.read .weak (.feed tag) v := by
    subst a
    refine ⟨same.1,?_⟩
    obtain ⟨_,q⟩ := b
    cases q <;> simp [Op.mapR] at same ⊢ <;> exact same.2
  cases ac <;> simp only [inputFP,op,if_true,if_false,Bool.false_eq_true,List.zipIdx_cons,
    List.zipIdx_nil,List.map_cons,List.map_nil,List.append_nil,List.cons_append,List.nil_append,
    List.flatten_cons,List.flatten_nil,List.mem_cons,List.not_mem_nil,or_false] at member
  all_goals
    rcases member with eq|eq|eq
    · obtain ⟨fp,opr⟩ := clear eq
      cases tm
      · exact .inl ⟨fp,by decide,_,opr⟩
      exact .inr (.inr ⟨fp,rfl⟩)
    · obtain ⟨fp,opr⟩ := clear eq
      exact .inr (.inl ⟨fp,_,opr⟩)
    · first
      | exact (not_cell hit unit (col:=col) (j:=t.2.1.val) (n:=n) (same.1.trans (congrArg Access.fp eq))).elim
      | rcases eq with eq|eq <;>
          exact (not_cell hit unit (col:=col) (j:=t.2.1.val) (n:=n) (same.1.trans (congrArg Access.fp eq))).elim

end Lachesis.FA4SplitContext.Tile.Matrix.Reader
