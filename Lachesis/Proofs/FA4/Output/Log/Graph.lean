import Proofs.FA4.Output.Normalize.Graph
import Proofs.Kit.Value.Registers.Formula
import Proofs.Kit.Value.Registers.Fallthrough

/-!
# Data dependencies of the log-sum-exp stores

Follow the operands of each scalar global store from the tail header.
The two final statistics reads supply the data, and the header gives
the scale, signed branch conditions and address. The second row can
be in range only when the first one is, so the prefix through the
requested store is straight whenever this write is required.
-/

namespace Lachesis.FA4.Out.Log

open Lachesis.Front Lachesis.Flow
open Softmax (imm single)

def first := Cut.start 256 .tail

def off (g : Nat) := Normalize.start g - first

def store (d : KDecoded) (g : Nat) : Nat :=
  let cs := d.body.drop first
  let is := cs.zipIdx.filterMap fun (l,i) => match l with
    | (none,.st .weak (.sp .global) 4 _ [_]) => some i
    | _ => none
  is[g]?.getD cs.length

def code (d : KDecoded) (g : Nat) := (d.body.drop first).take (store d g+1)

def inputs (d : KDecoded) (g : Nat) := Origin.tables (fun _ => false) (code d g)

/-- Read the first argument of the corresponding scalar FMA. -/
def factor (d : KDecoded) (g : Nat) : Origin :=
  let cs := code d g
  let i := (Origin.occurrences cs (single .fma))[g]?.getD cs.length
  match cs[i]?, (inputs d g)[i]? with
  | some (_, .alu _ _ (a::_)), some b => Origin.read b i a
  | _, _ => imm 0

/-- The final expression can use the logarithm of the sum directly or
the register holding that instruction's result. -/
def value (sum m scale : Origin) (log : Origin := .approx .lg2 true [sum]) : Origin :=
  let u := Origin.alu (single .fma) [scale,m,log]
  .alu .selp [.alu (single .mul) [u,imm 0x3f317218],imm 0xff800000,
    .alu Normalize.nonzero [sum,imm 0]]

def seed (d : KDecoded) (t r : Nat) :=
  bank (Cut.header (Cut.setup d.body.toArray t) ⟨.tail,t,false,r,0,false⟩)

private def links (d : KDecoded) (g : Nat) : Bool :=
  let cs := code d g
  let t := inputs d g
  let guards := Origin.conditions cs t
  let p := factor d g
  off g+1 < store d g &&
    Origin.stored cs t (store d g) 0 4
      (value (Origin.result cs (off g)) (Origin.result cs (off g+1)) p) &&
    match cs[store d g]?, t[store d g]? with
    | some (none,.st .weak (.sp .global) 4 a [_]), some b =>
      (List.range' 256 128).all fun u => (List.range 2).all fun r =>
        let h := seed d u r
        Origin.formula h p == some (paramTerm (262144*10) 0 4) &&
        Origin.operand h b (store d g) a == some (Cut.lseTerm g (u%128)) &&
        guards.all fun o => o.any fun y => (List.range (g+1)).any fun j =>
          Origin.formula h y == some (Cut.skipRow j (u%128))
    | _, _ => false

variable {d : KDecoded} {g t r d₁ d₂ : Nat} {a₁ a₂ : Src Reg}

private theorem checked (hd : decodeKernelText text = .ok d) (hg : g < 2) : links d g := by
  have h : (decodeKernelText text).toOption.map (fun d => (List.range 2).all (links d))
      = some true := by native_decide
  rw [hd] at h
  exact List.all_eq_true.mp (Option.some.inj h) _ (List.mem_range.mpr hg)

theorem start (g : Nat) : first+off g = Normalize.start g := by
  simp [first,off,Cut.start,Cut.cuts,Normalize.start,Stats.Request.pc]
  omega

theorem prefix_lt (hd : decodeKernelText text = .ok d) (hg : g < 2) :
    off g+1 < store d g := by
  have hh := checked hd hg
  simp only [links,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact hh.1.1

theorem header (hd : decodeKernelText text = .ok d) (hg : g < 2)
    (ht : t/128 = 2) (hr : r < 2) :
    ∃ a s b, (code d g)[store d g]? = some (none,.st .weak (.sp .global) 4 a [s]) ∧
      (inputs d g)[store d g]? = some b ∧
      Origin.formula (seed d t r) (factor d g) = some (paramTerm (262144*10) 0 4) ∧
      Origin.operand (seed d t r) b (store d g) a = some (Cut.lseTerm g (t%128)) ∧
      ∀ o ∈ Origin.conditions (code d g) (inputs d g), ∃ p, o = some p ∧
        ∃ j < g+1, Origin.formula (seed d t r) p = some (Cut.skipRow j (t%128)) := by
  have hh := checked hd hg
  simp only [links,Bool.and_eq_true] at hh
  replace hh := hh.2
  split at hh
  · rename_i a s b ha hb
    have hm : t ∈ List.range' 256 128 := by simp; omega
    have hv := List.all_eq_true.mp (List.all_eq_true.mp hh _ hm) r (List.mem_range.mpr hr)
    simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,Option.any_eq_true,
      List.any_eq_true,List.mem_range] at hv
    exact ⟨a,s,b,ha,hb,hv.1.1,hv.1.2,hv.2⟩
  · exact (Bool.false_ne_true hh).elim

theorem sources (hd : decodeKernelText text = .ok d) (hg : g < 2)
    (hl : d.body[Normalize.start g]? = some (none,.ld .weak (.sp .shared) 4 [d₁] a₁))
    (hl' : d.body[Normalize.start g+1]? = some (none,.ld .weak (.sp .shared) 4 [d₂] a₂)) :
    Origin.result (code d g) (off g) = .source (off g+1) (.reg d₁) ∧
    Origin.result (code d g) (off g+1) = .source (off g+1+1) (.reg d₂) := by
  have h := prefix_lt hd hg
  have hs : (code d g)[off g]? = some (none,.ld .weak (.sp .shared) 4 [d₁] a₁) := by
    rw [code,List.getElem?_take_of_lt (by omega : off g < store d g + 1),
      List.getElem?_drop,start]
    exact hl
  have hm : (code d g)[off g+1]? = some (none,.ld .weak (.sp .shared) 4 [d₂] a₂) := by
    rw [code,List.getElem?_take_of_lt (by omega : off g+1 < store d g + 1),
      List.getElem?_drop,← Nat.add_assoc,start]
    exact hl'
  simp only [Origin.result,hs,hm,Option.map_some,Option.getD_some,Instr.dsts,List.headD_cons,and_self]

theorem stored (hd : decodeKernelText text = .ok d) (hg : g < 2)
    (hl : d.body[Normalize.start g]? = some (none,.ld .weak (.sp .shared) 4 [d₁] a₁))
    (hl' : d.body[Normalize.start g+1]? = some (none,.ld .weak (.sp .shared) 4 [d₂] a₂)) :
    Origin.stored (code d g) (inputs d g) (store d g) 0 4
      (value (.source (off g+1) (.reg d₁)) (.source (off g+1+1) (.reg d₂)) (factor d g)) := by
  have hh := checked hd hg
  simp only [links,Bool.and_eq_true] at hh
  obtain ⟨hs,hm⟩ := sources hd hg hl hl'
  have store := hh.1.2
  rwa [hs,hm] at store

#print axioms stored
#print axioms header

end Lachesis.FA4.Out.Log
