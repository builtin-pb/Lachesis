import Proofs.Kit.Value.Registers

/-! # The source of a word written to Tensor Memory

Apply the same input table as for an arithmetic instruction. The issue's
unit writes one word per source, retaining its low 32 bits.
-/

namespace Lachesis.Flow.Origin

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)} {x : Tape e rs}
  {base i k w : Nat} {code : List Line} {cut : Nat → Bool} {arg : Origin}
  {r : StepOut L} {ls : List L}

def stores (code : List Line) (t : Array Table) (i k : Nat) (arg : Origin) : Bool :=
  match code[i]?, t[i]? with
  | some (none,.tcSt _ false _ _ _ xs), some b => xs[k]?.any (fun s => read b i s == arg)
  | _, _ => false

theorem Segment.tc_store (h : Segment x base code)
    (hc : stores code (tables cut code) i k arg)
    (hr : rs[base+i]? = some r)
    (hw : r.unit[0]?.bind (·[k]?) = some ⟨ls,.write .weak w⟩) :
    ∃ y, Gives x base arg y ∧ w = y % 2^32 := by
  unfold stores at hc
  split at hc
  · rename_i sh a o y xs b hl hb
    obtain ⟨b',hb',ht⟩ := h.inputs cut (List.getElem?_eq_some_iff.mp hl).1.le
    cases hb'.symm.trans hb
    obtain ⟨mt,hs⟩ := took (h.line hl) rfl (x.step hr).fault (x.step hr)
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at hs
    obtain ⟨_,_,locs,_,vs,he,hi⟩ := hs
    have hu : r.unit = [locs.zip vs |>.map fun (l,v) => ⟨[l],.write .weak (v%2^32)⟩] := by
      rcases tcIssue_cases hi with ⟨-,rfl,-⟩ | ⟨-,rfl,-⟩ <;>
        (rw [Front.flatMap_tcUnpack_false, List.zip_map_right, List.map_map]; rfl)
    simp only [hu,List.getElem?_cons_zero,Option.bind_some,List.getElem?_map] at hw
    obtain ⟨⟨_,v⟩,hv,eq⟩ := Option.map_eq_some_iff.mp hw
    cases eq
    have hv' := (List.getElem?_zip_eq_some.mp hv).2
    rw [← (Front.mapM_getElem? he).2] at hv'
    obtain ⟨u,hu,hv⟩ := Option.bind_eq_some_iff.mp hv'
    simp only [hu,Option.any_some,beq_iff_eq] at hc
    subst arg
    refine ⟨v,?_,rfl⟩
    cases u with
    | reg d => exact ht (d := d) hv
    | imm _ => exact .source hv
    | _ => exact .source hv
  · contradiction

#print axioms Segment.tc_store

end Lachesis.Flow.Origin
