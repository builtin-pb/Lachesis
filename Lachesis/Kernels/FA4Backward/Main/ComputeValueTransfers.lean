import Kernels.FA4Backward.Main.ComputeValueLane

/-! # The exact word accessed by a local tensor load or store -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec Reduce

set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

variable {S : Launches} {D : Setup S} {t : S.Thread} {H : History S} {e f : H.E}
  {c r d i k j m pc a n : Nat} {u : Told} {ws : List Nat} {op : AsyncOp}
  {l : Place} {z : Nat} {o : H.E} {arg : AsyncOperand}
  {name : H.E → Name S.Thread Place}

def Whole (H : History S) (e : H.E) := ∀ ⦃l⦄, H.X.In e l → CellPlace l

theorem whole {fp : List Place}
    (cells : ∀ l ∈ fp, CellPlace l)
    (hit : ∀ l, (H.X.In e l ↔ l ∈ fp.map (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).byte)) :
    Whole H e := by
  intro l atL
  obtain ⟨b,mem,rfl⟩ := List.mem_map.mp ((hit l).mp atL)
  obtain ⟨c,r,d,rfl⟩ := cells b mem
  exact ⟨c,r,d,rfl⟩

theorem lane_touch (D : Setup S) {b : Op H.E .unit}
    (ev : H.X.ev e = .unit o ⟨[(some 1,.cell c r d)],b⟩)
    (plain : ∀ a, b.operand? ≠ some (.map a)) :
    Whole H e ∧ Touch H e (some 1,.cell c r d) := by
  have cells : ∀ l ∈ [(some 1,.cell c r d)], CellPlace l := by
    intro l h
    exact ⟨_,_,_,List.mem_singleton.mp h⟩
  exact ⟨whole cells (fun l => by rw [In,fp_unit ev]),Touch.of_unit D ev cells plain (.head _)⟩

theorem load (D : Setup S)
    (hr : (H.runs t)[i]? = some (tcRead t m pc a u))
    (atI : AtIssue H t i e)
    (hit : H.X.In e (some 1,.cell c r d)) :
    Product.Work H t i .tcLd e ∧ block t = c ∧ tid t%128 = r ∧ a ≤ d ∧ d < a+32 ∧
      H.X.Reads e ∧ Payload H e ∧ Whole H e ∧ Touch H e (some 1,.cell c r d) := by
  have work := transfer hr atI hit
  obtain ⟨_,_,_,named,_⟩ := H.graph
  obtain ⟨o,j,f,b,_,hx,ev,eq⟩ := transfer_name named hr work
  obtain ⟨⟨l,k⟩,hl,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hx)
  have mem := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hl)
  have loc : (some 1,.cell c r d) ∈ [l] := unit_hit hit ev
  obtain ⟨cta,row,lo,hi⟩ := cell_at mem loc
  obtain rfl := (List.mem_singleton.mp loc).symm
  cases b <;> simp [Op.mapR] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  exact ⟨work,cta,row,lo,hi,by rw [Reads,acc?,ev]; rfl,payload_read ev,
    lane_touch D ev (by simp [Op.operand?])⟩

theorem store (D : Setup S)
    (hr : (H.runs t)[i]? = some (tcWrite t m pc a u ws))
    (atI : AtIssue H t i e)
    (hit : H.X.In e (some 1,.cell c r d)) :
    Product.Work H t i .tcSt e ∧ block t = c ∧ tid t%128 = r ∧ a ≤ d ∧ d < a+16 ∧
      H.X.Writes e ∧ Payload H e ∧ Whole H e ∧ Touch H e (some 1,.cell c r d) := by
  have work := transfer hr atI hit
  obtain ⟨_,_,_,named,_⟩ := H.graph
  obtain ⟨o,j,f,b,_,hx,ev,eq⟩ := transfer_name named hr work
  obtain ⟨⟨l,k⟩,hl,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hx)
  have mem := (List.of_mem_zip hl).1
  have loc : (some 1,.cell c r d) ∈ [l] := unit_hit hit ev
  obtain ⟨cta,row,lo,hi⟩ := cell_at mem loc
  obtain rfl := (List.mem_singleton.mp loc).symm
  cases b <;> simp [Op.mapR] at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact ⟨work,cta,row,lo,hi,by rw [Writes,acc?,ev]; rfl,payload_write ev,
    lane_touch D ev (by simp [Op.operand?])⟩

private theorem write_pos
    {f : Lachesis.Access Place Nat .unit}
    (hf : (writes t a ws)[j]? = some f) (loc : (some 1,.cell c r d) ∈ f.fp) :
    j = d-a := by
  obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp hf
  simp only [writes,List.getElem_map,List.getElem_zip,cells,List.getElem_range,
    List.mem_singleton] at loc
  have eq := (Loc.cell.inj (Prod.mk.inj loc).2).2.2
  omega

private theorem store_name
    (named : ∀ z, S.prog.evAt H.runs (name z) = some ((H.X.ev z).mapE name))
    (hr : (H.runs t)[i]? = some (tcWrite t m pc a u ws))
    (hw : Product.Work H t i .tcSt e)
    (hit : H.X.In e (some 1,.cell c r d)) :
    name e = .unit t i 0 (d-a) := by
  obtain ⟨o,j,f,b,atJ,hx,ev,_⟩ := transfer_name named hr hw
  rw [write_pos hx (unit_hit hit ev)] at atJ
  exact atJ

theorem store_unique
    (hr : (H.runs t)[i]? = some (tcWrite t m pc a u ws))
    (hw : Product.Work H t i .tcSt e) (hf : Product.Work H t i .tcSt f)
    (he : H.X.In e (some 1,.cell c r d)) (hit : H.X.In f (some 1,.cell c r d)) : e = f := by
  obtain ⟨_,inj,_,named,_⟩ := H.graph
  exact inj ((store_name named hr hw he).trans (store_name named hr hf hit).symm)

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.load
#print axioms Lachesis.Backward.Main.Tensor.store
#print axioms Lachesis.Backward.Main.Tensor.store_unique
