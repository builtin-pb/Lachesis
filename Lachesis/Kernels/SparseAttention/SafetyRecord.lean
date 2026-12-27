import Kernels.SparseAttention.SafetyProgram
import Kernels.SparseAttention.MemoryActual
import Kernels.SparseAttention.SafetyValue

/-! # Reading the static origin proof at an execution event -/

namespace Lachesis.SparseAttention.Safety
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {p i : Nat} {r : Rec} {e : H.E} {l : Loc}

theorem record (he : (k.prog d).Executes H.runs H.X) (hr : (H.runs t)[i]? = some r) :
    Safe k r := by
  obtain ⟨_,issued⟩ := H.issued.1 t
  obtain ⟨_,script⟩ := H.scripts t
  obtain ⟨_,_,_,_,path,_⟩ := script.walk (fun _ _ => .all he _ _) issued
  exact (Checks.program H.setup (H.setup.tasks_jobs H.issued.2.2 _)).safe path _
    (List.mem_of_getElem? hr)

theorem unit {a : Access Loc H.E .unit} {z : Access Loc Nat .unit}
    (eq : CLC.renamed (H := H) a z) (h : Unit k r z) :
    (a.fp = [] → Weak a.op = true ∨ Tile r) ∧
    (a.op.reads = true → ∀ l ∈ a.fp, l.ByteAt none → Source k l ∧
      ∃ v, a.op = .read .weak (.feed .src) v) := by
  obtain ⟨name,t,i,u,e⟩ := eq
  obtain ⟨fp,x⟩ := a
  obtain ⟨gp,y⟩ := z
  obtain ⟨rfl,ho⟩ := Access.mk.inj e
  cases x <;> cases y <;> simp only [Op.mapR,reduceCtorEq] at ho
  all_goals try cases ho
  all_goals try cases ‹Strength Rd›
  all_goals try cases ‹Strength Wr›
  all_goals try cases ‹Use .unit›
  all_goals simpa [Unit,Weak,Op.reads,Op.rv?] using h

theorem nc_data {ls : List Loc} {v : Val}
    (h : H.X.ev e = .own t (t,i) p (.acc ⟨ls,.nc v⟩)) : H.X.Data e := by
  simp [Exec.Data,obj,strong,acc?,scope?,Reads,rv,h,Op.mapR,Op.obj,Op.scope?,Op.rv?,Op.reads,Op.defined]
  rintro n rfl
  rfl

theorem read (he : (k.prog d).Executes H.runs H.X)
    (hi : ¬H.X.IsInit e) (rd : H.X.Reads e) (hit : H.X.In e l) (byte : l.ByteAt none) :
    H.X.Data e ∧ Source k l := by
  obtain ⟨t,i,r,hr,h⟩ := Memory.locate (.inl rd) hi
  have safe := record he hr
  cases h with
  | @own p j a ev hy =>
    obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hy
    obtain ⟨fp,x⟩ := a
    have read : x.reads = true := by
      rw [Reads,acc?,ev] at rd
      cases x <;> exact rd
    obtain ⟨src,v,e⟩ := (safe.own st (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hx)).2
      read l (by rw [In,Exec.fp,ev] at hit; exact hit) byte
    refine ⟨?_,src⟩
    rcases e with h|h
    · change x = _ at h
      subst x
      exact nc_data ev
    · change x = _ at h
      subst x
      exact Data.read ev
  | @unit issue y a u j z ev _ hz eq =>
    obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hz
    obtain ⟨fp,x⟩ := a
    rw [Reads,acc?,ev] at rd
    obtain ⟨src,v,e⟩ := (unit eq (safe.unit st (List.mem_of_getElem? hs) _
      (List.mem_of_getElem? hx))).2 rd l (by rw [In,Exec.fp,ev] at hit; exact hit) byte
    change x = _ at e
    subst x
    exact ⟨Data.unit_read ev,src⟩

end Lachesis.SparseAttention.Safety
#print axioms Lachesis.SparseAttention.Safety.read
