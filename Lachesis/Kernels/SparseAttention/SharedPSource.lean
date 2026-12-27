import Kernels.SparseAttention.MemoryPhase
import Kernels.SparseAttention.MemoryUnit

/-! # Both source operands of PV are shared in its own CTA -/

namespace Lachesis.SparseAttention.Memory.Publication
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {c z i a b u w p I j : Nat} {x : H.E} {r : Rec}

structure Source (H : History k d) (t : Thread k) (i u : Nat) (x : H.E) : Prop where
  event : ∃ e fp v, H.X.ev e = .own t (t,i) 0 (.issue (.mma (128*u) (64,256) true)) ∧
    H.X.ev x = .unit e ⟨fp,.read .weak (.feed .src) v⟩ ∧ ∀ l ∈ fp, ∃ o, l = sm t.1 o
  one : ∃ r e, (H.runs t)[i]? = some r ∧ r.own[0]? = some [e]

private theorem localRows {n : Nat} {f : Nat → Nat → Nat → Nat} :
    ∀ l ∈ Layout.rows16 c n f, ∃ o, l = sm c o := by
  intro l h
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  exact ⟨_,rfl⟩

private theorem read {ls : List Loc} {v : Val} {op : AsyncOperand} {e : H.E}
    {a : Access Loc H.E .unit} (elem : H.X.ev x = .unit e a)
    (same : CLC.renamed (H := H) a ⟨ls,.read .weak (.feed op) v⟩)
    (operand : H.X.operand? x = some .src) :
    op = .src ∧ H.X.ev x = .unit e ⟨ls,.read .weak (.feed .src) v⟩ := by
  obtain ⟨name,t_,i_,u_,h⟩ := same
  rcases a with ⟨fp,o⟩
  cases o <;> simp [Op.mapR] at h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  have eq : op = .src := Option.some.inj (by rw [Exec.operand?,Exec.acc?,elem] at operand; exact operand)
  subst op
  exact ⟨rfl,elem⟩

theorem source {acc : Bool} (occ : Occurs H x t i r)
    (hr : (H.runs t)[i]? = some r)
    (ev : Effect none r (Tree.pv t.1 b u a acc .done))
    (body : UnitOf H x t i (.mma (128*u) (64,256) true) (some .src) false) :
    Source H t i u x := by
  obtain ⟨_,_,_,_,rfl⟩ := ev
  refine ⟨?_,_,_,hr,rfl⟩
  obtain ⟨e,head,iss⟩ := body.head
  have op := body.operand
  cases occ with
  | own h _ => rw [Exec.issueOf,h] at iss; cases iss
  | unit hx _ hz same =>
    rw [Exec.issueOf,hx] at iss
    cases iss
    obtain ⟨st,hs,h⟩ := Option.bind_eq_some_iff.mp hz
    have hit := List.mem_of_getElem? h
    obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? hs)
    rcases List.mem_append.mp hit with pick|write
    · obtain ⟨⟨⟨fp,y⟩,n⟩,hmem,rfl⟩ := List.mem_map.mp pick
      have hf := List.fst_mem_of_mem_zipIdx hmem
      obtain ⟨rfl,ex⟩ := read hx same op
      refine ⟨_,_,_,head,ex,?_⟩
      rcases List.mem_cons.mp hf with h1|hf
      · cases h1; exact localRows
      rcases List.mem_cons.mp hf with h2|hf
      · cases h2; exact localRows
      split at hf
      · cases List.mem_singleton.mp hf
      · contradiction
    · obtain rfl := List.mem_singleton.mp write
      rw [Exec.operand?,Exec.acc?,hx,same.write] at op
      cases op

end Lachesis.SparseAttention.Memory.Publication
#print axioms Lachesis.SparseAttention.Memory.Publication.source
