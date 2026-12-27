import Kernels.SparseAttention.GlobalRun
import Kernels.SparseAttention.GlobalStore
import Kernels.SparseAttention.PreInternal

/-! # The event that writes a global byte and the record issuing it

Prior to proving the absence of failures, a store may still carry
a trailing failure stage. Its own and unit writes do not change. -/

namespace Lachesis.SparseAttention.History
open Front Outward

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {r : Rec} {i p : Nat} {w a : H.E} {l : Loc}

def Writer (H : History k d) (w : H.E) : Prop :=
  (∃ t i r fp n, wp t < 4 ∧ (H.runs t)[i]? = some r ∧
    H.X.ev w = .own t (t,i) 0 (.acc ⟨fp,.write .weak n⟩) ∧
    (r = ⟨[[.acc ⟨fp,.write .weak n⟩]],[]⟩ ∨ r = (⟨[[.acc ⟨fp,.write .weak n⟩]],[]⟩ : Rec).fail) ∧
    ∃ y j ys, fp = .heap y j :: ys) ∨
  ∃ t i r issue rd a f g, wp t < 4 ∧ (H.runs t)[i]? = some r ∧
    H.X.ev issue = .own t (t,i) 0 (.issue .bulkGroup) ∧
    H.X.ev w = .unit issue ⟨g,.copy rd⟩ ∧
    (r = storeRec f g a ∨ r = (storeRec f g a).fail)

private theorem store (A : CLC.Started H H.start) (past : H.Past t i)
    (hr : (H.runs t)[i]? = some r) (external : ¬Shield.Internal r) :
    wp t < 4 ∧ ∃ r', Shape k r' ∧ (r = r' ∨ r = r'.fail) := by
  rcases lt_or_ge i (H.start t) with early|late
  · exact (external (pre_internal past early hr)).elim
  obtain ⟨bound,track⟩ := addresses A past late hr
  have step := (H.st_tape t).next hr
  refine ⟨?_,(stores_ok H.setup step bound track).resolve_left external⟩
  have mem : (H.st t i).pc ∈ Shield.stores := by
    by_contra h
    exact external (Shield.internal H.setup step h)
  have hz := bound.zone
  have h : Shield.zone (H.st t i).pc = ⟨0,128,0⟩ := by
    simp only [Shield.stores,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h|h|h|h <;> rw [h] <;> rfl
  rw [h] at hz
  simp only [Shield.Zone.has,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at hz
  unfold wp; omega

private theorem heap_head {fp : List Loc} (hl : l ∈ fp) (dest : ∀ x ∈ fp, Outward.Target k x) :
    ∃ y j ys, fp = .heap y j :: ys := by
  cases fp with
  | nil => cases hl
  | cons x xs =>
    obtain ⟨_,_,_,_,he⟩ := dest x (.head _)
    obtain ⟨a,b,_,_,_,rfl⟩ := allocLoc_byte he
    exact ⟨_,_,_,rfl⟩

private theorem scalar (A : CLC.Started H H.start) {x : Access Loc Empty .thread}
    (he : H.X.ev w = .own t (t,i) p (.acc x)) (hw : x.op.writes = true)
    (hl : l ∈ x.fp) (hb : l.ByteAt none) :
    Outward.Target k l ∧ H.Writer w := by
  obtain ⟨_,j,eq,ho⟩ := H.own he
  cases eq
  obtain ⟨r,hr,hm⟩ := Option.bind_eq_some_iff.mp ho
  have external : ¬Shield.Internal r := by
    obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hm
    exact fun h => h.own st (List.mem_of_getElem? hs) x (List.mem_of_getElem? hx) hw l hl hb
  obtain ⟨ht,r',shape,rel⟩ := store A (H.past_of he) hr external
  cases shape with
  | @tensor ls ld v dest =>
    rcases rel with rfl|rfl <;> rcases p with _|_|p <;> rcases j with _|j <;>
      simp [storeRec,StepOut.fail] at hm
  | @scalar fp n dest =>
    have hx : p = 0 ∧ x = ⟨fp,.write .weak n⟩ := by
      rcases rel with rfl|rfl <;> rcases p with _|_|p <;> rcases j with _|j <;>
        simp [StepOut.fail] at hm
      all_goals exact ⟨rfl,hm.symm⟩
    obtain ⟨rfl,rfl⟩ := hx
    exact ⟨dest l hl,.inl ⟨_,_,_,_,_,ht,hr,he,rel,heap_head hl dest⟩⟩

private theorem copied {x : Access Loc H.E .unit} {ls : List Loc}
    (h : CLC.renamed (H := H) x ⟨ls,.copy 0⟩) : ∃ rd, x = ⟨ls,.copy rd⟩ := by
  obtain ⟨name,t,i,u,h⟩ := h
  rcases x with ⟨fp,op⟩
  cases op <;> simp [Op.mapR] at h
  obtain ⟨rfl,_⟩ := h
  exact ⟨_,rfl⟩

private theorem tensor (A : CLC.Started H H.start) {x : Access Loc H.E .unit}
    (he : H.X.ev w = .unit a x) (hw : x.op.writes = true) (hl : l ∈ x.fp)
    (hb : l.ByteAt none) : Outward.Target k l ∧ H.Writer w := by
  obtain ⟨t,i,r,y,u,j,z,ha,hr,hm,hz⟩ := CLC.unit_at he
  rw [hz.fp.1] at hl
  rw [hz.fp.2.1] at hw
  have external : ¬Shield.Internal r := by
    obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hm
    exact fun h => h.unit st (List.mem_of_getElem? hs) z (List.mem_of_getElem? hx) hw l hl hb
  obtain ⟨ht,r',shape,rel⟩ := store A (H.past_of ha) hr external
  cases shape with
  | scalar dest =>
    rcases rel with rfl|rfl <;> simp [StepOut.fail] at hm
  | @tensor ls ld v dest =>
    obtain ⟨_,q,eq,hq⟩ := H.own ha
    cases eq
    rw [own_at hr] at hq
    have hy : y = .issue .bulkGroup := by
      rcases rel with rfl|rfl <;> rcases q with _|q <;> simp [StepOut.fail,storeRec] at hq
      all_goals exact hq.symm
    have hcopy : z = ⟨ld,.copy 0⟩ := by
      rcases rel with rfl|rfl <;> rcases u with _|u <;> rcases j with _|_|j <;>
        simp [storeRec,StepOut.fail] at hm
      all_goals first | exact hm.symm | (rw [← hm] at hw; cases hw)
    subst y z
    obtain ⟨rd,rfl⟩ := copied hz
    exact ⟨dest l hl,.inr ⟨_,_,_,_,rd,_,_,_,ht,hr,ha,he,rel⟩⟩

theorem confined (A : CLC.Started H H.start) (hw : H.X.Writes w)
    (hn : ¬H.X.IsInit w) (hl : H.X.In w l) (hb : l.ByteAt none) :
    Outward.Target k l ∧ H.Writer w := by
  cases he : H.X.ev w with
  | init => exact (hn ⟨_,_,he⟩).elim
  | own t pair p y =>
    obtain ⟨i,_,rfl,_⟩ := H.own he
    cases y <;> simp [Exec.Writes,Exec.acc?,he] at hw
    exact scalar A he hw (by simpa [Exec.In,Exec.fp,he,Ev.fp] using hl) hb
  | unit a z =>
    simp [Exec.Writes,Exec.acc?,he] at hw
    exact tensor A he hw (by simpa [Exec.In,Exec.fp,he] using hl) hb

end Lachesis.SparseAttention.History
