import Kernels.AllReduce.TransferRows
import Kernels.AllReduce.Slot.Bound

/-! # Every accessed byte

The classified transfers cover both ends of the copies. Every other
memory instruction reaches the controls, a buffer, the calling
launch's parameter or an object of the issuing block. -/

namespace Lachesis.AllReduce.History
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} {A : H.Control} {B : Buffers A}
    {e : H.E} {l : Location}

inductive ByteCase (H : History S C) (e : H.E) : Location → Prop where
  | heap {m b : ℕ} : (m < 8 → b < 3*C.size) → (8 ≤ m → m < 16 → b < 36) → ByteCase H e (byte m b)
  | param {κ : Fin S.launches.length} {b : ℕ} : b < 648 →
      ByteCase H e (some κ.val,.byte (argument S.launches[κ]).name none b)
  | row {κ : Fin S.launches.length} {c b : ℕ} : H.X.originCta e = (κ.val,c) →
      ByteCase H e (some κ.val,.byte rowName (some (c,none)) b)
  | warp {κ : Fin S.launches.length} {c b : ℕ} : H.X.originCta e = (κ.val,c) →
      ByteCase H e (some κ.val,.byte warpName (some (c,none)) b)
  | bar {κ : Fin S.launches.length} {c : ℕ} {b : Fin 16} : H.X.originCta e = (κ.val,c) →
      ByteCase H e (some κ.val,.bar c b)
  | meet {κ : Fin S.launches.length} {c w n : ℕ} : H.X.originCta e = (κ.val,c) →
      ByteCase H e (some κ.val,.meet c w full n)

private theorem tensor_case {j r x o n} (at_ : H.TensorAt j r x o n e) (hit : H.X.In e l) :
    H.ByteCase e l := by
  rw [In,at_.fp,globalBytes.mem] at hit
  obtain ⟨b,_,rfl⟩ := hit
  have := at_.memory.1
  exact .heap (by omega) (by omega)

private theorem shared_case {t : S.Thread} {o n}
    (addr : H.X.fp e = sharedBytes t.1.val t.2.1.val rowName o n)
    (cta : H.X.originCta e = S.prog.cta t) (hit : H.X.In e l) : H.ByteCase e l := by
  rw [In,addr,sharedBytes.mem] at hit
  obtain ⟨_,_,rfl⟩ := hit
  exact .row (κ:=t.1) cta

namespace Transfers
variable (T : Transfers B)

private theorem own_case (eclass : T.Classified e) (hit : H.X.In e l) : H.ByteCase e l := by
  cases eclass with
  | tensorRead r => exact tensor_case r.facts.2.2 hit
  | tensorStore w => exact tensor_case (T.tensors.facts w).2.1 hit
  | sum w =>
    obtain ⟨_,_,ev⟩ := w
    exact shared_case ((fp_own ev).trans sharedBytes.mapped)
      (by rw [originCta,ev]; exact H.graph.own_cta ev) hit
  | load r =>
    obtain ⟨_,_,_,ev⟩ := r
    exact shared_case ((fp_own ev).trans sharedBytes.mapped)
      (by rw [originCta,ev]; exact H.graph.own_cta ev) hit
  | copy w =>
    obtain ⟨_,_,ei,_,ev⟩ := w
    exact shared_case ((fp_unit ev).trans sharedBytes.mapped)
      (by rw [originCta,ev]; exact H.graph.own_cta ei) hit

private theorem word_bound (active : A.located ∨ H.X.Writes e) {m b}
    (hop : H.X.IsMemOp e) (no : ¬H.X.IsInit e) (hit : H.X.In e (byte m b))
    (lo : 8 ≤ m) (hi : m < 16) : b < 36 := by
  rw [← Nat.add_sub_of_le lo] at hit
  rcases A.reaches (r:=m-8) (by omega) hop no hit active with
    ⟨_,⟨_,(⟨_,_⟩|⟨_,_⟩),_⟩|⟨_,_,_,_,_,_⟩|⟨_,_⟩⟩ <;> omega

private theorem heap_space {m b} (H : History S C) : H.X.space (byte m b) = .global := by
  rw [H.graph.space]
  rfl

include T in
theorem case_of (guard : H.X.space l = .global → A.located ∨ H.X.Writes e)
    (hop : H.X.IsMemOp e) (no : ¬H.X.IsInit e) (hit : H.X.In e l) : H.ByteCase e l := by
  rcases T.partition hop no with own|⟨_,off⟩
  · exact T.own_case own hit
  obtain ⟨t,v,tag,eq,cta⟩ := off l hit
  by_cases other : ∀ a b, v ≠ Loc.heap a b
  · rw [Launches.byte_own other] at eq
    subst l
    have here := cta.resolve_left (by rintro ⟨a,b,eq⟩; exact other _ _ eq)
    cases v <;> simp only [ancillary] at tag
    case byte v p b =>
      rcases p with _|⟨c,_|u⟩
      · obtain ⟨rfl,lt⟩ := tag
        exact .param (κ:=t.1) lt
      · obtain ⟨rfl,rfl⟩ := tag
        exact .warp (κ:=t.1) here
      · exact tag.elim
    case bar c b =>
      subst c
      exact .bar (κ:=t.1) here
    case meet c w mask n =>
      obtain ⟨rfl,rfl,rfl⟩ := tag
      exact .meet (κ:=t.1) here
    case heap => exact (other _ _ rfl).elim
  push Not at other
  obtain ⟨a,b,rfl⟩ := other
  rw [Launches.byte_heap (List.getElem?_eq_getElem t.1.isLt)] at eq
  subst l
  exact .heap (fun hr => B.bound hr hop no hit) (word_bound (guard (heap_space H)) hop no hit)

include T in
theorem byte_cases (located : A.located) (hop : H.X.IsMemOp e) (no : ¬H.X.IsInit e)
    (hit : H.X.In e l) : H.ByteCase e l :=
  T.case_of (fun _ => .inl located) hop no hit

end Transfers
end Lachesis.AllReduce.History
