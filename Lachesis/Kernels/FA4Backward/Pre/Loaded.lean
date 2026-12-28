import Kernels.FA4Backward.Pre.Run
import Kernels.FA4Backward.Logged
import Kernels.FA4Backward.PrepareMath

/-! # The preprocess uses the caller's saved output, upstream derivative
and natural logarithm. Use the actual logged load records, including
the choice of fallback. -/

namespace Lachesis.Backward.Pre
open Front Setup Script
open AllReduce (readVec)
open FA4Causal (G)
variable {S : Launches} {H : History S} {D : Setup S} {t : S.Thread}
  {r : Record} {c : Calculation} {x : Buffer} {j k : Nat}

namespace Computed

theorem record (h : Computed D H t c) (hr : r ∈ c.records D t) : ∃ i : Nat, (H.runs t)[i]? = some r := by
  obtain ⟨_,pos,hp⟩ := h
  exact hp.mem (List.mem_reverse.mpr hr)

theorem log (h : Computed D H t c) (ht : Active D t) (all : ∀ i, H.Covered t i)
    (cf : Confined D.c D.A.ℓ H.X) (i : tid t < 128) :
    c.x = savedLog D.c D.A.ℓ (batch D t) (head D t (tid t)) (token D t (tid t)) := by
  have first := h.1.1
  rw [LogRead,ite_eq_left (i.trans_le ht.remaining.1)] at first
  obtain ⟨u,y,hb,he⟩ := first
  obtain ⟨p,hp⟩ := h.record (r:=readVec (logs D t) .weak u) (by
    simp only [Calculation.records,hb,List.mem_cons,List.mem_append,List.not_mem_nil]
    tauto)
  exact he.trans (History.input_vector (x:=.lse) (k:=0) (n:=1) cf rfl
    (ht.log_access (i.trans_le ht.remaining.1)) (all p) hp (by decide) y)

theorem loaded (h : Computed D H t c) (hj : j < 8) {v : Answer}
    (hx : x = .o ∧ v = c.input.o j ∨ x = .g ∧ v = c.input.g j) :
    ∃ i : Nat, (H.runs t)[i]? = some (vectorRead D t x j v) := by
  apply h.record
  have mem : vectorRead D t x j v ∈ c.input.log D t := by
    apply List.mem_reverse.mpr
    apply List.mem_flatMap.mpr
    refine ⟨j,List.mem_range.mpr hj,?_⟩
    rcases hx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .head _
    exact .tail _ (.head _)
  exact .tail _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (.tail _ (List.mem_append_left _ mem))))))

private theorem decoded {v : Answer} (hb : x = .o ∨ x = .g)
    (eq : v.word (k/2) = D.A.ℓ.word (slice D t x j + (k/2)*4)) :
    v.half k = input D.c D.A.ℓ x (batch D t) (head D t (part t j))
      (token D t (part t j)) (column t + k) := by
  have idx : slice D t x j + (k/2)*4 = D.c.matrix x (batch D t) (head D t (part t j))
      (token D t (part t j)) ((column t+k)/2*2) := by
    rcases hb with rfl|rfl <;> dsimp only [slice,column,Call.matrix] <;> omega
  have small : (column t + k)%2 = k%2 := by unfold column; omega
  have no : ¬ (x = .k ∨ x = .v) := by rcases hb with rfl|rfl <;> simp
  rw [Answer.half,eq,idx,input,ite_eq_right (fun h => no h.1),small]
  unfold Nat.field bits
  rw [show k%2*16 = 8*(k%2*2) by omega,pow_mul]
  rfl

theorem half (h : Computed D H t c) (ht : Active D t) (all : ∀ i, H.Covered t i)
    (cf : Confined D.c D.A.ℓ H.X) (hj : j < 8) (hk : k < 8)
    {v : Answer} (hx : x = .o ∧ v = c.input.o j ∨ x = .g ∧ v = c.input.g j) :
    v.half k = input D.c D.A.ℓ x (batch D t) (head D t (part t j))
      (token D t (part t j)) (column t + k) := by
  have hb : x = .o ∨ x = .g := hx.imp And.left And.left
  obtain ⟨p,hp⟩ := h.loaded hj hx
  apply decoded hb
  exact History.input_vector (n:=4) (k:=k/2) (x:=x) (u:=v.told) cf
    (by rcases hb with rfl|rfl <;> rfl) (ht.slice_access hb hj) (all p) hp (by omega) (v.pick.num (k/2))

end Computed
end Lachesis.Backward.Pre
#print axioms Lachesis.Backward.Pre.Computed.half
