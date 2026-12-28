import Kernels.FA4Backward.Closed
import Kernels.FA4Backward.Initial

/-! # Reading a vector out of a thread's log

Index into a vector action by element number, and then recover its bytes
from the initial heap. The same action lookup works on stores. -/

namespace Lachesis.Backward
open Front Setup Script
open AllReduce (readVec writeVec)
variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread} {r : Record}
  {m n k i a w v : Nat} {x : Buffer} {u : Told}
  {A : Type} {p : Script A} {acts : List A} {log rs : List Record} {pos : Nat → Nat}

theorem Script.Positions.lookup (h : p.Positions t m rs acts log pos)
    (hr : log[i]? = some r) : rs[pos i]? = some r := by
  have lt := (List.getElem?_eq_some_iff.mp hr).1
  rw [← h.size] at lt
  obtain ⟨s,he,hs,_⟩ := h.seen _ _ (List.getElem?_eq_getElem lt)
  exact hs.trans (he.symm.trans hr)

theorem Script.Positions.mem (h : p.Positions t m rs acts log pos) (hr : r ∈ log) :
    ∃ i : Nat, rs[i]? = some r := by
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hr
  exact ⟨_,h.lookup hj⟩

theorem History.load {sem}
    (hr : (H.runs t)[i]? = some (readVec (D.vector t a w n) sem u)) (hk : k < n) :
    ownAt H.runs t i 0 k = some (.acc
      ⟨D.localBytes t (a+k*w) w,.read sem .ret (u.own k)⟩) := by
  rw [ownAt,hr]
  simp [readVec,Setup.vector,List.getElem?_zipIdx,List.getElem?_range hk]

theorem History.store {sem xs}
    (hr : (H.runs t)[i]? = some (writeVec (D.vector t a w n) sem w xs))
    (hk : k < n) (hv : xs[k]? = some v) :
    ownAt H.runs t i 0 k = some (.acc
      ⟨D.localBytes t (a+k*w) w,.write sem (v % 2^(8*w))⟩) := by
  rw [ownAt,hr]
  have hv' := List.getElem?_eq_some_iff.mp hv
  have lt : k < ((D.vector t a w n).zip xs).length := by simp [Setup.vector,hk,hv'.1]
  simp only [writeVec,Option.bind_some,List.getElem?_cons_zero,List.getElem?_map,
    List.getElem?_eq_getElem lt,List.getElem_zip,Option.map_some]
  simp [Setup.vector,hv'.2]

theorem History.input_vector (cf : Confined D.c D.A.ℓ H.X) (hx : x.input = true)
    (ok : D.Access x a (4*n)) (hc : H.Covered t i)
    (hr : (H.runs t)[i]? = some (readVec (D.vector t a 4 n) .weak u)) (hk : k < n) (f : Nat) :
    (u.own k).loaded 4 f = D.A.ℓ.word (a+k*4) := by
  obtain ⟨e,he⟩ := hc (History.load hr hk)
  exact H.input_read cf hx (ok.part hk) he f

end Lachesis.Backward
#print axioms Lachesis.Backward.History.input_vector
