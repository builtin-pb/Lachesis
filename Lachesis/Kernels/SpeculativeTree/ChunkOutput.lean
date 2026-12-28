import Kernels.SpeculativeTree.ChunkPublish
import Kernels.SpeculativeTree.ChunkPrologue

/-! # The two planes and the last-valid word, then the grid trigger -/

namespace Lachesis.SpeculativeTree.Chunk
open Front Flow

variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  (H : History S programs n calls) {t : S.Thread} (ht : t.1.val%3 = 1)
  {T : LaneTrack (calls (t.1.val/3)) t} {i j a b c : Nat} {rs : List (Nat × Record)}

private theorem disp {v : Nat} (hv : v < 2^64) :
    some (ofInt 64 ((v : Int) + 0)) = some v := congrArg some (ofInt_add (by omega) hv)

include H ht

set_option maxHeartbeats 900000 in
theorem output_words (p : T.Walk i j 274 16
    ((260,c)::(99,a)::(192,b)::location (calls (t.1.val/3)) t) rs) :
    let x := calls (t.1.val/3)
    T.Walk i (j+(if t.2.2.val = 0 then 16 else 2)) 290 16 []
      (rs ++ if t.2.2.val = 0 then
       [(j+7,output x t 0 (a%2^32)),(j+12,output x t 1 (b%2^32)),(j+15,output x t 2 (c%2^32))]
      else []) := by
  intro x
  let u := t.2.2.val
  let k := t.2.1.val
  let r := batch x t
  let z := chunk x t
  let l := x.size*x.chunks+k
  have h := H.chunk_text (t:=t) ht
  have hx : x.Inputs S.launches[t.1].ℓ := H.inputs t.1
  obtain ⟨hr,hz,hu⟩ := bounds H ht
  have q := p.resume.alu (ns:=[u,0]) h rfl rfl rfl rfl rfl (nonzero hu)
  have q := q.branch (w:=ind (u ≠ 0)) h rfl rfl rfl
  simp only [ind_eq,not_not] at q
  split
  case isFalse hn =>
    rw [ite_eq_right hn] at q
    exact p.join (q.keep _ trivial)
  case isTrue he =>
    rw [ite_eq_left he] at q
    have slot : r*x.chunks+z = k := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    have dim : r*x.chunks+z < x.size*x.chunks ∧ x.size*x.chunks ≤ 1024*512 := hx.slot_lt hr hz
    have first : k < x.length .sums := by rw [Batch.length]; omega
    have second : l < x.length .sums := by rw [Batch.length]; unfold l; omega
    have third : k < x.length .valid := by rw [Batch.length]; omega
    have small : k < 2^32 := by omega
    have small' : l < 2^32 := by unfold l; omega
    have size : x.size ≤ 1024 := hx.sizes.2.1
    have size' : r < x.size := hr
    have adr := H.addr_lt64 t .sums k first
    have adr' := H.addr_lt64 t .sums l second
    have last := H.addr_lt64 t .valid k third
    have q := q.alu (ns:=[x.ptr .sums]) h rfl rfl rfl rfl rfl (a_mov _)
    have q := q.alu (ns:=[x.chunks]) h rfl rfl rfl rfl rfl (a_mov _)
    have q := q.alu (ns:=[r,x.chunks,z]) (w:=k) h rfl rfl rfl rfl rfl
      (by rw [a_mad,slot,Nat.mod_eq_of_lt small])
    have q := q.alu (ns:=[k,4]) (w:=4*k) h rfl rfl rfl rfl rfl
      (by rw [a_wide small (by decide),Nat.mul_comm])
    have q := q.alu (ns:=[x.ptr .sums,4*k]) (w:=x.addr .sums k) h rfl rfl rfl rfl rfl
      (by rw [a_add]; exact Nat.mod_eq_of_lt adr)
    have q := q.put (xs:=[a]) h rfl rfl (disp adr) rfl (H.elements_word t .sums k first)
    have q := q.alu (ns:=[x.size,r]) (w:=x.size+r) h rfl rfl rfl rfl rfl
      (by rw [a_add]; exact Nat.mod_eq_of_lt (by omega))
    have q := q.alu (ns:=[x.size+r,x.chunks,z]) (w:=l) h rfl rfl rfl rfl rfl
      (by rw [a_mad,Nat.add_mul,Nat.add_assoc,slot]; exact Nat.mod_eq_of_lt small')
    have q := q.alu (ns:=[l,4]) (w:=4*l) h rfl rfl rfl rfl rfl
      (by rw [a_wide small' (by decide),Nat.mul_comm])
    have q := q.alu (ns:=[x.ptr .sums,4*l]) (w:=x.addr .sums l) h rfl rfl rfl rfl rfl
      (by rw [a_add]; exact Nat.mod_eq_of_lt adr')
    have q := q.put (xs:=[b]) h rfl rfl (disp adr') rfl (H.elements_word t .sums l second)
    have q := q.alu (ns:=[x.ptr .valid]) h rfl rfl rfl rfl rfl (a_mov _)
    have q := q.alu (ns:=[x.ptr .valid,4*k]) (w:=x.addr .valid k) h rfl rfl rfl rfl rfl
      (by rw [a_add]; exact Nat.mod_eq_of_lt last)
    have q := q.put (xs:=[c]) h rfl rfl (disp last) rfl (H.elements_word t .valid k third)
    exact p.join (q.keep _ trivial)

theorem finish (p : T.Walk i j 290 16 [] rs) :
    ∃ first, T.Walk i (j+2) (S.prog.env t).code.length 16 []
      (rs ++ [(j,⟨[[.launchDependents first]],[]⟩),(j+1,⟨[[.exit]],[]⟩)]) := by
  have h := H.chunk_text (t:=t) ht
  obtain ⟨first,q⟩ := p.resume.launchDependents h rfl rfl
  exact ⟨first,p.join (q.exit h rfl rfl)⟩

end Lachesis.SpeculativeTree.Chunk
