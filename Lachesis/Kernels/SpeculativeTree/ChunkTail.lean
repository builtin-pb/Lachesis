import Kernels.SpeculativeTree.ChunkRawStore

/-! # Only the output pointer, slot and thread registers are needed at PC 274 -/

namespace Lachesis.SpeculativeTree.Chunk.Raw
open Front Lachesis.Flow

variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  (H : History S programs n calls) {t : S.Thread} (ht : t.1.val%3 = 1)
  {T : Track (S.prog.env t) (fun _ => True)} {m : Nat}

include H ht

set_option maxHeartbeats 800000 in
theorem stores (p : T.Walk 0 0 274 m (location (calls (t.1.val/3)) t) []) :
    ∃ j rs, T.Walk 0 j 290 m [] rs ∧
      ∀ i r, (i,r) ∈ rs → Bounded (calls (t.1.val/3)) t r := by
  let x := calls (t.1.val/3)
  let u := t.2.2.val
  let k := t.2.1.val
  let r := batch x t
  let z := chunk x t
  let l := x.size*x.chunks+k
  have h := H.chunk_text (t:=t) ht
  have hx : x.Inputs S.launches[t.1].ℓ := H.inputs t.1
  obtain ⟨hr,hz,hu⟩ := bounds H ht
  have q := p.alu (ns:=[u,0]) h rfl rfl rfl rfl rfl (nonzero hu)
  have q := q.branch (w:=ind (u ≠ 0)) h rfl rfl rfl
  simp only [ind_eq,not_not] at q
  by_cases he : u = 0
  case neg =>
    rw [ite_eq_right he] at q
    exact ⟨_,_,q.keep _ trivial,by simp⟩
  case pos =>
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
    have q := q.alu (ns:=[x.ptr .sums]) h rfl rfl rfl rfl rfl (a_mov _)
    have q := q.alu (ns:=[x.chunks]) h rfl rfl rfl rfl rfl (a_mov _)
    have q := q.alu (ns:=[r,x.chunks,z]) (w:=k) h rfl rfl rfl rfl rfl
      (by rw [a_mad,slot,Nat.mod_eq_of_lt small])
    have q := q.alu (ns:=[k,4]) (w:=4*k) h rfl rfl rfl rfl rfl
      (by rw [a_wide small (by decide),Nat.mul_comm])
    have q := q.alu (ns:=[x.ptr .sums,4*k]) (w:=x.addr .sums k) h rfl rfl rfl rfl rfl
      (by rw [a_add]; exact Nat.mod_eq_of_lt (H.addr_lt64 t .sums k first))
    obtain ⟨w₀,q⟩ := attempt H ht q (a:=.sums) (.inl rfl) first rfl rfl rfl
    have q := q.alu (ns:=[x.size,r]) (w:=x.size+r) h rfl rfl rfl rfl rfl
      (by rw [a_add]; exact Nat.mod_eq_of_lt (by omega))
    have q := q.alu (ns:=[x.size+r,x.chunks,z]) (w:=l) h rfl rfl rfl rfl rfl
      (by rw [a_mad,Nat.add_mul,Nat.add_assoc,slot]; exact Nat.mod_eq_of_lt small')
    have q := q.alu (ns:=[l,4]) (w:=4*l) h rfl rfl rfl rfl rfl
      (by rw [a_wide small' (by decide),Nat.mul_comm])
    have q := q.alu (ns:=[x.ptr .sums,4*l]) (w:=x.addr .sums l) h rfl rfl rfl rfl rfl
      (by rw [a_add]; exact Nat.mod_eq_of_lt (H.addr_lt64 t .sums l second))
    obtain ⟨w₁,q⟩ := attempt H ht q (a:=.sums) (.inl rfl) second rfl rfl rfl
    have q := q.alu (ns:=[x.ptr .valid]) h rfl rfl rfl rfl rfl (a_mov _)
    have q := q.alu (ns:=[x.ptr .valid,4*k]) (w:=x.addr .valid k) h rfl rfl rfl rfl rfl
      (by rw [a_add]; exact Nat.mod_eq_of_lt (H.addr_lt64 t .valid k third))
    obtain ⟨w₂,q⟩ := attempt H ht q (a:=.valid) (.inr rfl) third rfl rfl rfl
    refine ⟨_,_,q.keep _ trivial,?_⟩
    intro j r hr
    simp only [List.nil_append,List.cons_append,List.mem_cons,List.not_mem_nil,or_false,
      Prod.mk.injEq] at hr
    rcases hr with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
    · exact w₀
    · exact w₁
    · exact w₂

end Lachesis.SpeculativeTree.Chunk.Raw
