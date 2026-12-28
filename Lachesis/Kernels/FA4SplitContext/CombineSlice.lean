import Kernels.FA4SplitContext.CombineBytes
import Kernels.FA4SplitContext.Publish

/-! # Reconstruct either half of a sixteen-byte asynchronous fill -/

namespace Lachesis.FA4SplitContext.Combine.Shared
open Front Exec
open Dispatch (Location)
variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i k off u : Nat} {v : Val} {e d : H.E}

theorem slice8 (ht : t.1.val = 2) (h : off+8 ≤ 16)
    (ev : H.X.ev e = .own t (t,i) 0
      (.acc ⟨localBytes t (ring k t.2.2.val+off) 8,.read .weak .ret v⟩))
    (hf : H.X.fp d = stage t k) (val : H.X.wv d = .num u)
    (only : ∀ w n, addr t.2.1.val n ∈ stage t k → H.X.rf w (addr t.2.1.val n) e → w = d) :
    v = .num (u.field off 8) := by
  have rd : H.X.Reads e := by rw [Reads,acc?,ev]; rfl
  have rv' : H.X.rv e = v := by rw [rv,acc?,ev]; rfl
  have sp := fun l (mem : l ∈ localBytes t (ring k t.2.2.val+off) 8) => bits8 H ht mem
  have atD (j : Nat) (hj : j < 8) : (H.X.fp d)[off+j]? =
      some (addr t.2.1.val (ring k t.2.2.val+(off+j))) := by
    simp only [hf,stage,localBytes,List.getElem?_map,List.getElem?_range (by omega : off+j<16),
      Option.map_some,addr,ht]
  have atE (j : Nat) (hj : j < 8) : (H.X.fp e)[j]? =
      some (addr t.2.1.val (ring k t.2.2.val+(off+j))) := by
    simp only [fp ev,localBytes,List.getElem?_map,List.getElem?_range hj,
      Option.map_some,addr,ht,Nat.add_assoc]
  rcases H.ok.wf.rv_wf _ rd with ⟨obj,w,l,rf,eq⟩|⟨⟨a,eq,lt⟩,part⟩
  · have mem := (H.ok.wf.rf_wf _ _ _ rf).2.2.2
    rw [In,fp ev] at mem
    obtain ⟨j,hj,rfl⟩ := (member ht).mp mem
    rw [Nat.add_assoc] at rf
    rw [eq,only w _ (by rw [←hf]; exact List.mem_of_getElem? (atD j hj)) rf,val] at obj
    cases obj
  rw [fp ev,width_sum sp,localBytes,List.length_map,List.length_range] at lt
  rw [←rv',eq]
  have size : u.field off 8 < 2^(8*8) := Nat.mod_lt _ (by decide : 0 < 256^8)
  refine congrArg Val.num (num_eq_of_parts (k:=8) lt size ?_)
  intro j hj
  obtain ⟨w,rf⟩ := H.ok.wf.rf_total _ _ rd (List.mem_of_getElem? (atE j hj))
  obtain rfl : w = d := only w _ (by rw [←hf]; exact List.mem_of_getElem? (atD j hj)) rf
  have byte := sp _ (by rw [←fp ev]; exact List.mem_of_getElem? (atE j hj))
  have hh := (part _ _ rf).2 j (off+j) (bits u (8*(off+j)) 8) (atE j hj) (atD j hj)
    (by rw [val,byte,Val.part])
  rw [eq,byte] at hh
  apply Option.some.inj
  change (Val.num a).part 8 j = (Val.num (u.field off 8)).part 8 j
  rw [hh,part_eight,History.field_byte hj,←part_eight,Val.part]

end Lachesis.FA4SplitContext.Combine.Shared
