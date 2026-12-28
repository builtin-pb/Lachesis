import Kernels.FA4SplitContext.PrepareMemory
import Kernels.FA4SplitContext.TileStream
import Kernels.FA4SplitContext.Tile
import Kernels.DeepSeekRouter.Producer.InputBits
import Proofs.Kit.Param

/-! # Cumulative offsets as bytes in the allocation shared by three launches

The reader's raw location carries its launch index. Its graph footprint
forgets that index on heap bytes. Initial events there use the identical
memory mapping guaranteed by the host contract. -/

namespace Lachesis.FA4SplitContext.History
open Front Exec
variable {c : Call} {S : Launches} {p f a : Launched} (H : History c S p f a)
  {x : Buffer} {o n i : Nat}

include H
theorem input_byte (hx : x ∈ [Buffer.cuQ, .cuK, .q, .k])
    (ho : o+4 ≤ c.bytes x) (hi : i < 4) :
    S.prog.init (none,arrayLoc c p.ℓ x (o+i)) = .num (p.ℓ.word (c.base x+o) / 256^i % 256) := by
  obtain ⟨alloc,ha,lo,up,init⟩ := H.contract.given _ hx
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp ha
  have find : p.ℓ.allocs.find? (fun b => b.base ≤ c.base x+o ∧
      c.base x+o+4 ≤ b.base+b.size) = some alloc := by
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp
      ((List.find?_isSome (xs := p.ℓ.allocs) (p := fun b =>
        b.base ≤ c.base x+o ∧ c.base x+o+4 ≤ b.base+b.size)).mpr
        ⟨alloc,ha,by simp; omega⟩)
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some hb)
    have u := List.find?_some hb
    simp only [decide_eq_true_eq] at u
    obtain rfl : k = j := by
      by_contra ne
      rcases H.first_admits.apart k j b alloc hk hj ne with h|h <;> omega
    exact hb.trans (hk.symm.trans hj)
  let u := c.base x + o - alloc.base
  have nums : ∀ b < 4, (alloc.init (u+b)).isSome := by
    intro b hb
    rw [show u+b = c.base x-alloc.base+(o+b) by unfold u; omega]
    exact init _ (by omega)
  have byte : (alloc.init (u+i)).map Fin.val = some (p.ℓ.word (c.base x+o) / 256^i % 256) := by
    rw [KLaunch.word,find,Option.map_some,Option.getD_some]
    have h := Router.History.byte_of_sum (fun b => alloc.init (u+b)) nums hi
    rw [bits,pow_mul,show 2^8 = 256 from rfl] at h
    exact h
  have mem := (H.accepts.2.1 p (by rw [H.launches];simp)).2.2.2.1 j _ hj
  have ident := (H.contract.device p (by simp)).2.2.2.2.1
  rw [mem,ident] at byte
  obtain ⟨v,hv,eq⟩ := Option.map_eq_some_iff.mp byte
  have loc := allocLoc_eq _ hj (show alloc.base ≤ c.base x+(o+i) by omega)
    (show c.base x+(o+i)+1 ≤ alloc.base+alloc.size by omega) (Nat.mod_one _) Nat.one_pos
    (fun k b h => H.first_admits.apart k j b alloc h hj)
  rw [show c.base x+(o+i)-alloc.base = u+i by unfold u; omega] at loc
  change S.init j (u+i) = some v at hv
  simp only [arrayLoc,loc,Option.getD_some,Launches.prog,hv,eq]

theorem array_fp {t : S.Thread} {e : H.E} {q k op} (he : o+n ≤ c.bytes x)
    (ev : H.X.ev e = .own t q k (.acc ⟨(arrayBytes c p.ℓ x o n).map (some t.1.val,·),op⟩)) :
    H.X.fp e = (arrayBytes c p.ℓ x o n).map (none,·) := by
  rw [fp_own ev]
  exact H.heap_names t.1.isLt (fun _ => bytesAt.heap (H.bytes x he))

theorem array_bits {l} (hl : l ∈ (arrayBytes c p.ℓ x o n).map (none,·)) :
    (H.X.space l).bits = 8 := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
  rw [H.graph.space]
  rfl

theorem prefix_load {t : S.Thread} {e : H.E} {q k} {b : Nat} {v : Val}
    (hx : x ∈ [Buffer.cuQ,.cuK]) (hb : b ≤ c.batch)
    (ev : H.X.ev e = .own t q k
      (.acc ⟨(arrayBytes c p.ℓ x (4*b) 4).map (some t.1.val,·), .read .weak .ret v⟩))
    (clean : ∀ w l, H.X.rf w l e → H.X.IsInit w) :
    v = .num (if x = .cuQ then c.q b else c.k b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  have he : 4*b+4 ≤ c.bytes x := by
    rcases hx with rfl|rfl <;> change 4*b+4 ≤ 4*(c.batch+1) <;> omega
  have hx' : x ∈ [Buffer.cuQ,.cuK,.q,.k] := by rcases hx with rfl|rfl <;> simp
  have fp := H.array_fp he ev
  have len : ((arrayBytes c p.ℓ x (4*b) 4).map (fun l => ((none : Option Nat),l))).length = 4 := by
    simp [arrayBytes]
  have bits := fun l h => H.array_bits (x:=x) (o:=4*b) (n:=4) (l:=l) h
  have hr : H.X.Reads e := by simp [Reads,acc?,ev,Op.reads]
  obtain ⟨y,hy,eq⟩ := rv_of_inits H.ok hr fp (p.ℓ.word (c.base x + 4*b)) clean (by
    intro j l z w hj hw
    have lt := (List.getElem?_eq_some_iff.mp hj).1
    rw [len] at lt
    simp only [arrayBytes,List.getElem?_map,List.getElem?_range lt,Option.map_some,
      Option.some.injEq] at hj
    subst l
    rw [H.graph.initial_value hw]
    exact H.input_byte hx' he lt) bits
  have small := H.ok.rv_num_lt hr hy
  rw [fp,width_sum bits,len,pow_mul] at small
  change y < 256^4 at small
  rw [len,Nat.mod_eq_of_lt small] at eq
  have bound := H.contract.prefix_mono hb le_rfl
  have word : p.ℓ.word (c.base x + 4*b) = (if x = .cuQ then c.q b else c.k b) := by
    rcases hx with rfl|rfl
    · exact (H.contract.offsets b hb).1
    · exact (H.contract.offsets b hb).2
  have fit : (if x = .cuQ then c.q b else c.k b) < 256^4 := by
    split
    · exact bound.1.trans_lt (H.contract.queries_le.trans_lt (by decide))
    · exact bound.2.trans_lt (H.contract.selection.2.2.2.2.trans_lt (by decide))
  rw [word,Nat.mod_eq_of_lt fit] at eq
  rw [eq] at hy
  simpa [rv,acc?,ev,Op.rv?] using hy

end Lachesis.FA4SplitContext.History

#print axioms Lachesis.FA4SplitContext.History.prefix_load
