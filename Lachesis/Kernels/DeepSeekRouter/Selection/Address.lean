import Kernels.DeepSeekRouter.Selection.Alignment
import Kernels.DeepSeekRouter.Selection.Stores
import Kernels.DeepSeekRouter.Global

/-! # A store touching either packed half has the same address tag

The packed allocation might contain other arrays. Only the four bytes
of the containing entry are needed to identify the first byte of each
overlapping store element and hence the address of its event.
-/

namespace Lachesis.Router.History
open Front Exec Cluster.Store

variable {g : Gate} {S : Launches} {A B : Launched}

private theorem packed_head (H : History g S A B) :
    ∃ base, ∀ (t : S.Thread) (ls : List Location) (o : Nat), o < Arr.packed.bytes g A.ℓ →
      ls[0]? = some (some t.1.val,arrayLoc A.ℓ .packed o) → S.host.address ls = some base := by
  obtain ⟨a,ha,lo,up⟩ := (H.contract.arrays .packed).2.2
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp ha
  refine ⟨a.base,?_⟩
  intro t ls o ho head
  have loc := allocLoc_eq _ hj (show a.base ≤ Arr.packed.addr A.ℓ + o by omega)
    (show Arr.packed.addr A.ℓ + o + 1 ≤ a.base + a.size by omega)
    (Nat.mod_one _) Nat.one_pos (fun i b h => H.first_admits.apart i j b a h hj)
  rw [arrayLoc,loc,Option.getD_some] at head
  cases ls with
  | nil => contradiction
  | cons l ls =>
    obtain rfl := Option.some.inj head
    have ordinary := (H.contract.device _ (H.member t.1)).2.2.1
    have allocs : (S.launches[t.1.val]'t.1.isLt).ℓ.allocs = A.ℓ.allocs := H.same_allocs t.1
    rw [Launches.address_heap (List.getElem?_eq_getElem t.1.isLt) ordinary,allocs,hj]
    rfl

private theorem first_byte (H : History g S A B) {o : Nat} {w : Win} (t : S.Thread)
    (hw : w = .generic ∨ w = .sp .global) (ho : o < Arr.packed.bytes g A.ℓ) :
    (S.prog.env t).locate w 1 (Arr.packed.addr A.ℓ + o) =
      some (some t.1.val,arrayLoc A.ℓ .packed o) := by
  have bytes := (H.array_bytes .packed t hw Nat.one_pos (Nat.mod_one _) ho).1
  simp only [Env.bytes,Option.bind_eq_bind,Option.bind_eq_some_iff] at bytes
  obtain ⟨_,_,result⟩ := bytes
  simpa [List.range_succ,arrayBytes] using (mapM_getElem? result).2 0

private theorem first_inside {p x r k a n b j y : Nat} (al : p%k=0) (addr : 4 ∣ a)
    (width : k=2 ∨ k=4) (inHalf : b=0 ∨ b=2) (hj : j<2) (hy : y<k)
    (start : x = p+r*k) (overlap : x+y = a + (4*n+b+j)) :
    ∃ c < 4, x = a+(4*n+c) := by
  refine ⟨x-(a+4*n),?_⟩
  rcases width with rfl|rfl <;> omega

private theorem same_head (H : History g S A B) {n b : Nat} {u : S.Thread} {ls : List Location}
    (hu : u.1.val=1) (hn : n < 8*rows A.ℓ) (half : b = 0 ∨ b = 2)
    (st : Element (S:=S) u ls)
    {l : Location} (hl : l ∈ spanBytes A.ℓ .packed (4*n+b) 2)
    (hf : l ∈ ls.map (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).byte) :
    ∃ c < 4, ls[0]? = some (some u.1.val,arrayLoc A.ℓ .packed (4*n+c)) := by
  obtain ⟨j,hj,rfl⟩ := mem_span.mp hl
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp hf
  have bound : 4*n+b+j < Arr.packed.bytes g A.ℓ := by change _ < 4*(8*rows A.ℓ);omega
  have atCell := H.array_loc _ _ bound
  obtain ⟨_,_,_,_,_,cell⟩ := allocLoc_byte atCell
  rw [cell] at eq atCell
  obtain ⟨w,k,m,p,xs,h,width,mem⟩ := st
  simp only [Env.elems,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,guarded,h⟩ := h
  obtain ⟨r,_,elem⟩ := mapM_mem h _ mem
  obtain ⟨y,hy,atByte⟩ := mapM_mem elem _ hz
  obtain ⟨hw,addr⟩ := heap H atByte eq
  have start : ((S.prog.env u).locate w (k*m) p).isSome := by
    simpa [guard] using congrArg Option.isSome guarded
  have al := aligned H hu hw width (dvd_mul_right _ m) start
  have ha : 4 ∣ Arr.packed.addr A.ℓ := (H.contract.arrays .packed).2.1
  obtain ⟨c,hc,where_⟩ := first_inside (r:=r) al ha width half hj (List.mem_range.mp hy)
    rfl (allocLoc_inj addr atCell)
  have atFirst := (mapM_getElem? elem).2 0
  rw [List.getElem?_range (show 0 < k by omega),Option.bind_some,Nat.add_zero,where_] at atFirst
  exact ⟨c,hc,atFirst.symm.trans (first_byte H u hw (by change _ < 4*(8*rows A.ℓ);omega))⟩

theorem packed_address (H : History g S A B) {e f : H.E} {t u : S.Thread}
    {i j n b w : Nat} {v : Val} {ls : List Location} {sem : Strength Wr}
    (_ht : t.1.val=1) (hu : u.1.val=1) (hn : n < 8*rows A.ℓ) (half : b = 0 ∨ b = 2)
    (he : H.X.ev e = .own t (t,i) 0
      (.acc ⟨arrayBytes (S:=S) A.ℓ t .packed (4*n+b) 2,.read .weak .ret v⟩))
    (hf : H.X.ev f = .own u (u,j) 0 (.acc ⟨ls,.write sem w⟩))
    (overlap : H.X.Overlap e f) : H.X.address e = H.X.address f := by
  obtain ⟨l,le,lf⟩ := overlap
  have bound : 4*n+b+2 ≤ Arr.packed.bytes g A.ℓ := by change _ ≤ 4*(8*rows A.ℓ);omega
  rw [In,H.array_fp bound he] at le
  rw [In,fp_own hf,Ev.fp] at lf
  obtain ⟨c,hc,first⟩ := same_head H hu hn half (element H hu hf) le lf
  obtain ⟨base,address⟩ := packed_head H
  rw [Exec.address,Exec.address,he,hf]
  exact (address t _ (4*n+b) (by omega) rfl).trans
    (address u _ _ (by change 4*n+c < 4*(8*rows A.ℓ);omega) first).symm

#print axioms packed_address
end Lachesis.Router.History
