import Kernels.GemmFp4.Chain

/-! # From the last multiply through the epilogue to two output bytes -/

namespace Lachesis.GemmFp4
open Front Static Numeric
open Lachesis.Float (bf16)

variable (ℓ : KLaunch) (d : KDecoded) {E : Type} (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)

/-- The scaled value and the reads and writes behind an element. -/
structure Origin (i j : Nat) (s f a w : E) (u x y : Nat) : Prop where
  word : G.wv s = .num u
  bytes : ∀ b < 2, ∃ l l' w', ℓ.allocLoc 1 ((written ℓ d).1 + 2 * (N ℓ * i + j) + b) = some l ∧ (G.fp s)[2 * (j % 2) + b]? = some l' ∧
    Copies G (s,l') (w',l) ∧ G.Writes w' ∧ ∀ e, G.In e l → ¬G.co w' e
  scaled : Scaled x y (bits u (16 * (j % 2)) 16)
  loaded : Earlier G f s ∧ G.rv f = .num x ∧ ∃ l, (G.fp w)[256 * (i % 128) + j % 256]? = some l ∧
    G.fp f = [l] ∧ G.rf w l f ∧ (G.space l).bits = 32
  factor : G.po a s ∧ G.rv a = .num y ∧ (G.fp a).length = 4 ∧
    ∀ b < 4, ∃ l z, ℓ.allocLoc 1 (alpha ℓ + b) = some l ∧ (G.fp a)[b]? = some l ∧ G.IsInit z ∧ G.In z l ∧ G.rf z l a
  last : Chain ℓ d G (i / 128) (j / 256) (4 * tiles (K ℓ) 256) w

variable {ℓ d G} {i j u x y : Nat} {s f a w : E} (O : Origin ℓ d G i j s f a w u x y)
include O

theorem Origin.element : Element ℓ d G i j := by
  obtain ⟨before,rvf,l,at_,fpf,rf,_⟩ := O.loaded
  obtain ⟨before',rva,_,bytes⟩ := O.factor
  refine ⟨s,u,O.word,fun b hb => ?_,f,a,x,y,before,.inl before',rvf,rva,O.scaled,
    ⟨4 * tiles (K ℓ) 256,w,_,by unfold tiles; omega,O.last.summed,at_,fpf,rf⟩,fun b hb => ?_⟩
  · obtain ⟨l,l',w',h₁,h₂,copy,h₃,h₄⟩ := O.bytes b hb
    exact ⟨l,l',w',h₁,h₂,.single copy,h₃,h₄⟩
  · obtain ⟨l,z,loc,here,init,inz,rf⟩ := bytes b hb
    rw [loc]; exact ⟨z,l,here,rf,z,init,inz,.refl⟩

theorem Origin.factor_word (C : Computed ℓ d G) : y = alphaWord ℓ d := by
  obtain ⟨_,rva,len,bytes⟩ := O.factor
  have heap (b : Nat) (hb : b < 4) : ∃ l, (G.fp a)[b]? = some l ∧ (G.space l).bits = 8 := by
    obtain ⟨l,_,loc,here,_⟩ := bytes b hb
    obtain ⟨κ,A,_,_,rfl⟩ := KLaunch.allocLoc_heap loc
    exact ⟨_,here,by rw [C.heap]; rfl⟩
  have size : (G.fp a).map (fun l => (G.space l).bits) = List.replicate 4 8 := by
    refine List.eq_replicate_iff.mpr ⟨by rw [List.length_map,len],fun v hv => ?_⟩
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
    obtain ⟨b,hb⟩ := List.mem_iff_getElem?.mp hl
    obtain ⟨l',e,h⟩ := heap b (by rw [← len]; exact (List.getElem?_eq_some_iff.mp hb).1)
    cases hb.symm.trans e
    exact h
  obtain ⟨_,z,_,_,_,_,rf⟩ := bytes 0 (by decide)
  have small := C.admitted.rv_num_lt (C.admitted.wf.rf_wf _ _ _ rf).2.1 rva
  rw [size] at small
  rw [← Nat.mod_eq_of_lt (show y < 2^32 from small)]
  refine (four_bytes (f := fun b => byte ℓ d (ℓ.allocLoc 1 (alpha ℓ + b))) fun b hb => ?_).trans ?_
  · obtain ⟨l,g,at_,here,init,ing,rfa⟩ := bytes b hb
    obtain ⟨l',at',⟨⟨_,_,inheap⟩,m,lt,value⟩⟩ := C.alpha b hb
    obtain rfl := Option.some.inj (at_.symm.trans at')
    obtain ⟨fpg,wvg⟩ := C.start g l init ing
    rw [← rva]
    refine (read_byte C.admitted (by rw [rva]; rfl) here rfa).2 _ (by rw [inheap,C.heap]; rfl) ⟨0,by rw [fpg]; rfl,?_⟩
    rw [wvg,value,at_,byte,Option.map_some,value]
    simpa [Val.part,Lachesis.bits] using lt
  · simp only [alphaWord,Finset.sum_range_succ,Finset.sum_range_zero]; ring

theorem Origin.accumulator (C : Computed ℓ d G) {z : Nat} (hz : sum ℓ d i j (4 * tiles (K ℓ) 256) = some z) : x = z := by
  obtain ⟨_,rvf,l,at_,fpf,rf,wide⟩ := O.loaded
  have part := O.last.cell C (Nat.mod_lt i (by decide : 0 < 128)) (Nat.mod_lt j (by decide : 0 < 256))
    (z := z) (by rw [Nat.div_add_mod,Nat.div_add_mod]; exact hz)
  have small := C.admitted.rv_num_lt (C.admitted.wf.rf_wf _ _ _ rf).2.1 rvf
  rw [fpf] at small
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,wide] at small
  have h := read_cell C.admitted (p := 0) (by rw [rvf]; rfl) wide (by rw [fpf]; rfl) at_ rf part
  rw [rvf] at h
  have : x % 2^32 = z := by simpa [Val.part,Lachesis.bits] using h
  rwa [Nat.mod_eq_of_lt (by simpa using small)] at this

theorem Origin.ends (C : Computed ℓ d G) :
    ∃ ls, bytesAt ℓ (tensor ℓ d 10 + 2 * (N ℓ * i + j)) 2 = some ls ∧
      ∀ v, Ends G ls v ↔ v = bits u (16*(j%2)) 16 := by
  have ad := C.admitted
  have before := O.factor.1
  have final (b : Nat) (hb : b < 2) : ∃ l, ℓ.allocLoc 1 (tensor ℓ d 10 + 2 * (N ℓ * i + j) + b) = some l ∧ (G.space l).bits = 8 ∧
      ∃ w, (G.Writes w ∧ G.In w l ∧ ∀ e, G.Writes e → G.In e l → ¬G.co w e) ∧ (G.wv w).obj = false ∧ (G.fp w).Nodup ∧
        Leaves G w l (Lachesis.bits u (16*(j%2)) 16 / 256^b % 256) := by
    obtain ⟨l,l',w,loc,from_,copy,wr,stays⟩ := O.bytes b hb
    obtain ⟨r,p,rfs,here,there,value⟩ := moved copy
    have mem : G.In w l := List.mem_of_getElem? there
    obtain ⟨κ,A,_,_,rfl⟩ := KLaunch.allocLoc_heap loc
    obtain ⟨data,once⟩ := C.final w _ wr mem (C.heap ..)
    have wide' : (G.space l').bits = 8 := C.stores a s l' u before (ad.wf.rf_wf _ _ _ rfs).1 (List.mem_of_getElem? from_) O.word
    have left := (read_byte ad (by rw [← value]; exact data) here rfs).2 (Lachesis.bits u (16*(j%2)) 16 / 256^b % 256) wide' ⟨_,from_,by
      rw [O.word,part_eight]
      unfold Lachesis.bits
      rcases Nat.mod_two_eq_zero_or_one j with e | e <;> rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> rw [e] <;> norm_num <;> omega⟩
    exact ⟨_,loc,by rw [C.heap]; rfl,w,⟨wr,mem,fun e _ at_ => stays e at_⟩,data,once,p,there,by rw [value]; exact left⟩
  obtain ⟨l₀,loc₀,last₀⟩ := final 0 (by decide)
  obtain ⟨l₁,loc₁,last₁⟩ := final 1 (by decide)
  refine ⟨[l₀,l₁],?_,ends_word ad (show _ < 256 ^ 2 from (Nat.mod_lt _ (by positivity)).trans_eq (by norm_num)) ?_⟩
  · simp only [bytesAt,show List.range 2 = [0,1] from rfl,List.mapM_cons,List.mapM_nil,loc₀,loc₁,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  · rintro (_ | _ | b) l e
    · cases e; exact last₀
    · cases e; exact last₁
    · cases e

end Lachesis.GemmFp4
