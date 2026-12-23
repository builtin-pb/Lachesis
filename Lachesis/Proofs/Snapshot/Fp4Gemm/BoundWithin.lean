import Proofs.Snapshot.Fp4Gemm.BoundKernel
import Proofs.Snapshot.Fp4Gemm.BoundRound
import Proofs.Snapshot.Fp4Gemm.Elements

/-! # The bound, from the last running sums

An element's origin (`Elements.origin`) is one store of a number that the epilogue scaled. The number is the last running sum's, in its
cell, and `alpha` the launch's; so the bound on the sum (`LastValues`) goes through the epilogue's rounding (`scaled`, `combined`), and
the element's two bytes end holding that word (`ends_word`). -/
namespace Lachesis.Fp4.Numeric
open Front Static Project Warp Elements
open Lachesis.Float (f32 bf16)

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {T : Tale v (fun t => (runs t).length) wins}

/-- **What the multiplies' arithmetic gives**: each element inside the output of a turn's last running sum is finite, no larger than its
terms' size, and within four roundings for each 256 of `K` of the exact sum. -/
def LastValues (T : Tale v (fun t => (runs t).length) wins) : Prop := ∀ {t : Thread ℓ} {i q : Nat} {w : E}, Last T t i q w →
  ∀ r < 128, ∀ n < 256, let I := 128 * (2 * (tileOf ℓ (pair t) i % high ℓ) + q) + r; let J := 256 * (tileOf ℓ (pair t) i / high ℓ % wide ℓ) + n
    I < M ℓ → J < N ℓ → ∃ z, (G.wv w).part 32 (256 * r + n) = some z ∧ (f32.ex false z).fin = true ∧ |val f32 z| ≤ bulk ℓ program I J ∧
      |val f32 z - product ℓ program I J| ≤ 4 * tiles (K ℓ) 256 * (9 / 2^26 * bulk ℓ program I J)

/-- **Every element that fits is within the allowed error**, in a run that ends. -/
theorem within (W : Whole T) (done : ∀ t, (runs t).length = (tape t (wins t)).length) (V : Values ℓ program) (last : LastValues T) :
    Within ℓ program G := by
  intro i hi j hj fits
  have C := computed W
  have ad := C.admitted
  obtain ⟨s,f,a,w,u,x,y,t,n,q,O⟩ := origin W done hi hj
  obtain ⟨_,rvf,fpf,rf⟩ := O.loaded
  obtain ⟨before,rva,bytes⟩ := O.factor
  -- the sum
  obtain ⟨z,part,fin,big,err⟩ := last O.last _ (Nat.mod_lt i (by decide : 0 < 128)) _ (Nat.mod_lt j (by decide : 0 < 256))
    (by rw [O.row,Nat.div_add_mod]; exact hi) (by rw [O.col,Nat.div_add_mod]; exact hj)
  rw [O.row,O.col,Nat.div_add_mod,Nat.div_add_mod] at big err
  have wide := cell_wide v (l := .cell (2 * pair t + q) (i % 128) (208 * (n % 2) + j % 256)) ⟨_,_,_,rfl⟩
  have rd := (ad.wf.rf_wf _ _ _ rf).2.1
  have small := ad.rv_num_lt rd rvf
  rw [fpf] at small
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,wide] at small
  obtain rfl : x = z := by
    rcases ad.wf.rv_wf f rd with ⟨bad,-⟩ | ⟨-,parts⟩
    · rw [rvf] at bad; cases bad
    have := (parts w _ rf).2 0 _ z (by rw [fpf]; rfl) (O.last.cells W (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))) (by rw [wide]; exact part)
    rw [wide,rvf] at this
    have : x % 2^32 = z := by simpa [Val.part,Lachesis.bits] using this
    rwa [Nat.mod_eq_of_lt (by simpa using small)] at this
  -- alpha
  have same : f32.ex false y = f32.ex false (alphaWord ℓ program) := by
    rw [← Lachesis.Float.f32_ex_mod]
    refine congrArg _ ((four_bytes (f := fun b => byte ℓ program (ℓ.allocLoc 1 (alpha ℓ + b))) fun b hb => ?_).trans ?_)
    · obtain ⟨l,g,at_,here,init,ing,rfa⟩ := bytes b hb
      obtain ⟨l',at',⟨⟨_,_,heap⟩,m,lt,value⟩⟩ := C.alpha b hb
      obtain rfl := Option.some.inj (at_.symm.trans at')
      obtain ⟨fpg,wvg⟩ := C.start g l init ing
      rw [← rva]
      refine (read_byte ad (by rw [rva]; rfl) here rfa).2 _ (by rw [heap,C.heap]; rfl) ⟨0,by rw [fpg]; rfl,?_⟩
      rw [wvg,value,at_,byte,Option.map_some,value]
      simpa [Val.part,Lachesis.bits] using lt
    · simp only [alphaWord,Finset.sum_range_succ,Finset.sum_range_zero]; ring
  have va : val f32 y = α ℓ program := by change val f32 y = val f32 _; unfold val; rw [same]
  -- the scaled number
  have pos : 0 ≤ bulk ℓ program i j := (abs_nonneg _).trans big
  obtain ⟨finite,close⟩ := scaled O.scaled fin (by rw [same]; exact V.alpha) (by
    rw [abs_mul,va]; exact (mul_le_mul_of_nonneg_left big (abs_nonneg _)).trans fits)
  have total := combined pos (Nat.cast_nonneg (tiles (K ℓ) 256)) err close
  rw [va] at total
  -- its two bytes
  have final (b : Nat) (hb : b < 2) : ∃ l, ℓ.allocLoc 1 (tensor ℓ program 10 + 2 * (N ℓ * i + j) + b) = some l ∧ (G.space l).bits = 8 ∧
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
  refine ⟨[l₀,l₁],Lachesis.bits u (16*(j%2)) 16,?_,ends_word ad (show _ < 256 ^ 2 from (Nat.mod_lt _ (by positivity)).trans_eq (by norm_num)) ?_,finite,total⟩
  · simp only [bytesAt,show List.range 2 = [0,1] from rfl,List.mapM_cons,List.mapM_nil,loc₀,loc₁,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  · rintro (_ | _ | b) l e
    · cases e; exact last₀
    · cases e; exact last₁
    · cases e

end Lachesis.Fp4.Numeric
