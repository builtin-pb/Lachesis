import Proofs.AdamW.Output.Approx
import Proofs.Kit.Value.Round.Flush

/-!
# FTZ and ordinary nearest rounding

For a normal exact result the model uses the same rounding grid in
both forms. Below the least normal magnitude, both words have magnitude
at most the least normal. This also covers their different grids at
the normal boundary (S:11208–11213).
-/

namespace Lachesis.Adam

open Lachesis.Float

set_option maxRecDepth 2048

private theorem sig_top (s : Bool) {n : Nat} {q L : ℤ} {j : Nat}
    (h : (n:ℝ)*2^q < 2^(L+(j:ℤ)-23)) : Mode.rn.rint s n 1 (q-L+23) ≤ 2^j := by
  unfold Mode.rint
  refine le_trans (Nat.add_le_add_left (Bool.toNat_le _) _) ?_
  apply Nat.div_lt_of_lt_mul
  let k := q-L+23
  apply Nat.cast_lt (α := ℝ).mp
  simp only [one_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← zpow_natCast]
  have hh := mul_lt_mul_of_pos_right h (by positivity : (0:ℝ) < 2^((k.toNat:ℤ)-q))
  rw [mul_assoc,← zpow_add₀ two_ne_zero,← zpow_add₀ two_ne_zero,
    show q+((k.toNat:ℤ)-q) = k.toNat by ring,
    show L+(j:ℤ)-23+((k.toNat:ℤ)-q) = j+((-k).toNat:ℤ) by unfold k; omega,
    zpow_add₀ two_ne_zero] at hh
  rwa [mul_comm (2 ^ (j : ℤ) : ℝ)] at hh

private theorem mag_ftz (s : Bool) {n : Nat} {q : ℤ} (hn : n ≠ 0) :
    f32.mag .rn s true n 1 q = f32.mag .rn s false n 1 q ∨
    f32.mag .rn s true n 1 q ≤ 2^23 ∧ f32.mag .rn s false n 1 q ≤ 2^23 := by
  have hlo : 2^n.log2 ≤ n := Nat.log2_self_le hn
  have hhi : n < 2^(n.log2+1) := Nat.lt_log2_self
  let L : ℤ := n.log2 + q
  have hval : (n:ℝ) * 2^q < 2^(L+1) := by
    have hh := mul_lt_mul_of_pos_right (show (n:ℝ) < 2^(n.log2+1) by exact_mod_cast hhi)
      (by positivity : (0:ℝ) < 2^q)
    rw [← zpow_natCast,← zpow_add₀ two_ne_zero] at hh
    exact hh.trans_eq (by congr 1; dsimp only [L]; push_cast; ring)
  have nl (a : ℤ) : a + (f32.exponentBias : ℤ) - 1 = a+126 := by
    change a+127-1 = a+126
    omega
  have mag (ftz : Bool) : f32.mag .rn s ftz n 1 q =
      let M := if ftz then L else max L (-126)
      let v : ℤ := (M+126) * 2^23 + Mode.rn.rint s n 1 (q-M+23)
      if ftz && decide (v < 2^23) then 0 else v.toNat := by
    simp only [Fmt.mag,show Nat.log2 1 = 0 from rfl,Nat.cast_zero,sub_zero,pow_zero,
      mul_one,one_mul,ite_eq_right hlo.not_gt,nl,show f32.fracWidth = 23 from rfl]
    rfl
  rw [mag true,mag false]
  dsimp only
  simp only [↓reduceIte,Bool.true_and,Bool.false_and,Bool.false_eq_true,decide_eq_true_eq]
  by_cases hl : -126 ≤ L
  · left
    rw [max_eq_left hl]
    have hsig : 2^23 ≤ Mode.rn.rint s n 1 (q-L+23) := by
      unfold Mode.rint
      refine le_trans ?_ (Nat.le_add_right _ _)
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      rw [one_mul,← pow_add,show (23:Nat) + (-(q-L+23)).toNat = n.log2 + (q-L+23).toNat by unfold L; omega,
        pow_add]
      exact Nat.mul_le_mul_right _ hlo
    rw [ite_eq_right (show ¬ (L+126)*2^23 + (Mode.rn.rint s n 1 (q-L+23):ℤ) < 2^23 by omega)]
  · right
    rw [max_eq_right (by omega : L ≤ -126)]
    have ht := sig_top s (j := 24) (show (n:ℝ)*2^q < 2^(L+(24:ℤ)-23) by rw [show L+24-23 = L+1 by ring]; exact hval)
    have hb := sig_top s (j := 23) (q := q) (L := -126) (hval.trans_le
      (zpow_le_zpow_right₀ (by norm_num) (by omega : L+1 ≤ -126 + (23:ℤ) - 23)))
    constructor
    · split <;> omega
    · omega

/-- Compare the two model roundings of a finite dyadic. -/
private theorem ftz_round (s : Bool) (n : Nat) (q : ℤ) {p : Nat}
    (hp : f32.round .rn false false (.num s n 1 q) = some p)
    (hf : (f32.ex false p).fin = true) :
    ∃ w, f32.round .rn true false (.num s n 1 q) = some w ∧
      (f32.ex false w).fin = true ∧ |real32 w - real32 p| ≤ 1/2^125 := by
  have triv (h : f32.round .rn true false (.num s n 1 q) = some p) :
      ∃ w, f32.round .rn true false (.num s n 1 q) = some w ∧
        (f32.ex false w).fin = true ∧ |real32 w - real32 p| ≤ 1/2^125 :=
    ⟨p,h,hf,by rw [sub_self,abs_zero]; positivity⟩
  by_cases hn : n = 0
  · apply triv
    simpa only [Fmt.round,hn,↓reduceIte] using hp
  rcases mag_ftz s (q := q) hn with he | ⟨ht,hb⟩
  · apply triv
    simpa only [Fmt.round,hn,↓reduceIte,he] using hp
  let w := f32.sign s + f32.mag .rn s true n 1 q
  have hw : f32.round .rn true false (.num s n 1 q) = some w := by
    simp only [Fmt.round,hn,↓reduceIte,w,show f32.low = 0 from rfl,pow_zero,mul_one,Option.map_id']
    rw [ite_eq_left (ht.trans (by decide : 2^23 ≤ f32.maxFin))]
  have hp' : p = f32.sign s + f32.mag .rn s false n 1 q := by
    simpa only [Fmt.round,hn,↓reduceIte,ite_eq_left (hb.trans (by decide : 2^23 ≤ f32.maxFin)),
      show f32.low = 0 from rfl,pow_zero,mul_one,Option.map_id',Option.some.injEq] using hp.symm
  have tiny (a : Nat) (ha : a ≤ 2^23) :
      (f32.ex false (f32.sign s + a)).fin = true ∧ |real32 (f32.sign s + a)| ≤ 1/2^126 := by
    have hm : (f32.sign s + a) % 2^31 = a := by
      cases s <;> simp [Fmt.sign,show f32.signMaskNat = 2^31 from rfl] <;> omega
    obtain ⟨_,_,_,he⟩ := f32_raw hm (by omega : a < 255*2^23)
    refine ⟨by rw [he]; rfl,?_⟩
    rw [real32,he,num_abs,show max (a/2^23) 1 = 1 by omega]
    have hs : (if a/2^23 = 0 then 0 else 2^23) + a%2^23 = a := by
      split <;> omega
    rw [hs]
    norm_num
    have hr : (a:ℝ) ≤ 2^23 := by exact_mod_cast ha
    linarith
  obtain ⟨hwf,hwt⟩ := tiny _ ht
  have hpt := (tiny _ hb).2
  rw [← hp'] at hpt
  exact ⟨w,hw,hwf,(abs_sub _ _).trans (by linarith only [hwt,hpt])⟩

/-- A finite input is changed by at most one least-normal magnitude. -/
theorem ftz_input_error {w : Nat} (hf : (f32.ex false w).fin = true) :
    (f32.ex true w).fin = true ∧ |ftz32 w - real32 w| ≤ 1/2^126 := by
  simpa only [real32, ftz32, (f32_flush hf).1] using f32_flush_error hf

private theorem ftzDyadic {w : Nat} (h : (f32.ex false w).fin = true) :
    ∃ s n q, f32.ex true w = .num s n 1 q := by
  obtain ⟨u,hu⟩ := Fmt.decode_fin h
  rw [Fmt.ex,hu]
  exact ⟨_,_,_,rfl⟩

private theorem rn_error {o : Arith} {xs : List Nat} {w : Nat} {y : ℝ}
    (h : (AluOp.flt o f32 1 .rn true false).gives xs w)
    (hdy : ∃ s n q, o.eval .rn (xs.map (f32.ex true)) = .num s n 1 q)
    (hex : ∀ p, (AluOp.flt o f32 1 .rn false false).gives (xs.map (f32.flush true)) p →
      (f32.ex false p).fin = true ∧ |real32 p - y| ≤ max (|y| / 2^24) (1/2^150))
    (hf : ∀ x ∈ xs, (f32.ex false x).fin = true) :
    (f32.ex false w).fin = true ∧ |real32 w - y| ≤ |y|/2^24 + 1/2^124 := by
  obtain ⟨s,n,q,he⟩ := hdy
  have hmap : (xs.map (f32.flush true)).map (f32.ex false) = xs.map (f32.ex true) := by
    rw [List.map_map]
    exact List.map_congr_left fun x hx => (f32_flush (hf x hx)).1
  obtain ⟨p,hp⟩ : ∃ p, f32.round .rn false false (.num s n 1 q) = some p := by
    simp only [Fmt.round]
    split
    · exact ⟨_,rfl⟩
    · split
      · exact ⟨_,rfl⟩
      · cases s <;> exact ⟨_,rfl⟩
  have hget (ftz : Bool) {ys : List Nat} {z : Nat}
      (hh : o.eval .rn (ys.map (f32.ex ftz)) = .num s n 1 q)
      (hr : f32.round .rn ftz false (.num s n 1 q) = some z) :
      (AluOp.flt o f32 1 .rn ftz false).gives ys z = true :=
    (AluOp.gives_flt_some (by simpa only [Bool.false_eq_true,↓reduceIte,hh] using hr)).mpr rfl
  obtain ⟨hpf,hpe⟩ := hex p (hget false (hmap ▸ he) hp)
  obtain ⟨z,hz,hzf,hze⟩ := ftz_round s n q hp hpf
  have hw : w = z := (AluOp.gives_flt_some (by simpa only [Bool.false_eq_true,↓reduceIte,he] using hz)).mp h
  rw [hw]
  refine ⟨hzf,(abs_sub_le _ (real32 p) _).trans ?_⟩
  have hh := hpe.trans (max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity)))
  linarith only [hh,hze]

variable {x y z w : Nat}

theorem add_ftz (h : (AluOp.flt .add f32 1 .rn true false).gives [x,y] w)
    (hx : (f32.ex false x).fin = true) (hy : (f32.ex false y).fin = true)
    (hm : |ftz32 x + ftz32 y| ≤ 2^120) :
    (f32.ex false w).fin = true ∧ |real32 w - (ftz32 x + ftz32 y)| ≤
      |ftz32 x + ftz32 y|/2^24 + 1/2^124 := by
  refine rn_error h ?_ (fun p hp => ?_) (by simpa using And.intro hx hy)
  · obtain ⟨_,_,_,hx'⟩ := ftzDyadic hx
    obtain ⟨_,_,_,hy'⟩ := ftzDyadic hy
    rw [List.map_cons,List.map_cons,List.map_nil,hx',hy',Arith.eval]
    exact ⟨_,_,_,rfl⟩
  · obtain ⟨hf,he,-⟩ := f32_add hp (f32_flush_error hx).1 (f32_flush_error hy).1
      (by simpa only [(f32_flush hx).1,(f32_flush hy).1,ftz32] using hm)
    exact ⟨hf,by simpa only [real32,ftz32,(f32_flush hx).1,(f32_flush hy).1] using he⟩

theorem sub_ftz (h : (AluOp.flt .sub f32 1 .rn true false).gives [x,y] w)
    (hx : (f32.ex false x).fin = true) (hy : (f32.ex false y).fin = true)
    (hm : |ftz32 x - ftz32 y| ≤ 2^120) :
    (f32.ex false w).fin = true ∧ |real32 w - (ftz32 x - ftz32 y)| ≤
      |ftz32 x - ftz32 y|/2^24 + 1/2^124 := by
  refine rn_error h ?_ (fun p hp => ?_) (by simpa using And.intro hx hy)
  · obtain ⟨_,_,_,hx'⟩ := ftzDyadic hx
    obtain ⟨_,_,_,hy'⟩ := ftzDyadic hy
    rw [List.map_cons,List.map_cons,List.map_nil,hx',hy',Arith.eval]
    exact ⟨_,_,_,rfl⟩
  · obtain ⟨hf,he⟩ := f32_sub hp (f32_flush_error hx).1 (f32_flush_error hy).1
      (by simpa only [(f32_flush hx).1,(f32_flush hy).1,ftz32] using hm)
    exact ⟨hf,by simpa only [real32,ftz32,(f32_flush hx).1,(f32_flush hy).1] using he⟩

theorem mul_ftz (h : (AluOp.flt .mul f32 1 .rn true false).gives [x,y] w)
    (hx : (f32.ex false x).fin = true) (hy : (f32.ex false y).fin = true)
    (hm : |ftz32 x * ftz32 y| ≤ 2^120) :
    (f32.ex false w).fin = true ∧ |real32 w - ftz32 x * ftz32 y| ≤
      |ftz32 x * ftz32 y|/2^24 + 1/2^124 := by
  refine rn_error h ?_ (fun p hp => ?_) (by simpa using And.intro hx hy)
  · obtain ⟨_,_,_,hx'⟩ := ftzDyadic hx
    obtain ⟨_,_,_,hy'⟩ := ftzDyadic hy
    rw [List.map_cons,List.map_cons,List.map_nil,hx',hy',Arith.eval]
    exact ⟨_,_,_,rfl⟩
  · obtain ⟨hf,he,-⟩ := f32_mul hp (f32_flush_error hx).1 (f32_flush_error hy).1
      (by simpa only [(f32_flush hx).1,(f32_flush hy).1,ftz32] using hm)
    exact ⟨hf,by simpa only [real32,ftz32,(f32_flush hx).1,(f32_flush hy).1] using he⟩

theorem fma_ftz (h : (AluOp.flt .fma f32 1 .rn true false).gives [x,y,z] w)
    (hx : (f32.ex false x).fin = true) (hy : (f32.ex false y).fin = true) (hz : (f32.ex false z).fin = true)
    (hm : |ftz32 x * ftz32 y + ftz32 z| ≤ 2^120) :
    (f32.ex false w).fin = true ∧ |real32 w - (ftz32 x * ftz32 y + ftz32 z)| ≤
      |ftz32 x * ftz32 y + ftz32 z|/2^24 + 1/2^124 := by
  refine rn_error h ?_ (fun p hp => ?_) (by simpa using And.intro hx (And.intro hy hz))
  · obtain ⟨_,_,_,hx'⟩ := ftzDyadic hx
    obtain ⟨_,_,_,hy'⟩ := ftzDyadic hy
    obtain ⟨_,_,_,hz'⟩ := ftzDyadic hz
    rw [List.map_cons,List.map_cons,List.map_cons,List.map_nil,hx',hy',hz',Arith.eval]
    exact ⟨_,_,_,rfl⟩
  · obtain ⟨hf,he⟩ := f32_fma hp (f32_flush_error hx).1 (f32_flush_error hy).1 (f32_flush_error hz).1
      (by simpa only [(f32_flush hx).1,(f32_flush hy).1,(f32_flush hz).1,ftz32] using hm)
    exact ⟨hf,by simpa only [real32,ftz32,(f32_flush hx).1,(f32_flush hy).1,(f32_flush hz).1] using he⟩

#print axioms add_ftz
#print axioms sub_ftz
#print axioms mul_ftz
#print axioms fma_ftz

end Lachesis.Adam
