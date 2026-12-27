import Kernels.GatedDelta.NumCrewTensor
import Kernels.GatedDelta.ApartInverse
import Kernels.GatedDelta.NumTensor

/-! # The state's threads and shared memory: gates, values and outputs -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {c : Fin k.nctas} {i n : Nat} {M : Nat → Nat} {F : Nat → Nat → Nat}

/-- The bytes `w` from the offset `o` of a block's shared memory. -/
def bytes (c : Fin k.nctas) (w o : Nat) : List Loc := (List.range w).map fun y => sm c (o + y)

theorem bytes_add {w w' o : Nat} : bytes c (w+w') o = bytes c w o ++ bytes c w' (o+w) := by
  unfold bytes
  rw [List.range_add,List.map_append,List.map_map]
  congr 1
  exact List.map_congr_left fun y _ => by simp [Nat.add_assoc]

theorem span_append {A B : List Loc} : span H (A ++ B) = span H A + span H B := by unfold span; simp

theorem bits_mod {v b K : Nat} : ∀ {i : Nat}, b*i + b ≤ K → bits (v % 2^K) (b*i) b = bits v (b*i) b := by
  intro i h
  unfold bits
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  by_cases hj : j < b
  · simp [hj,show j + b*i < K by omega]
  · simp [hj]

/-- What is kept in two places side by side is one number. -/
theorem Scene.Kept.append {A B : List Loc} {T v w b : Nat} (K : σ.Kept A T v) (K' : σ.Kept B T w) (hA : ∀ l ∈ A, (H.X.space l).bits = b) (hB : ∀ l ∈ B, (H.X.space l).bits = b) : σ.Kept (A ++ B) T (v + 2^span H A * w) := by
  have sA := span_eq hA
  refine ⟨?_,fun i l hi => ?_⟩
  · rw [span_append,pow_add]
    calc v + 2^span H A * w < 2^span H A + 2^span H A * w := by have := K.1; omega
      _ = 2^span H A * (w+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ K'.1
  · by_cases h : i < A.length
    · rw [List.getElem?_append_left h] at hi
      have := K.2 i l hi
      have hl := hA l (List.mem_of_getElem? hi)
      rw [hl] at this ⊢
      rwa [← bits_mod (K := span H A) (by rw [sA]; have := Nat.mul_le_mul_left b h; rw [Nat.mul_succ] at this; exact this),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt K.1]
    · rw [List.getElem?_append_right (by omega)] at hi
      have := K'.2 _ l hi
      have hl := hB l (List.mem_of_getElem? hi)
      rw [hl] at this ⊢
      have e : bits (v + 2^span H A * w) (b*i) b = bits w (b*(i-A.length)) b := by
        unfold bits
        rw [show b*i = span H A + b*(i-A.length) by rw [sA,← Nat.mul_add]; congr 1; omega,pow_add,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt K.1,Nat.zero_add]
      rwa [e]

theorem bytes_bits {w o : Nat} : ∀ l ∈ bytes c w o, (H.X.space l).bits = 8 := by
  intro l hl
  obtain ⟨y,-,rfl⟩ := List.mem_map.mp hl
  have h := Scene.space_sm H c.val (o+y)
  rw [h.1]; rfl
theorem bytes_span {w o : Nat} : span H (bytes c w o) = 8*w := Scene.span_sm

theorem lies_bytes {z : Zone} {N w o : Nat} (h : z.tensor = false) (h0 : z.start N ≤ o) (h1 : o + w ≤ z.start N + z.size) : Lies z c N ((0,32),0,z.size) (bytes c w o) := by
  intro l hl
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hl
  rw [List.mem_range] at hy
  exact ⟨0,o + y - z.start N,by unfold Zone.loc; rw [h]; simp only [Bool.false_eq_true,ite_false]; congr 1; omega,by unfold Within; dsimp only; omega,by omega,by omega⟩

namespace State

theorem Crew.own_load (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) (flow : σ.Flow) {p pc wd o : Nat} (hp : p < 128) {ds : List Nat} (h : Code.op pc (.ld wd o ds) ∈ chunk p i n) (hw0 : 0 < wd)
    (w : Nat × Nat) (hw : w ∈ windows) (l : w.1 ≤ pc ∧ pc ≤ w.2) {z : Zone} (ht : z.tensor = false)
    (ok : (spots .state z none ((0,32),0,z.size) w.1 w.2 0 5000 10000 && quiet z ((0,32),0,z.size) 5000 10000) = true) (nd : ds.Nodup) {j v : Nat} (hj : j < ds.length) (h0 : z.start n ≤ o + j*wd) (h1 : o + j*wd + wd ≤ z.start n + z.size)
    (K : σ.Kept (bytes c wd (o+j*wd)) (10000*n+5000) v) : F p (ds.getD j 0) = v := by
  obtain ⟨t,a,x,hc,ht',D,W,-⟩ := C.act hp h w hw l.1 l.2
  simp only [Bool.and_eq_true] at ok
  subst hc
  exact (D.ld nd hw0 hj).kept hσ flow W (role_of ht' hp) (j := 0) ok.1 (lies_bytes ht h0 h1) ok.2 le_rfl K

theorem pair_num {a b h : Nat} (ha : a < 2^32) (hb : b < 2^32) (hh : h < 2) : bits (a + 2^32*b) (32*h) 32 = if h = 0 then a else b := by
  obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
  · unfold bits; simp only [ite_true]; omega
  · unfold bits; simp only [Nat.one_ne_zero,ite_false]; omega

set_option maxRecDepth 100000

/-- **The gates' products and sums**, as the chunk's threads load them. -/
theorem Crew.gates (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) (flow : σ.Flow) {L G : Nat → Nat} (hL : ∀ j < 64, σ.Kept (bytes c 4 (Inverse.gate n j)) (10000*n+5000) (L j)) (hG : ∀ j < 64, σ.Kept (bytes c 4 (prod n j)) (10000*n+5000) (G j)) {p : Nat} (hp : p < 128) :
    F p 2646 = G 63 ∧ F p 3333 = L 63 ∧ (∀ g < 8, ∀ h < 2, bits (F p (3325+g)) (32*h) 32 = G (8*g+2*(p%4)+h)) ∧ ∀ g < 8, ∀ h < 2, F p (logReg g h) = L (8*g+2*(p%4)+h) := by
  have zone {z : Zone} {o j : Nat} (hz : z.base = o ∧ z.size = 256 ∧ z.depth = 5) (hj : j < 64) : z.start n = o + 256*(n%5) ∧ z.size = 256 ∧ 4*j+4 ≤ 256 := ⟨by unfold Zone.start; rw [hz.1,hz.2.1,hz.2.2],hz.2.1,by omega⟩
  have okG : (spots .state .prod none ((0,32),0,Zone.prod.size) 2447 2936 0 5000 10000 && quiet .prod ((0,32),0,Zone.prod.size) 5000 10000) = true := by decide +kernel
  have okL : (spots .state .gate none ((0,32),0,Zone.gate.size) 2447 2936 0 5000 10000 && quiet .gate ((0,32),0,Zone.gate.size) 5000 10000) = true := by decide +kernel
  have m4 := Nat.mod_lt p (show 0 < 4 by decide)
  refine ⟨?_,?_,fun g hg h hh => ?_,fun g hg h hh => ?_⟩
  · have mem : Code.op 2455 (.ld 4 (prod n 63) [2646]) ∈ chunk p i n := of_part (.inl (Code.at_mem rfl))
    obtain ⟨a1,a2,a3⟩ := zone (z := .prod) (o := 223488) (j := 63) ⟨rfl,rfl,rfl⟩ (by decide)
    exact C.own_load hσ flow hp mem (by decide) (2447,2936) (by decide) (by decide) rfl okG (by decide) (j := 0) (by decide) (by rw [a1]; unfold prod; omega) (by rw [a1,a2]; unfold prod; omega) (hG 63 (by decide))
  · have mem : Code.op 2872 (.ld 4 (Inverse.gate n 63) [3333]) ∈ chunk p i n := of_part (.inr (.inr (.inl (Code.at_mem rfl))))
    obtain ⟨a1,a2,a3⟩ := zone (z := .gate) (o := 222208) (j := 63) ⟨rfl,rfl,rfl⟩ (by decide)
    exact C.own_load hσ flow hp mem (by decide) (2447,2936) (by decide) (by decide) rfl okL (by decide) (j := 0) (by decide) (by rw [a1]; unfold Inverse.gate; omega) (by rw [a1,a2]; unfold Inverse.gate; omega) (hL 63 (by decide))
  · have mem : Code.op (2864+g) (.ld 8 (prod n (8*g + 2*(p%4))) [3325+g]) ∈ chunk p i n := of_part (.inr (.inr (.inl (by interval_cases g <;> exact Code.at_mem rfl))))
    obtain ⟨a1,a2,a3⟩ := zone (z := .prod) (o := 223488) (j := 8*g+2*(p%4)+1) ⟨rfl,rfl,rfl⟩ (by omega)
    have K1 := hG (8*g+2*(p%4)) (by omega)
    have K2 := hG (8*g+2*(p%4)+1) (by omega)
    have K := K1.append K2 bytes_bits bytes_bits
    rw [show prod n (8*g+2*(p%4)+1) = prod n (8*g+2*(p%4)) + 4 by unfold prod; omega,← bytes_add,bytes_span] at K
    have := C.own_load hσ flow hp mem (by decide) (2447,2936) (by decide) (by constructor <;> dsimp only <;> omega) rfl okG (by simp) (j := 0) (by simp) (by rw [a1]; unfold prod; omega) (by rw [a1,a2]; unfold prod; omega) K
    rw [show F p (3325+g) = _ from this]
    have l1 := K1.1; have l2 := K2.1
    rw [bytes_span] at l1 l2
    rw [pair_num l1 l2 hh]
    split
    · next e => rw [e]; rfl
    · next e => rw [show h = 1 by omega]
  · have mem : Code.op (if g = 0 then 2873 else 2874+8*g) (.ld 4 (Inverse.gate n (8*g + 2*(p%4))) [logReg g 0,logReg g 1]) ∈ chunk p i n := of_part (.inr (.inr (.inl (by interval_cases g <;> exact Code.at_mem rfl))))
    obtain ⟨a1,a2,a3⟩ := zone (z := .gate) (o := 222208) (j := 8*g+2*(p%4)+1) ⟨rfl,rfl,rfl⟩ (by omega)
    have := C.own_load hσ flow hp mem (by decide) (2447,2936) (by decide) (by constructor <;> dsimp only <;> split <;> omega) rfl okL (by interval_cases g <;> decide) (j := h) (by simpa using hh) (by rw [a1]; unfold Inverse.gate; omega) (by rw [a1,a2]; unfold Inverse.gate; omega)
      (v := L (8*g+2*(p%4)+h)) (by have := hL (8*g+2*(p%4)+h) (by omega); rwa [show Inverse.gate n (8*g+2*(p%4)+h) = Inverse.gate n (8*g+2*(p%4)) + h*4 by unfold Inverse.gate; omega] at this)
    obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
    · exact this
    · exact this

/-! ## The values and the outputs -/

theorem cell_step {i j x : Nat} (hj : j % 8 = 0) (hx : x < 8) : Inverse.cell 0 i j + 2*x = Inverse.cell 0 i (j+x) := by
  have e : ∀ y < 64, ∀ x < 8, ((16*y) ^^^ ((16*y/8) &&& 112)) + 2*x = (16*y+2*x) ^^^ (((16*y+2*x)/8) &&& 112) := by decide +kernel
  unfold Inverse.cell
  dsimp only
  rw [Inverse.swizzle,Inverse.swizzle (a := 0 + 2*(64*i+(j+x)))]
  have := e ((0 + 2*(64*i+j))%1024/16) (by omega) x hx
  rw [show 16*((0 + 2*(64*i+j))%1024/16) = (0 + 2*(64*i+j))%1024 by omega,show (0 + 2*(64*i+j))%1024 + 2*x = (0 + 2*(64*i+(j+x)))%1024 by omega] at this
  rw [← this]; omega

/-- The threads of a warp name the rows of the values and the outputs so that each has its tokens, by number and coordinate. -/
theorem half_at {base p s x m h : Nat} {l : Fin 32} (hb : base % 1024 = 0) (hp : p < 128) (hl : l.val = p%32) (hs : s < 2) (hx : x < 4) (hm : m < 4) (hh : h < 2) :
    Scene.half c (fun q => Inverse.cell base (row (32*(p/32)+q) + 16*x) (col (32*(p/32)+q) + 16*s)) l true m h = bytes c 2 (base + entry (token p (2*(4*x+m)+h)) (coord p s (2*(4*x+m)+h))) := by
  unfold Scene.half bytes
  have e : (matrixCoord l 2 true m h) = (8*m + (2*(p%4)+h),2*(p%32/4)) := by
    unfold matrixCoord
    simp only [ite_true,hl,show h/2 = 0 by omega]
    congr 1 <;> omega
  rw [e]
  refine List.map_congr_left fun b _ => ?_
  congr 2
  dsimp only
  have h1 : row (32*(p/32)+(8*m+(2*(p%4)+h))) = 64*(p/64) + 8*(m/2) + (2*(p%4)+h) := by unfold row; omega
  have h2 : col (32*(p/32)+(8*m+(2*(p%4)+h))) = 8*(m%2) + 32*(p/32%2) := by unfold col; omega
  rw [h1,h2,Inverse.cell_add hb,Nat.add_assoc base,cell_step (by omega) (by omega)]
  unfold entry
  have t1 : token p (2*(4*x+m)+h) = 8*(m/2) + (2*(p%4)+h) + 16*x := by unfold token; omega
  have t2 : coord p s (2*(4*x+m)+h) = 64*(p/64) + (8*(m%2) + 32*(p/32%2) + 16*s + p%32/4) := by unfold coord; omega
  rw [t1,t2]
  have lt : 8*(m%2) + 32*(p/32%2) + 16*s + p%32/4 < 64 := by omega
  rw [show (64*(p/64) + (8*(m%2) + 32*(p/32%2) + 16*s + p%32/4))/64 = p/64 by omega,show (64*(p/64) + (8*(m%2) + 32*(p/32%2) + 16*s + p%32/4))%64 = 8*(m%2) + 32*(p/32%2) + 16*s + p%32/4 by omega]
  have r : ∀ a b, Inverse.cell 0 (64*(p/64) + a) b = 8192*(p/64) + Inverse.cell 0 a b := fun a b => by
    rw [← Inverse.cell_add (m := 8192*(p/64)) (by omega)]
    unfold Inverse.cell
    dsimp only
    rw [show 0 + 2*(64*(64*(p/64)+a)+b) = 8192*(p/64) + 2*(64*a+b) by omega]
  rw [show 64*(p/64) + 8*(m/2) + (2*(p%4)+h) + 16*x = 64*(p/64) + (8*(m/2) + (2*(p%4)+h) + 16*x) by omega,r]

theorem entry_lt {i e : Nat} (hi : i < 64) (he : e < 128) : entry i e + 2 ≤ 16384 := by
  have h : ∀ i < 64, ∀ j < 64, Inverse.cell 0 i j + 2 ≤ 8192 := by decide +kernel
  have := h i hi (e%64) (by omega)
  unfold entry; omega

/-- **What is done at a line, and what the warp's lanes name there.** -/
theorem Crew.meets (C : Crew σ c i n M F) {p pc : Nat} (hp : p < 128) {o : Nat → Op} (h : ∀ p < 128, Code.op pc (o p) ∈ chunk p i n) (w : Nat × Nat) (hw : w ∈ windows)
    (l₀ : w.1 ≤ pc) (l₁ : pc ≤ w.2) {arg : Nat → Nat} (ho : ∀ p < 128, (o p).offers (F p) = some (arg p)) (same : ahead_ pc (marks true) = ahead_ pc (marks false)) :
    ∃ (t : Thread k) (a : Nat) (x : Tree.Item), t.1 = c ∧ t.2.val = 128+p ∧ σ.Does t a pc (o p) (F p) x ∧ σ.During t a n w.1 w.2 ∧ ∀ q o', x.told.ins q = some o' → o'.arg = arg (32*(p/32)+q) := by
  have tot : ∀ b b', ahead_ pc (marks b) = ahead_ pc (marks b') := fun b b' => match b, b' with | true, true => rfl | true, false => same | false, true => same.symm | false, false => rfl
  obtain ⟨t,a,x,hc,ht,D,W,m⟩ := C.act hp (h p hp) w hw l₀ l₁
  refine ⟨t,a,x,hc,ht,D,W,fun q o' hq => ?_⟩
  have hp' : 32*(p/32)+q < 128 := by omega
  obtain ⟨t',a',x',hc',ht',D',W',m'⟩ := C.act hp' (h _ hp') w hw l₀ l₁
  have := D.hears D' (hc'.trans hc.symm) (by unfold wp; omega) (by
    rw [m,m',show (32*(p/32)+q.val)/32 = p/32 by omega]
    exact congrArg _ (tot _ _)) (ho p hp) (ho _ hp')
  rw [show (⟨ln t',Nat.mod_lt _ (by decide)⟩ : Fin 32) = q from Fin.ext (by change ln t' = q; unfold ln; omega),hq] at this
  cases this; rfl

theorem spot_fit {base a b : Nat} (hb : base % 1024 = 0) (h : base + 16384 ≤ 226048) : ∀ q < 128, a < 4 → b < 2 → Inverse.cell base (row q + 16*a) (col q + 16*b) % 16 = 0 ∧ Inverse.cell base (row q + 16*a) (col q + 16*b) + 16 ≤ smBytes := by
  intro q hq ha hb'
  have e : ∀ q < 128, ∀ a < 4, ∀ b < 2, Inverse.cell 0 (row q + 16*a) (col q + 16*b) % 16 = 0 ∧ Inverse.cell 0 (row q + 16*a) (col q + 16*b) + 16 ≤ 16384 := by decide +kernel
  have := e q hq a ha b hb'
  have : 226048 ≤ smBytes := by decide
  rw [Inverse.cell_add hb]; omega

theorem value_start : Zone.value.start n = value n ∧ value n % 1024 = 0 ∧ value n + 16384 ≤ 226048 := by
  refine ⟨rfl,?_,?_⟩ <;> unfold value <;> omega
theorem output_start : Zone.output.start n = output n ∧ output n % 1024 = 0 ∧ output n + 16384 ≤ 226048 := by
  refine ⟨rfl,?_,?_⟩ <;> unfold output <;> omega

theorem Crew.values (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) (flow : σ.Flow) {V : Mat} (hV : ∀ i < 64, ∀ e < 128, σ.Kept (bytes c 2 (value n + entry i e)) (10000*n+5000) (V i e)) {p s x m h : Nat} (hp : p < 128) (hs : s < 2) (hx : x < 4) (hm : m < 4) (hh : h < 2) :
    bits (F p (valueReg s (4*x+m))) (16*h) 16 = V (token p (2*(4*x+m)+h)) (coord p s (2*(4*x+m)+h)) := by
  have mem : ∀ p < 128, Code.op (2948+x+6*s) (.ldm true (Inverse.cell (value n) (row p + 16*x) (col p + 16*s)) ((List.range 4).map fun m => valueReg s (4*x+m))) ∈ chunk p i n := fun p _ =>
    of_part (.inr (.inr (.inr (.inl (by interval_cases s <;> interval_cases x <;> exact Code.at_mem rfl)))))
  obtain ⟨z1,z2,z3⟩ := value_start (n := n)
  have ok : (spots .state .value none ((0,32),0,Zone.value.size) 2940 2959 0 5000 10000 && quiet .value ((0,32),0,Zone.value.size) 5000 10000) = true := by decide +kernel
  rw [Bool.and_eq_true] at ok
  obtain ⟨t,a,y,hc,ht,D,W,hear⟩ := C.meets hp mem (2940,2959) (by decide) (by dsimp only; omega) (by dsimp only; omega) (fun _ _ => rfl) (by interval_cases s <;> interval_cases x <;> decide +kernel)
  subst hc
  have fit := fun q (hq : q < 32) => spot_fit z2 z3 (32*(p/32)+q) (by omega) hx hs
  have at_ := half_at (c := t.1) (l := ⟨ln t,Nat.mod_lt _ (by decide)⟩) z2 hp (by change ln t = _; unfold ln; omega) hs hx hm hh
  have T := D.ldm (by interval_cases s <;> interval_cases x <;> decide +kernel) fit (fun q o hq => hear q o hq) (i := m) (h := h) (by simpa using hm) hh
  rw [at_] at T
  have lt := entry_lt (i := token p (2*(4*x+m)+h)) (e := coord p s (2*(4*x+m)+h)) (token_lt (by omega)) (coord_lt hp hs)
  have := T.kept hσ flow W (role_of ht hp) (j := 0) ok.1 (lies_bytes rfl (by change value n ≤ _; omega) (by change _ ≤ value n + 16384; omega)) ok.2 le_rfl
    (hV _ (token_lt (by omega)) _ (coord_lt hp hs))
  rwa [show ((List.range 4).map fun m => valueReg s (4*x+m)).getD m 0 = valueReg s (4*x+m) by simp [List.getD_eq_getElem?_getD,hm]] at this

end State
end Lachesis.GatedDelta
