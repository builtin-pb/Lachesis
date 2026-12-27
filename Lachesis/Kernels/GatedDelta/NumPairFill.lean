import Kernels.GatedDelta.NumPairCrew
import Kernels.GatedDelta.NumCrewShared
import Kernels.GatedDelta.NumWeights

/-! # What a pair's threads find in the buffers

The products of the tensor cores, the gates' sums and the βs come to the registers in the order of the thread's row and columns; the
decays are made of the sums. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
open Lachesis.Float (f32)
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {c : Fin k.nctas} {i n : Nat} {M : Nat → Nat} {F : Nat → Nat → Nat}
namespace Inverse
set_option maxRecDepth 100000

theorem Crew.steady (C : Crew σ c i n M F) {p q : Nat} (hp : p < 128) (hq : q ∈ linesOf (pair p i n)) (nb : q ∉ tangled p) : eqAt (F p) q := by
  obtain ⟨t,F₀,at_,-,-,B,-⟩ := C.2 p hp
  exact B.steady (holds p i n) q hq nb

theorem role_in {t : Thread k} {p : Nat} (ht : t.2.val = p) (hp : p < 128) : GatedDelta.role (wp t) = .inverse := by
  have : wp t = 0 ∨ wp t = 1 ∨ wp t = 2 ∨ wp t = 3 := by unfold wp; omega
  rcases this with h | h | h | h <;> rw [h] <;> rfl

/-- A load of a scalar's stage. -/
theorem Crew.word (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) (flow : σ.Flow) {p pc wd o u : Nat} (hp : p < 128) {ds : List Nat} (h : Code.op pc (.ld wd o ds) ∈ pair p i n) (hw0 : 0 < wd)
    {lo hi : Nat} (h0 : lo ∈ posts) (h1 : hi ∈ posts) (l : lo < pc ∧ pc < hi) {z : Zone} (ht : z.tensor = false)
    (ok : (spots .inverse z none ((0,32),0,z.size) (lo+1) (hi-1) u 5000 10000 && quiet z ((0,32),0,z.size) 5000 10000) = true) (nd : ds.Nodup) {j v : Nat} (hj : j < ds.length) (b0 : z.start (n+u) ≤ o + j*wd) (b1 : o + j*wd + wd ≤ z.start (n+u) + z.size)
    (K : σ.Kept (bytes c wd (o+j*wd)) (10000*(n+u)+5000) v) : F p (ds.getD j 0) = v := by
  obtain ⟨t,a,x,hc,ht',D,W,-⟩ := C.act hp h h0 h1 l.1 l.2
  simp only [Bool.and_eq_true] at ok
  subst hc
  exact (D.ld nd hw0 hj).kept hσ flow W (role_in ht' hp) (j := u) ok.1 (lies_bytes ht b0 b1) ok.2 le_rfl K

/-- A load of a chunk's products. -/
theorem Crew.dots (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) (flow : σ.Flow) {p pc half col' u : Nat} (hp : p < 128) {ds : List Nat} (h : Code.op pc (.tcLd .s16x32bx2 16 0 (256+64*u+32*half) ds) ∈ pair p i n)
    {lo hi : Nat} (h0 : lo ∈ posts) (h1 : hi ∈ posts) (l : lo < pc ∧ pc < hi) (hu : u < 2) (hh : half < 2) {ρ : Nat}
    (ok : (spots .inverse .kk (some .tcLd) ((0,32),0,64) (lo+1) (hi-1) u ρ ρ && quiet .kk ((0,32),0,64) ρ ρ && Nat.ble ρ 10000) = true) (nd : ds.Nodup) (hl : ds.length = 16) {P : Mat}
    (K : ∀ r < 64, ∀ s < 64, σ.Kept [.cell c (32*(r/16)+r%16) (256+64*u+s)] (10000*(n+u)+ρ) (P r s)) {x : Nat} (hx : x < 16) (e : col' = 16*half + x) :
    F p (ds.getD x 0) = P (row p) (column p col') ∧ P (row p) (column p col') < 2^32 := by
  subst e
  obtain ⟨t,a,y,hc,ht,D,W,-⟩ := C.act hp h h0 h1 l.1 l.2
  simp only [Bool.and_eq_true,Nat.ble_eq] at ok
  subst hc
  have r1 : row p < 64 := by unfold row; omega
  have r2 : column p (16*half+x) < 64 := by unfold column col; omega
  have even := C.1
  have cell : tcCell t .s16x32bx2 16 0 (256+64*u+32*half) x = .cell t.1 (32*(row p/16)+row p%16) (256+64*u+column p (16*half+x)) := by
    unfold tcCell tcColumn
    have h1 : wp t % 4 = p/32 := by unfold wp; omega
    have h2 : ln t = p%32 := by unfold ln; omega
    rw [h1,h2]
    simp only [TcShape.off,true_and]
    congr 1
    · unfold row; omega
    · unfold column col; split <;> omega
  have K := K _ r1 _ r2
  have lt := K.1
  rw [Scene.span_cell] at lt
  refine ⟨(D.tcLd nd (by rw [hl]; exact hx)).kept hσ flow W (role_in ht hp) (j := u) ok.1.1 ?_ ok.1.2 ok.2 (by rw [cell]; exact K),lt⟩
  rw [cell]
  have s : Zone.kk.start (n+u) = 256+64*u := by change 256+64*((n+u)%2) = _; omega
  exact lies_cell rfl (by omega) (by omega) (by rw [s]; change _ < 256+64*u+64; omega) (by unfold Within; dsimp only; omega)

/-! ## The codes -/

theorem of_gates {a : Code} {p : Nat} (h : a ∈ gates p i n) : a ∈ pair p i n := by unfold pair part1; simp only [List.mem_append]; tauto
theorem of_powers {a : Code} {p : Nat} (h : a ∈ powers p n) : a ∈ pair p i n := by unfold pair part1; simp only [List.mem_append]; tauto
theorem of_betas {a : Code} {p : Nat} (h : a ∈ betas p i n) : a ∈ pair p i n := by unfold pair part1; simp only [List.mem_append]; tauto
theorem of_scaled {a : Code} {p : Nat} (h : a ∈ scaled p i n) : a ∈ pair p i n := by unfold pair part2; simp only [List.mem_append]; tauto
theorem of_kept {a : Code} {p : Nat} (h : a ∈ kept p i n) : a ∈ pair p i n := by unfold pair; simp only [List.mem_append]; tauto
theorem of_weighed {a : Code} {p : Nat} (h : a ∈ weighed p i n) : a ∈ pair p i n := by unfold pair; simp only [List.mem_append]; tauto

/-- **The products of the keys**, in the thread's row and columns. -/
theorem Crew.kk (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) (flow : σ.Flow) {u : Nat} (hu : u < 2) {P : Mat} (K : ∀ r < 64, ∀ s < 64, σ.Kept [.cell c (32*(r/16)+r%16) (256+64*u+s)] (10000*(n+u)+100) (P r s))
    {p x : Nat} (hp : p < 128) (hx : x < 32) : bits (F p (kkReg u x)) 0 32 = P (row p) (column p x) := by
  obtain ⟨half,y,hh,hy,rfl⟩ : ∃ half y, half < 2 ∧ y < 16 ∧ x = 16*half+y := ⟨x/16,x%16,by omega,by omega,by omega⟩
  have mem : Code.op (1027+136*u+9*half) (.tcLd .s16x32bx2 16 0 (256+64*u+32*half) (List.range' (kkReg u (16*half)) 16)) ∈ pair p i n := of_scaled (by interval_cases u <;> interval_cases half <;> exact Code.at_mem rfl)
  have := C.dots hσ flow hp mem (lo := if u = 0 then 562 else 1150) (hi := if u = 0 then 1095 else 1231) (ρ := 100) (by interval_cases u <;> decide) (by interval_cases u <;> decide) (by interval_cases u <;> interval_cases half <;> decide) hu hh
    (by interval_cases u <;> decide +kernel) List.nodup_range' List.length_range' K hy rfl
  rw [show (List.range' (kkReg u (16*half)) 16).getD y 0 = kkReg u (16*half+y) by
    unfold kkReg; rw [show (16*half+y)/16 = half by omega,show 16*half/16 = half by omega]; simp [List.getD_eq_getElem?_getD,hy]; omega] at this
  rw [this.1]; unfold bits; omega

/-- **The products of the queries and the keys.** -/
theorem Crew.qk (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) (flow : σ.Flow) {u : Nat} (hu : u < 2) {P : Mat} (K : ∀ r < 64, ∀ s < 64, σ.Kept [.cell c (32*(r/16)+r%16) (256+64*u+s)] (10000*(n+u)+300) (P r s))
    {p x : Nat} (hp : p < 128) (hx : x < 32) : bits (F p (qkReg u x)) 0 32 = P (row p) (column p x) := by
  obtain ⟨half,y,hh,hy,rfl⟩ : ∃ half y, half < 2 ∧ y < 16 ∧ x = 16*half+y := ⟨x/16,x%16,by omega,by omega,by omega⟩
  have mem : Code.op (1900+96*u+43*half) (.tcLd .s16x32bx2 16 0 (256+64*u+32*half) (List.range' (qkReg u (16*half)) 16)) ∈ pair p i n := of_weighed (by interval_cases u <;> interval_cases half <;> exact Code.at_mem rfl)
  have := C.dots hσ flow hp mem (lo := [1892,1942,1985,2038].getD (2*u+half) 0) (hi := [1941,1984,2037,2080].getD (2*u+half) 0) (ρ := 300) (by interval_cases u <;> interval_cases half <;> decide) (by interval_cases u <;> interval_cases half <;> decide) (by interval_cases u <;> interval_cases half <;> decide) hu hh
    (by interval_cases u <;> interval_cases half <;> decide +kernel) List.nodup_range' List.length_range' K hy rfl
  rw [show (List.range' (qkReg u (16*half)) 16).getD y 0 = qkReg u (16*half+y) by
    unfold qkReg; rw [show (16*half+y)/16 = half by omega,show 16*half/16 = half by omega]; simp [List.getD_eq_getElem?_getD,hy]; omega] at this
  rw [this.1]; unfold bits; omega

theorem stage {z : Zone} {N o j : Nat} (hz : z.base = o ∧ z.size = 256 ∧ z.depth = 5) (hj : j < 64) : z.start N = o + 256*(N%5) ∧ z.size = 256 ∧ 4*j+4 ≤ 256 := ⟨by unfold Zone.start; rw [hz.1,hz.2.1,hz.2.2],hz.2.1,by omega⟩

theorem ok_gate : ∀ u < 2, (spots .inverse .gate none ((0,32),0,Zone.gate.size) (562+1) (1095-1) u 5000 10000 && quiet .gate ((0,32),0,Zone.gate.size) 5000 10000) = true := by decide +kernel

/-- **The βs**: of the row, and of the columns two and two. -/
theorem Crew.beta (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) (flow : σ.Flow) {u : Nat} (hu : u < 2) {β : Nat → Nat} (K : ∀ j < 64, σ.Kept (bytes c 4 (Inverse.beta (n+u) j)) (10000*(n+u)+5000) (β j)) {p : Nat} (hp : p < 128) :
    bits (F p (792+12*u)) 0 32 = β (row p) ∧ ∀ x < 32, bits (F p (betaReg u (x/2))) (32*(x%2)) 32 = β (column p x) := by
  have ok : ∀ u < 2, ((spots .inverse .beta none ((0,32),0,Zone.beta.size) (562+1) (1095-1) u 5000 10000 && quiet .beta ((0,32),0,Zone.beta.size) 5000 10000) = true) ∧
      (spots .inverse .beta none ((0,32),0,Zone.beta.size) ((if u = 0 then 1610 else 1750)+1) ((if u = 0 then 1744 else 1886)-1) u 5000 10000 && quiet .beta ((0,32),0,Zone.beta.size) 5000 10000) = true := by decide +kernel
  constructor
  · have r1 : row p < 64 := by unfold row; omega
    have mem : Code.op (1000+14*u) (.ld 4 (Inverse.beta (n+u) (row p)) [792+12*u]) ∈ pair p i n := of_betas (by interval_cases u <;> exact Code.at_mem rfl)
    obtain ⟨a1,a2,a3⟩ := stage (z := .beta) (N := n+u) (o := 224768) (j := row p) ⟨rfl,rfl,rfl⟩ r1
    have := C.word hσ flow hp mem (by decide) (u := u) (lo := 562) (hi := 1095) (by decide) (by decide) (by omega) rfl (ok u hu).1 (by simp) (j := 0) (by simp) (by rw [a1]; unfold Inverse.beta; omega) (by rw [a1,a2]; unfold Inverse.beta; omega) (K _ r1)
    have lt := (K _ r1).1
    rw [bytes_span] at lt
    rw [show F p (792+12*u) = _ from this]; unfold bits; omega
  · intro x hx
    obtain ⟨m,j,h,hm,hj,hh,rfl⟩ : ∃ m j h, m < 8 ∧ j < 2 ∧ h < 2 ∧ x = 4*m+2*j+h := ⟨x/4,x/2%2,x%2,by omega,by omega,by omega,by omega⟩
    have e0 : (4*m+2*j+h)/2 = 2*m+j ∧ (4*m+2*j+h)%2 = h := by omega
    rw [e0.1,e0.2]
    have mem : Code.op (1615+142*u+m) (.ld 8 (Inverse.beta (n+u) (col p + (4*m + if m < 4 then 0 else 16))) [betaReg u (2*m),betaReg u (2*m+1)]) ∈ pair p i n := of_kept (by interval_cases u <;> interval_cases m <;> exact Code.at_mem rfl)
    have cl : col p + (4*m + if m < 4 then 0 else 16) + 2*j + h = column p (4*m+2*j+h) := by unfold column; split <;> omega
    have c1 : ∀ h < 2, col p + (4*m + if m < 4 then 0 else 16) + 2*j + h < 64 := by intro h hh; unfold col; split <;> omega
    generalize col p + (4*m + if m < 4 then 0 else 16) = b at mem cl c1
    obtain ⟨a1,a2,a3⟩ := stage (z := .beta) (N := n+u) (o := 224768) (j := b+2*j+1) ⟨rfl,rfl,rfl⟩ (c1 1 (by decide))
    have K1 := K (b+2*j) (by have := c1 0 (by decide); omega)
    have K2 := K (b+2*j+1) (c1 1 (by decide))
    have K' := K1.append K2 bytes_bits bytes_bits
    rw [show Inverse.beta (n+u) (b+2*j+1) = Inverse.beta (n+u) (b+2*j) + 4 by unfold Inverse.beta; omega,← bytes_add,bytes_span] at K'
    have := C.word hσ flow hp mem (by decide) (u := u) (lo := if u = 0 then 1610 else 1750) (hi := if u = 0 then 1744 else 1886) (by interval_cases u <;> decide) (by interval_cases u <;> decide) (by interval_cases u <;> constructor <;> simp <;> omega) rfl (ok u hu).2 (by simp [betaReg]) (j := j) (by simpa using hj)
      (by rw [a1]; unfold Inverse.beta; omega) (by rw [a1,a2]; unfold Inverse.beta; omega) (by rwa [show Inverse.beta (n+u) (b+2*j) = Inverse.beta (n+u) b + j*8 by unfold Inverse.beta; omega] at K')
    rw [show [betaReg u (2*m),betaReg u (2*m+1)].getD j 0 = betaReg u (2*m+j) by interval_cases j <;> rfl] at this
    have l1 := K1.1; have l2 := K2.1
    rw [bytes_span] at l1 l2
    rw [this,State.pair_num l1 l2 hh,← cl]
    obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
    · rfl
    · rfl

/-! ## The decays -/

theorem powerTerm : (∀ u < 2, term (edgesAt [593+3*u,594+3*u]) 9 (.reg (powerReg u 0) 0 32) = .approx .ex2 (.two f32 .sub (.leaf (.reg (493+11*u) 0 32)) (.leaf (.reg (logReg u 0) 0 32)))) ∧
    (∀ u < 2, term (edgesAt [589,590]) 9 (.reg (powerReg u 0) 0 32) = .leaf (.imm 0)) ∧
    (∀ j < 62, term (edgesAt [602+6*j,603+6*j]) 9 (.reg (515+4*j) 0 32) = .approx .ex2 (.two f32 .sub (.leaf (.reg (493+11*(j%2)) 0 32)) (.leaf (.reg (516+4*j) 0 32)))) ∧
    ∀ j < 62, term (edgesAt [599+6*j]) 9 (.reg (515+4*j) 0 32) = .leaf (.imm 0) := by decide +kernel

theorem in_run {as : List Code} {ps dr : List Nat} (h : Code.run ps dr ∈ as) : ∀ q ∈ ps, q ∈ linesOf as := fun _ hq => List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem h,hq⟩

/-- **The decays**: the exponential of the sums' difference from a column to the row, zero right of the diagonal. -/
theorem Crew.power (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) (flow : σ.Flow) {u : Nat} (hu : u < 2) {L : Nat → Nat} (K : ∀ j < 64, σ.Kept (bytes c 4 (Inverse.gate (n+u) j)) (10000*(n+u)+5000) (L j)) {p x : Nat} (hp : p < 128) (hx : x < 32) :
    let t := bits (F p (powerReg u x)) 0 32
    if column p x ≤ row p then ∃ d, Calc f32 .sub [L (row p),L (column p x)] d ∧ Float.Holds .ex2 true [d] t else t = 0 := by
  have r1 : row p < 64 := by unfold row; omega
  have load {pc g r : Nat} (mem : Code.op pc (.ld 4 (Inverse.gate (n+u) g) [r]) ∈ pair p i n) (l : 562 < pc ∧ pc < 1095) (hg : g < 64) : bits (F p r) 0 32 = L g := by
    obtain ⟨a1,a2,a3⟩ := stage (z := .gate) (N := n+u) (o := 222208) (j := g) ⟨rfl,rfl,rfl⟩ hg
    have := C.word hσ flow hp mem (by decide) (u := u) (lo := 562) (hi := 1095) (by decide) (by decide) l rfl (ok_gate u hu) (by simp) (j := 0) (by simp) (by rw [a1]; unfold Inverse.gate; omega) (by rw [a1,a2]; unfold Inverse.gate; omega) (K _ hg)
    have lt := (K _ hg).1
    rw [bytes_span] at lt
    rw [show F p r = _ from this]; unfold bits; omega
  have own : bits (F p (493+11*u)) 0 32 = L (row p) := load (pc := 572+13*u) (of_gates (by interval_cases u <;> exact Code.at_mem rfl)) (by omega) r1
  have far {q : Nat} (h1 : 591 < q ∨ q = 589 ∧ row p < col p ∨ q = 590 ∧ row p < col p) (h2 : q < 970) (h3 : ∀ j < 62, q = 599+6*j → row p < stepCol p j) : q ∉ tangled p := by
    unfold tangled
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_flatMap,List.mem_range,not_or,not_exists,not_and]
    refine ⟨⟨by omega,?_⟩,fun j hj h => ?_⟩
    · split
      · simp only [List.mem_cons,List.not_mem_nil,or_false]; omega
      · simp
    · split at h
      · have := h3 j hj (by simpa using h); omega
      · simp at h
  dsimp only
  rcases Nat.eq_zero_or_pos x with rfl | pos
  · have c0 : column p 0 = col p := by unfold column; omega
    have cl : col p < 64 := by unfold col; omega
    rw [c0]
    split
    · next le =>
      have m1 : Code.op (592+3*u) (.ld 4 (Inverse.gate (n+u) (col p)) [logReg u 0]) ∈ pair p i n := of_powers (List.mem_append_left _ (by rw [ite_eq_left le]; interval_cases u <;> simp [logReg]))
      have m2 : Code.run [593+3*u,594+3*u] [] ∈ pair p i n := of_powers (List.mem_append_left _ (by rw [ite_eq_left le]; interval_cases u <;> simp))
      obtain ⟨v,⟨a,b,h1,h2,h3⟩,h4⟩ := made (fun q hq => C.steady hp (in_run m2 q hq) (far (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hq; omega) (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hq; omega) (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hq; omega))) (powerTerm.1 u hu)
      cases h1; cases h2
      simp only [Num.val,Nat.mul_zero] at h3 h4
      rw [own,load m1 (by omega) cl] at h3
      exact ⟨v,h3,h4⟩
    · next lt =>
      have m : Code.run (List.range' 586 6) [] ∈ pair p i n := of_gates (by simp [gates])
      exact made (fun q hq => C.steady hp (in_run m q (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hq; simp only [List.mem_range'_1]; omega)) (far (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hq; omega) (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hq; omega) (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hq; omega))) (powerTerm.2.1 u hu)
  · obtain ⟨j,hj,rfl,rfl⟩ : ∃ j, j < 62 ∧ x = 1+j/2 ∧ u = j%2 := ⟨2*(x-1)+u,by omega,by omega,by omega⟩
    have c0 : stepCol p j = column p (1+j/2) := by unfold stepCol column; split <;> omega
    have cl : column p (1+j/2) < 64 := by unfold column col; omega
    have r0 : powerReg (j%2) (1+j/2) = 515+4*j := by unfold powerReg; rw [ite_eq_right (by omega)]; omega
    rw [r0]
    have step {a : Code} (h : a ∈ (Code.run [598+6*j,599+6*j,600+6*j] [] :: if stepCol p j ≤ row p then [.op (601+6*j) (.ld 4 (Inverse.gate (n+j%2) (stepCol p j)) [516+4*j]),.run [602+6*j,603+6*j] []] else [])) : a ∈ pair p i n :=
      of_powers (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,h⟩))
    split
    · next le =>
      rw [← c0] at le
      rw [ite_eq_left le] at step
      obtain ⟨v,⟨a,b,h1,h2,h3⟩,h4⟩ := made (fun q hq => C.steady hp (in_run (step (.tail _ (.tail _ (.head _)))) q hq) (far (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hq; omega) (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hq; omega) (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hq; omega))) (powerTerm.2.2.1 j hj)
      cases h1; cases h2
      simp only [Num.val,Nat.mul_zero] at h3 h4
      rw [own,load (step (.tail _ (.head _))) (by omega) (by omega),c0] at h3
      exact ⟨v,h3,h4⟩
    · next lt =>
      rw [← c0] at lt
      refine made (fun q hq => ?_) (powerTerm.2.2.2 j hj)
      obtain rfl := List.mem_singleton.mp hq
      exact C.steady hp (in_run (step (.head _)) _ (by simp)) (far (by omega) (by omega) fun j' _ e => by obtain rfl : j' = j := by omega
                                                                                                          omega)

theorem no_scale : ((gates 0 0 0 ++ tail_).all fun a => a.shape.outs.all fun r => !Nat.beq r 415) = true ∧ ((List.range 128).all fun p => (powers p 0).all fun a => a.shape.outs.all fun r => !Nat.beq r 415) = true := by unfold tail_; decide +kernel

/-- The factor of the weights. -/
theorem Crew.scale (C : Crew σ c i n M F) {p h : Nat} (hp : p < 128) (hh : h < 2) : bits (F p 415) (32*h) 32 = GatedDelta.scale k % 2^32 := by
  obtain ⟨t,F₀,at_,-,-,B,-,e0,-⟩ := C.2 p hp
  have out (as : List Code) : as.flatMap Code.outs = (as.map Code.shape).flatMap Stretch.outs := by
    rw [List.flatMap_map]; exact List.flatMap_congr fun a _ => by cases a <;> rfl
  rw [B.keeps 415 ?_,e0]
  · have e : ∀ x h, h < 2 → bits (cat 32 (x%2^32) (x%2^32)) (32*h) 32 = x%2^32 := fun x h hh => by
      have lt := Nat.mod_lt x (show 0 < 2^32 by decide)
      unfold cat
      rw [Nat.mod_eq_of_lt lt,State.pair_num lt lt hh]; split <;> rfl
    have f : (k.arg 21).field 0 4 = GatedDelta.scale k % 2^32 := by unfold Nat.field GatedDelta.scale; simp
    unfold factor
    rw [f]
    exact e _ h hh
  · rw [out,pair_shape]
    intro m
    obtain ⟨s,hs,hr⟩ := List.mem_flatMap.mp m
    have ne {a : Code} (h : (a.shape.outs.all fun r => !Nat.beq r 415) = true) (e : a.shape = s) : False := by
      subst e
      have := List.all_eq_true.mp h _ hr
      simp at this
    simp only [List.mem_append,List.mem_map] at hs
    rcases hs with ⟨a,ha,e⟩ | ⟨a,ha,e⟩ | ⟨a,ha,e⟩
    · exact ne (List.all_eq_true.mp no_scale.1 a (List.mem_append_left _ ha)) e
    · exact ne (List.all_eq_true.mp (List.all_eq_true.mp no_scale.2 p (List.mem_range.mpr hp)) a ha) e
    · exact ne (List.all_eq_true.mp no_scale.1 a (List.mem_append_right _ ha)) e

end Inverse
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Inverse.Crew.kk
#print axioms Lachesis.GatedDelta.Inverse.Crew.qk
#print axioms Lachesis.GatedDelta.Inverse.Crew.beta
#print axioms Lachesis.GatedDelta.Inverse.Crew.power
#print axioms Lachesis.GatedDelta.Inverse.Crew.scale
