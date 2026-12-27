import Kernels.GatedDelta.NumCrew

/-! # The state's threads and Tensor Memory

What each load of a chunk gives and each store leaves, by the row and the column of the cell. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {c : Fin k.nctas} {i n : Nat} {M : Nat → Nat} {F : Nat → Nat → Nat}

theorem lies_cell {z : Zone} {N r o : Nat} {R : (Nat × Nat) × Nat × Nat} (ht : z.tensor = true) (hr : r < 128) (h0 : z.start N ≤ o) (h1 : o < z.start N + z.size) (w : Within R r (o - z.start N)) : Lies z c N R [.cell c r o] := by
  intro l hl
  obtain rfl := List.mem_singleton.mp hl
  exact ⟨r,o - z.start N,by unfold Zone.loc; rw [ite_eq_left ht]; congr 1; omega,w,hr,by omega⟩

theorem start_one {z : Zone} {N : Nat} (h : z.depth = 1) : z.start N = z.base := by unfold Zone.start; rw [h,Nat.mod_one]; omega

theorem lies_at {z : Zone} {N r o q : Nat} {R : (Nat × Nat) × Nat × Nat} (h : z.tensor = true ∧ z.depth = 1) (hr : r < 128) (e : o = z.base + q) (hq : q < z.size) (w : Within R r q) : Lies z c N R [.cell c r o] := by
  have s := start_one (N := N) h.2
  exact lies_cell h.1 hr (by omega) (by omega) (by rwa [show o - z.start N = q by omega])

namespace State

/-- The cell of a transfer by the thread `p` of the 128. -/
def cellOf (c : Fin k.nctas) (p : Nat) (sh : TcShape) (row col j : Nat) : Loc := .cell c (32*(p/32) + row + (sh.off (p%32) j).1) (col + (sh.off (p%32) j).2)

theorem cell_of {t : Thread k} {p : Nat} (hc : t.1 = c) (ht : t.2.val = 128+p) (hp : p < 128) {sh : TcShape} {row col j : Nat} (no : sh ≠ .s16x32bx2) : tcCell t sh 0 row col j = cellOf c p sh row col j := by
  unfold tcCell cellOf tcColumn
  have h1 : wp t % 4 = p/32 := by unfold wp; omega
  have h2 : ln t = p%32 := by unfold ln; omega
  rw [h1,h2,hc]
  simp [no]

/-- The role of the threads. -/
theorem role_of {t : Thread k} {p : Nat} (ht : t.2.val = 128+p) (hp : p < 128) : GatedDelta.role (wp t) = .state := by
  have : wp t = 4 ∨ wp t = 5 ∨ wp t = 6 ∨ wp t = 7 := by unfold wp; omega
  rcases this with h | h | h | h <;> rw [h] <;> rfl

theorem Crew.loads (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) (flow : σ.Flow) {p pc : Nat} (hp : p < 128) {sh : TcShape} {row col : Nat} {ds : List Nat} (h : Code.op pc (.tcLd sh 0 row col ds) ∈ chunk p i n)
    (w : Nat × Nat) (hw : w ∈ windows) (l : w.1 ≤ pc ∧ pc ≤ w.2) (no : sh ≠ .s16x32bx2) {z : Zone} {R : (Nat × Nat) × Nat × Nat} {ρ ρ' : Nat}
    (ok : (spots .state z (some .tcLd) R w.1 w.2 0 ρ ρ' && quiet z R ρ ρ' && Nat.ble ρ' 10000) = true) (nd : ds.Nodup) {j v : Nat} (hj : j < ds.length) (lies : Lies z c n R [cellOf c p sh row col j])
    (K : σ.Kept [cellOf c p sh row col j] (10000*n+ρ) v) : F p (ds.getD j 0) = v ∧ v < 2^32 := by
  obtain ⟨t,a,x,hc,ht,D,W,-⟩ := C.act hp h w hw l.1 l.2
  simp only [Bool.and_eq_true,Nat.ble_eq] at ok
  have lt := K.1
  unfold cellOf at lt
  rw [Scene.span_cell] at lt
  subst hc
  refine ⟨(D.tcLd nd hj).kept hσ flow W (role_of ht hp) (j := 0) ok.1.1 ?_ ok.1.2 ok.2 ?_,lt⟩
  · rw [cell_of rfl ht hp no]; exact lies
  · rw [cell_of rfl ht hp no]; exact K

theorem Crew.stores (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) {p pc : Nat} (hp : p < 128) {sh : TcShape} {row col : Nat} {ds : List Nat} (h : Code.op pc (.tcSt sh 0 row col ds) ∈ chunk p i n)
    (w : Nat × Nat) (hw : w ∈ windows) (l : w.1 ≤ pc ∧ pc ≤ w.2) (no : sh ≠ .s16x32bx2) {z : Zone} {R : (Nat × Nat) × Nat × Nat} {ρ ρ' : Nat}
    (ok : (spots .state z (some .tcSt) R w.1 w.2 0 ρ ρ && quiet z R (ρ+1) ρ' && Nat.ble ρ' 10000) = true) {j T : Nat} (hj : j < ds.length) (lies : Lies z c n R [cellOf c p sh row col j])
    (hT : 10000*n+ρ < T ∧ T ≤ 10000*n+ρ') : σ.Kept [cellOf c p sh row col j] T (F p (ds.getD j 0) % 2^32) := by
  obtain ⟨t,a,x,hc,ht,D,W,-⟩ := C.act hp h w hw l.1 l.2
  simp only [Bool.and_eq_true,Nat.ble_eq] at ok
  subst hc
  rw [← cell_of rfl ht hp no]
  exact (D.tcSt hj).kept hσ W (role_of ht hp) (j := 0) ok.1.1 (by rw [cell_of rfl ht hp no]; exact lies) ok.1.2 ok.2 hT.1 hT.2

theorem cell32 {p col j : Nat} : cellOf c p .s32x32b 0 col j = .cell c p (col+j) := by unfold cellOf; simp only [TcShape.off]; congr 1; omega
theorem cell256 {p s col j : Nat} : cellOf c p .s16x256b (16*s) col j = .cell c (coord p s j) (col + token p j) := by unfold cellOf coord token; simp only [TcShape.off]; congr 1 <;> omega
theorem cell128 {p s col J : Nat} : cellOf c p .s16x128b (16*s) col J = .cell c (coord p s (2*J)) (col + token p (2*J)/2) := by unfold cellOf coord token; simp only [TcShape.off]; congr 1 <;> omega

/-! ## The state and its image -/

set_option maxRecDepth 100000

theorem Crew.state (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) (flow : σ.Flow) {S : Mat} (K : ∀ e < 128, ∀ d < 128, σ.Kept [.cell c e d] (10000*n+2440) (S e d)) {p b j : Nat} (hp : p < 128) (hb : b < 4) (hj : j < 32) :
    F p (stateReg b j) = S p (32*b+j) ∧ S p (32*b+j) < 2^32 := by
  have mem : Code.op (2459+17*b) (.tcLd .s32x32b 0 0 (32*b) (List.range' (2648+48*b) 32)) ∈ chunk p i n := of_part (.inr (.inl (by interval_cases b <;> exact Code.at_mem rfl)))
  have ok : (spots .state .state (some .tcLd) ((0,32),0,128) 2456 2727 0 2440 2727 && quiet .state ((0,32),0,128) 2440 2727 && Nat.ble 2727 10000) = true := by decide +kernel
  have := C.loads hσ flow hp mem (2456,2727) (by decide) (by constructor <;> dsimp only <;> omega) (by decide) ok List.nodup_range' (j := j) (by simpa using hj)
    (by rw [cell32]; exact lies_at ⟨rfl,rfl⟩ hp (q := 32*b+j) (by change _ = 0 + _; omega) (by change _ < 128; omega) (by unfold Within; dsimp only; omega))
    (by rw [cell32]; exact K p hp (32*b+j) (by omega))
  rwa [show (List.range' (2648+48*b) 32).getD j 0 = stateReg b j by unfold stateReg; simp [List.getD_eq_getElem?_getD,hj]] at this

theorem coord_lt {p s j : Nat} (hp : p < 128) (hs : s < 2) : coord p s j < 128 := by unfold coord; omega
theorem token_lt {p j : Nat} (hj : j < 32) : token p j < 64 := by unfold token; omega

/-- The rounded state, two numbers in a cell. -/
theorem Crew.image (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) {p b j T : Nat} (hp : p < 128) (hb : b < 4) (hj : j < 16) (hT : 10000*n+(2671+17*b) < T ∧ T ≤ 10000*n+10000) :
    σ.Kept [.cell c p (192+16*b+j)] T (F p (imageReg b j) % 2^32) := by
  have mem : Code.op (2671+17*b) (.tcSt .s32x32b 0 (0) (192+16*b) ((List.range 16).map (imageReg b))) ∈ chunk p i n := of_part (.inr <| .inl (by interval_cases b <;> exact Code.at_mem rfl))
  have ok : (spots .state .rounded (some .tcSt) ((0,32),16*b,16*b+16) (2456,2727).1 (2456,2727).2 0 ((2671+17*b)) ((2671+17*b)) && quiet .rounded ((0,32),16*b,16*b+16) ((2671+17*b)+1) 10000 && Nat.ble 10000 10000) = true := by interval_cases b <;> decide +kernel
  have := C.stores hσ hp mem (2456,2727) (by decide) (by constructor <;> dsimp only <;> omega) (by decide) ok (j := j) (T := T) (by simpa using hj)
    (by rw [cell32]; exact lies_at ⟨rfl,rfl⟩ hp (q := 16*b+j) (by change _ = 192 + _; omega) (by change _ < 64; omega) (by unfold Within; dsimp only; omega)) (by omega)
  rw [cell32] at this
  rwa [show ((List.range 16).map (imageReg b)).getD j 0 = imageReg b j by simp [List.getD_eq_getElem?_getD,hj]] at this

/-- The decayed state. -/
theorem Crew.aged (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) {p b j T : Nat} (hp : p < 128) (hb : b < 4) (hj : j < 32) (hT : 10000*n+(2809+17*b) < T ∧ T ≤ 10000*n+5000) :
    σ.Kept [.cell c p (32*b+j)] T (F p (agedReg b j) % 2^32) := by
  have mem : Code.op (2809+17*b) (.tcSt .s32x32b 0 (0) (32*b) ((List.range 32).map (agedReg b))) ∈ chunk p i n := of_part (.inr <| .inl (by interval_cases b <;> exact Code.at_mem rfl))
  have ok : (spots .state .state (some .tcSt) ((0,32),32*b,32*b+32) (2727,2862).1 (2727,2862).2 0 ((2809+17*b)) ((2809+17*b)) && quiet .state ((0,32),32*b,32*b+32) ((2809+17*b)+1) 5000 && Nat.ble 5000 10000) = true := by interval_cases b <;> decide +kernel
  have := C.stores hσ hp mem (2727,2862) (by decide) (by constructor <;> dsimp only <;> omega) (by decide) ok (j := j) (T := T) (by simpa using hj)
    (by rw [cell32]; exact lies_at ⟨rfl,rfl⟩ hp (q := 32*b+j) (by change _ = 0 + _; omega) (by change _ < 128; omega) (by unfold Within; dsimp only; omega)) (by omega)
  rw [cell32] at this
  rwa [show ((List.range 32).map (agedReg b)).getD j 0 = agedReg b j by simp [List.getD_eq_getElem?_getD,hj]] at this

/-- The products of the keys. -/
theorem Crew.keys (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) (flow : σ.Flow) {P : Mat} (K : ∀ i < 64, ∀ e < 128, σ.Kept [.cell c e (384+i)] (10000*n+100) (P i e)) {p s j : Nat} (hp : p < 128) (hb : s < 2) (hj : j < 32) :
    F p (keyReg s j) = P (token p j) (coord p s j) ∧ P (token p j) (coord p s j) < 2^32 := by
  have mem : Code.op (2961+17*s) (.tcLd .s16x256b 0 (16*s) (384) ((List.range 32).map (keyReg s))) ∈ chunk p i n := of_part (.inr <| .inr <| .inr <| .inr <| .inl (by interval_cases s <;> exact Code.at_mem rfl))
  have ok : (spots .state .solved (some .tcLd) ((0,32),0,64) (2959,3028).1 (2959,3028).2 0 100 100 && quiet .solved ((0,32),0,64) 100 100 && Nat.ble 100 10000) = true := by decide +kernel
  have := C.loads hσ flow hp mem (2959,3028) (by decide) (by constructor <;> dsimp only <;> omega) (by decide) ok (by interval_cases s <;> decide +kernel) (j := j) (by simpa using hj)
    (by rw [cell256]; exact lies_at ⟨rfl,rfl⟩ (coord_lt hp hb) (q := token p j) (by change _ = 384 + _; omega) (by change _ < 64; have := token_lt (p := p) hj; omega) (by unfold Within; dsimp only; have := token_lt (p := p) hj; omega)) (by rw [cell256]; exact K _ (token_lt hj) _ (coord_lt hp hb))
  rwa [show ((List.range 32).map (keyReg s)).getD j 0 = keyReg s j by simp [List.getD_eq_getElem?_getD,hj]] at this

/-- The residuals, two in a cell. -/
theorem Crew.residual (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) {p s j T : Nat} (hp : p < 128) (hb : s < 2) (hj : j < 16) (hT : 10000*n+(9*s) < T ∧ T ≤ 10000*n+200) :
    σ.Kept [.cell c (coord p s (2*j)) (448+token p (2*j)/2)] T (F p (residualReg s j) % 2^32) := by
  have mem : Code.op (3149+9*s) (.tcSt .s16x128b 0 (16*s) (448) ((List.range 16).map (residualReg s))) ∈ chunk p i n := of_part (.inr <| .inr <| .inr <| .inr <| .inl (by interval_cases s <;> exact Code.at_mem rfl))
  have ok : (spots .state .rest (some .tcSt) ((16*s,16*s+16),0,32) (3028,3161).1 (3028,3161).2 0 ((9*s)) ((9*s)) && quiet .rest ((16*s,16*s+16),0,32) ((9*s)+1) 200 && Nat.ble 200 10000) = true := by interval_cases s <;> decide +kernel
  have := C.stores hσ hp mem (3028,3161) (by decide) (by constructor <;> dsimp only <;> omega) (by decide) ok (j := j) (T := T) (by simpa using hj)
    (by rw [cell128]; exact lies_at ⟨rfl,rfl⟩ (coord_lt hp hb) (q := token p (2*j)/2) (by change _ = 448 + _; omega) (by change _ < 32; have := token_lt (p := p) (j := 2*j) (by omega); omega) (by unfold Within; dsimp only; have := token_lt (p := p) (j := 2*j) (by omega); unfold coord; omega)) (by omega)
  rw [cell128] at this
  rwa [show ((List.range 16).map (residualReg s)).getD j 0 = residualReg s j by simp [List.getD_eq_getElem?_getD,hj]] at this

/-- The products of the queries. -/
theorem Crew.queries (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) (flow : σ.Flow) {P : Mat} (K : ∀ i < 64, ∀ e < 128, σ.Kept [.cell c e (128+i)] (10000*n+100) (P i e)) {p s j : Nat} (hp : p < 128) (hb : s < 2) (hj : j < 32) :
    F p (queryReg s j) = P (token p j) (coord p s j) ∧ P (token p j) (coord p s j) < 2^32 := by
  have mem : Code.op (3164+17*s) (.tcLd .s16x256b 0 (16*s) (128) ((List.range 32).map (queryReg s))) ∈ chunk p i n := of_part (.inr <| .inr <| .inr <| .inr <| .inl (by interval_cases s <;> exact Code.at_mem rfl))
  have ok : (spots .state .mixed (some .tcLd) ((0,32),0,64) (3162,3297).1 (3162,3297).2 0 100 100 && quiet .mixed ((0,32),0,64) 100 100 && Nat.ble 100 10000) = true := by decide +kernel
  have := C.loads hσ flow hp mem (3162,3297) (by decide) (by constructor <;> dsimp only <;> omega) (by decide) ok (by interval_cases s <;> decide +kernel) (j := j) (by simpa using hj)
    (by rw [cell256]; exact lies_at ⟨rfl,rfl⟩ (coord_lt hp hb) (q := token p j) (by change _ = 128 + _; omega) (by change _ < 64; have := token_lt (p := p) hj; omega) (by unfold Within; dsimp only; have := token_lt (p := p) hj; omega)) (by rw [cell256]; exact K _ (token_lt hj) _ (coord_lt hp hb))
  rwa [show ((List.range 32).map (queryReg s)).getD j 0 = queryReg s j by simp [List.getD_eq_getElem?_getD,hj]] at this

/-- What the output starts from. -/
theorem Crew.start (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) {p s j T : Nat} (hp : p < 128) (hb : s < 2) (hj : j < 32) (hT : 10000*n+(150+17*s) < T ∧ T ≤ 10000*n+230) :
    σ.Kept [.cell c (coord p s j) (128+token p j)] T (F p (startReg s j) % 2^32) := by
  have mem : Code.op (3278+17*s) (.tcSt .s16x256b 0 (16*s) (128) ((List.range 32).map (startReg s))) ∈ chunk p i n := of_part (.inr <| .inr <| .inr <| .inr <| .inl (by interval_cases s <;> exact Code.at_mem rfl))
  have ok : (spots .state .mixed (some .tcSt) ((16*s,16*s+16),0,64) (3162,3297).1 (3162,3297).2 0 ((150+17*s)) ((150+17*s)) && quiet .mixed ((16*s,16*s+16),0,64) ((150+17*s)+1) 230 && Nat.ble 230 10000) = true := by interval_cases s <;> decide +kernel
  have := C.stores hσ hp mem (3162,3297) (by decide) (by constructor <;> dsimp only <;> omega) (by decide) ok (j := j) (T := T) (by simpa using hj)
    (by rw [cell256]; exact lies_at ⟨rfl,rfl⟩ (coord_lt hp hb) (q := token p j) (by change _ = 128 + _; omega) (by change _ < 64; have := token_lt (p := p) hj; omega) (by unfold Within; dsimp only; have := token_lt (p := p) hj; unfold coord; omega)) (by omega)
  rw [cell256] at this
  rwa [show ((List.range 32).map (startReg s)).getD j 0 = startReg s j by simp [List.getD_eq_getElem?_getD,hj]] at this

/-- The solution. -/
theorem Crew.solved (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) (flow : σ.Flow) {P : Mat} (K : ∀ i < 64, ∀ e < 128, σ.Kept [.cell c e (384+i)] (10000*n+300) (P i e)) {p s j : Nat} (hp : p < 128) (hb : s < 2) (hj : j < 32) :
    F p (solvedReg s j) = P (token p j) (coord p s j) ∧ P (token p j) (coord p s j) < 2^32 := by
  have mem : Code.op (3305+57*s) (.tcLd .s16x256b 0 (16*s) (384) ((List.range 32).map (solvedReg s))) ∈ chunk p i n := of_part (.inr <| .inr <| .inr <| .inr <| .inr <| .inl (by interval_cases s <;> exact Code.at_mem rfl))
  have ok : (spots .state .solved (some .tcLd) ((0,32),0,64) (3298,3421).1 (3298,3421).2 0 300 300 && quiet .solved ((0,32),0,64) 300 300 && Nat.ble 300 10000) = true := by decide +kernel
  have := C.loads hσ flow hp mem (3298,3421) (by decide) (by constructor <;> dsimp only <;> omega) (by decide) ok (by interval_cases s <;> decide +kernel) (j := j) (by simpa using hj)
    (by rw [cell256]; exact lies_at ⟨rfl,rfl⟩ (coord_lt hp hb) (q := token p j) (by change _ = 384 + _; omega) (by change _ < 64; have := token_lt (p := p) hj; omega) (by unfold Within; dsimp only; have := token_lt (p := p) hj; omega)) (by rw [cell256]; exact K _ (token_lt hj) _ (coord_lt hp hb))
  rwa [show ((List.range 32).map (solvedReg s)).getD j 0 = solvedReg s j by simp [List.getD_eq_getElem?_getD,hj]] at this

/-- The corrections, two in a cell. -/
theorem Crew.correction (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) {p s j T : Nat} (hp : p < 128) (hb : s < 2) (hj : j < 16) (hT : 10000*n+(200+58*s) < T ∧ T ≤ 10000*n+10000) :
    σ.Kept [.cell c (coord p s (2*j)) (448+token p (2*j)/2)] T (F p (correctionReg s j) % 2^32) := by
  have mem : Code.op (3472+58*s) (.tcSt .s16x128b 0 (16*s) (448) ((List.range 16).map (correctionReg s))) ∈ chunk p i n := of_part (.inr <| .inr <| .inr <| .inr <| .inr <| .inl (by interval_cases s <;> exact Code.at_mem rfl))
  have ok : (spots .state .rest (some .tcSt) ((16*s,16*s+16),0,32) (3421,3582).1 (3421,3582).2 0 ((200+58*s)) ((200+58*s)) && quiet .rest ((16*s,16*s+16),0,32) ((200+58*s)+1) 10000 && Nat.ble 10000 10000) = true := by interval_cases s <;> decide +kernel
  have := C.stores hσ hp mem (3421,3582) (by decide) (by constructor <;> dsimp only <;> omega) (by decide) ok (j := j) (T := T) (by simpa using hj)
    (by rw [cell128]; exact lies_at ⟨rfl,rfl⟩ (coord_lt hp hb) (q := token p (2*j)/2) (by change _ = 448 + _; omega) (by change _ < 32; have := token_lt (p := p) (j := 2*j) (by omega); omega) (by unfold Within; dsimp only; have := token_lt (p := p) (j := 2*j) (by omega); unfold coord; omega)) (by omega)
  rw [cell128] at this
  rwa [show ((List.range 16).map (correctionReg s)).getD j 0 = correctionReg s j by simp [List.getD_eq_getElem?_getD,hj]] at this

/-- The decayed corrections. -/
theorem Crew.decayed (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) {p s j T : Nat} (hp : p < 128) (hb : s < 2) (hj : j < 16) (hT : 10000*n+(3521+58*s) < T ∧ T ≤ 10000*n+10000) :
    σ.Kept [.cell c (coord p s (2*j)) (480+token p (2*j)/2)] T (F p (decayedReg s j) % 2^32) := by
  have mem : Code.op (3521+58*s) (.tcSt .s16x128b 0 (16*s) (480) ((List.range 16).map (decayedReg s))) ∈ chunk p i n := of_part (.inr <| .inr <| .inr <| .inr <| .inr <| .inl (by interval_cases s <;> exact Code.at_mem rfl))
  have ok : (spots .state .decayed (some .tcSt) ((16*s,16*s+16),0,32) (3421,3582).1 (3421,3582).2 0 ((3521+58*s)) ((3521+58*s)) && quiet .decayed ((16*s,16*s+16),0,32) ((3521+58*s)+1) 10000 && Nat.ble 10000 10000) = true := by interval_cases s <;> decide +kernel
  have := C.stores hσ hp mem (3421,3582) (by decide) (by constructor <;> dsimp only <;> omega) (by decide) ok (j := j) (T := T) (by simpa using hj)
    (by rw [cell128]; exact lies_at ⟨rfl,rfl⟩ (coord_lt hp hb) (q := token p (2*j)/2) (by change _ = 480 + _; omega) (by change _ < 32; have := token_lt (p := p) (j := 2*j) (by omega); omega) (by unfold Within; dsimp only; have := token_lt (p := p) (j := 2*j) (by omega); unfold coord; omega)) (by omega)
  rw [cell128] at this
  rwa [show ((List.range 16).map (decayedReg s)).getD j 0 = decayedReg s j by simp [List.getD_eq_getElem?_getD,hj]] at this

/-- The outputs. -/
theorem Crew.final (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) (flow : σ.Flow) {P : Mat} (K : ∀ i < 64, ∀ e < 128, σ.Kept [.cell c e (128+i)] (10000*n+300) (P i e)) {p s j : Nat} (hp : p < 128) (hb : s < 2) (hj : j < 32) :
    F p (finalReg s j) = P (token p j) (coord p s j) ∧ P (token p j) (coord p s j) < 2^32 := by
  have mem : Code.op (3595+17*s) (.tcLd .s16x256b 0 (16*s) (128) ((List.range 32).map (finalReg s))) ∈ chunk p i n := of_part (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr (by interval_cases s <;> exact Code.at_mem rfl))
  have ok : (spots .state .mixed (some .tcLd) ((0,32),0,64) (3593,3737).1 (3593,3737).2 0 300 300 && quiet .mixed ((0,32),0,64) 300 300 && Nat.ble 300 10000) = true := by decide +kernel
  have := C.loads hσ flow hp mem (3593,3737) (by decide) (by constructor <;> dsimp only <;> omega) (by decide) ok (by interval_cases s <;> decide +kernel) (j := j) (by simpa using hj)
    (by rw [cell256]; exact lies_at ⟨rfl,rfl⟩ (coord_lt hp hb) (q := token p j) (by change _ = 128 + _; omega) (by change _ < 64; have := token_lt (p := p) hj; omega) (by unfold Within; dsimp only; have := token_lt (p := p) hj; omega)) (by rw [cell256]; exact K _ (token_lt hj) _ (coord_lt hp hb))
  rwa [show ((List.range 32).map (finalReg s)).getD j 0 = finalReg s j by simp [List.getD_eq_getElem?_getD,hj]] at this

end State
end Lachesis.GatedDelta
