import Kernels.GatedDelta.NumEvent
import Proofs.Kit.Value.Observe

/-! # A number kept in a buffer

`σ.Kept fp T v`: before the time `T` the places `fp` hold the number `v`. Who writes it keeps it there, and who reads it finds it. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {t : Thread k} {e : H.E} {l : Loc} {a n p₀ p₁ j ρ ρ' ρ'' v T : Nat} {fp : List Loc} {how : Option AsyncOp}
  {z : Zone} {R : (Nat × Nat) × Nat × Nat} {rl : Role}

/-- The bits of the places. -/
def span (H : History k d) (fp : List Loc) : Nat := (fp.map fun l => (H.X.space l).bits).sum

namespace Scene

/-- Before the time `T` the places `fp` hold the number `v`. -/
def Kept (σ : Scene H) (fp : List Loc) (T v : Nat) : Prop := v < 2^span H fp ∧ ∀ i l, fp[i]? = some l → σ.Left l T (bits v ((H.X.space l).bits*i) (H.X.space l).bits)

/-- The event `e` is an access by the operation `how` of the places `fp`, of the item `a`. -/
def Did (σ : Scene H) (e : H.E) (t : Thread k) (a : Nat) (how : Option AsyncOp) (fp : List Loc) : Prop := ∃ rc τ, Touches H e t a rc τ ∧ τ.how = how ∧ τ.fp = fp ∧ τ.usual = true

/-- The places are in the box `R` of the stage of `z` for the chunk `N` of the block `c`. -/
def _root_.Lachesis.GatedDelta.Lies (z : Zone) (c : Fin k.nctas) (N : Nat) (R : (Nat × Nat) × Nat × Nat) (fp : List Loc) : Prop := ∀ l ∈ fp, ∃ r o, l = z.loc c N r o ∧ Within R r o ∧ r < 128 ∧ o < z.size

theorem _root_.Lachesis.GatedDelta.Lies.bits {c : Fin k.nctas} {N : Nat} (h : Lies z c N R fp) : ∀ l ∈ fp, (H.X.space l).bits = if z.tensor then 32 else 8 := by
  intro l hl
  obtain ⟨r,o,rfl,-⟩ := h l hl
  unfold Zone.loc
  split
  · rw [H.graph.space]; rfl
  · rw [(space_sm H _ _).1]; rfl

theorem _root_.Lachesis.GatedDelta.span_eq {b : Nat} (h : ∀ l ∈ fp, (H.X.space l).bits = b) : span H fp = b*fp.length := by
  unfold span
  rw [List.map_congr_left (g := fun _ => b) h]; simp [Nat.mul_comm]

/-- Its slices tell a number. -/
theorem _root_.Lachesis.GatedDelta.bits_ext {b : Nat} (hb : 0 < b) : ∀ {m x y : Nat}, x < 2^(b*m) → y < 2^(b*m) → (∀ i < m, bits x (b*i) b = bits y (b*i) b) → x = y
  | 0, x, y, hx, hy, _ => by simp at hx hy; omega
  | m+1, x, y, hx, hy, h => by
    have h0 := h 0 (by omega)
    have := bits_ext hb (m := m) (x := x/2^b) (y := y/2^b) (Nat.div_lt_of_lt_mul (by rwa [← pow_add,show b+b*m = b*(m+1) by ring])) (Nat.div_lt_of_lt_mul (by rwa [← pow_add,show b+b*m = b*(m+1) by ring])) fun i hi => by
      have := h (i+1) (by omega)
      unfold Lachesis.bits at this ⊢
      rwa [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,← pow_add,show b+b*i = b*(i+1) by ring]
    unfold Lachesis.bits at h0
    simp only [Nat.mul_zero,pow_zero,Nat.div_one] at h0
    rw [← Nat.div_add_mod x (2^b),← Nat.div_add_mod y (2^b),this,h0]

theorem Did.time (hσ : σ.lines = scriptOf) (D : σ.Did e t a how fp) (W : σ.During t a n p₀ p₁) (hr : role (wp t) = rl) (ok : spots rl z how R p₀ p₁ j ρ ρ' = true) (lies : Lies z t.1 (n+j) R fp) (hl : l ∈ fp) :
    ∃ T, σ.Timed e l T ∧ 10000*(n+j) + ρ ≤ T ∧ T ≤ 10000*(n+j) + ρ' := by
  obtain ⟨rc,τ,Q,rfl,rfl,us⟩ := D
  obtain ⟨r,o,rfl,hq,hrow,ho⟩ := lies l hl
  exact σ.time hσ Q us W hr ok (by unfold Exec.In; rw [Q.bytes]; exact hl) hrow ho hq

theorem Did.bytes (D : σ.Did e t a how fp) : H.X.fp e = fp := by obtain ⟨rc,τ,Q,-,rfl,-⟩ := D; exact Q.bytes

/-- What stays in the box. -/
theorem Left.still (hσ : σ.lines = scriptOf) {c : Fin k.nctas} {N : Nat} (L : σ.Left l (10000*N+ρ) v) (lies : Lies z c N R [l]) (q : quiet z R ρ ρ' = true) (le : ρ' ≤ 10000)
    {T : Nat} (h1 : 10000*N+ρ ≤ T) (h2 : T ≤ 10000*N+ρ') : σ.Left l T v := by
  obtain ⟨r,o,hl,hq,hrow,ho⟩ := lies l (.head _)
  exact L.stay h1 fun hy hw g1 g2 => quiet_at hσ q hq ho hrow hl le hy hw g1 (by omega)

theorem Kept.still (hσ : σ.lines = scriptOf) {c : Fin k.nctas} {N : Nat} (K : σ.Kept fp (10000*N+ρ) v) (lies : Lies z c N R fp) (q : quiet z R ρ ρ' = true) (le : ρ' ≤ 10000)
    {T : Nat} (h1 : 10000*N+ρ ≤ T) (h2 : T ≤ 10000*N+ρ') : σ.Kept fp T v :=
  ⟨K.1,fun i l hi => (K.2 i l hi).still hσ (fun l' h' => by obtain rfl := List.mem_singleton.mp h'; exact lies _ (List.mem_of_getElem? hi)) q le h1 h2⟩

/-- **A read finds what is kept.** -/
theorem Kept.read (hσ : σ.lines = scriptOf) (flow : σ.Flow) (D : σ.Did e t a how fp) (r : H.X.Reads e) (W : σ.During t a n p₀ p₁) (hr : role (wp t) = rl)
    (ok : spots rl z how R p₀ p₁ j ρ ρ' = true) (lies : Lies z t.1 (n+j) R fp) (some_ : fp ≠ []) (q : quiet z R ρ ρ' = true) (le : ρ' ≤ 10000)
    (K : σ.Kept fp (10000*(n+j)+ρ) v) : H.X.rv e = .num v := by
  have hf := D.bytes
  obtain ⟨m,e1,lt,sl⟩ := Left.read flow r (fun i => bits v ((if z.tensor then 32 else 8)*i) (if z.tensor then 32 else 8)) (fun i l hi => by
    rw [hf] at hi
    have hm := List.mem_of_getElem? hi
    obtain ⟨T,ht,h1,h2⟩ := D.time hσ W hr ok lies hm
    refine ⟨T,ht,?_⟩
    have := (K.2 i l hi).still hσ (fun l' h' => by obtain rfl := List.mem_singleton.mp h'; exact lies _ hm) q le h1 h2
    rwa [lies.bits _ hm] at this) (by rwa [hf])
  rw [hf] at lt sl
  have bs : ∀ l ∈ fp, (H.X.space l).bits = if z.tensor then 32 else 8 := lies.bits
  have lt' := K.1
  change m < 2^span H fp at lt
  rw [span_eq bs] at lt lt'
  rw [e1,bits_ext (by split <;> decide) lt lt' fun i hi => ?_]
  have h := List.getElem?_eq_getElem hi
  have := sl i _ h
  rwa [bs _ (List.mem_of_getElem? h)] at this

/-- **A write keeps what it writes.** -/
theorem Kept.write (hσ : σ.lines = scriptOf) (D : σ.Did e t a how fp) (w : H.X.Writes e) (hv : H.X.wv e = .num v) (lt : v < 2^span H fp) (W : σ.During t a n p₀ p₁) (hr : role (wp t) = rl)
    (ok : spots rl z how R p₀ p₁ j ρ ρ = true) (lies : Lies z t.1 (n+j) R fp) (q : quiet z R (ρ+1) ρ' = true) (le : ρ' ≤ 10000)
    {T : Nat} (h1 : 10000*(n+j)+ρ < T) (h2 : T ≤ 10000*(n+j)+ρ') : σ.Kept fp T v := by
  refine ⟨lt,fun i l hi => ?_⟩
  have hm := List.mem_of_getElem? hi
  obtain ⟨S,hs,g1,g2⟩ := D.time hσ W hr ok lies hm
  obtain ⟨r,o,hl,hq,hrow,ho⟩ := lies l hm
  exact hs.left w (by omega) (fun hy hw g3 g4 => quiet_at hσ q hq ho hrow hl le hy hw (by omega) (by omega)) (by rw [D.bytes]; exact hi) hv

end Scene
end Lachesis.GatedDelta
