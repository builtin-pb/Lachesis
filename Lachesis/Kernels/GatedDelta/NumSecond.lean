import Kernels.GatedDelta.NumLeft

/-! # The five products of warp 10 -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {t : Thread k} {n i : Nat} {at_ : Nat → Nat}

namespace Scene

theorem wide {sh : Shape} {dst l rr r : Nat} {acc : Bool} (h : sh ≠ .square) : (Slice.op ⟨sh,dst,l,rr,acc⟩).dRow r = r := by rw [Slice.dRow]; exact ite_eq_right h

/-- The checks of a product of warp 10: `m` multiplications from the cue `r+1` on, with columns of `zA` found at `ρ` and a stage of `zB`, into `z`. -/
def secondOk (sh : Shape) (dst : Nat) (z zA zB : Zone) (r m b E ρ ρ' : Nat) : Bool :=
  let how := some (AsyncOp.mma dst (sh.id.m,sh.id.n))
  Nat.beq z.depth 1 && Nat.beq z.base dst && z.tensor && Nat.ble sh.id.n z.size && decide (sh ≠ .square) && Nat.beq zA.depth 1 && Nat.ble (8*m) zA.size &&
  ((List.range m).all fun i => filled_ .second zB how (r+i+1) 0 && (zA.tensor && spots .second zA how ((0,32),0,zA.size) (r+i+1) (r+i+1) 0 ρ ρ' && quiet zA ((0,32),0,zA.size) ρ ρ' && Nat.ble ρ' 10000)) &&
  ((List.range m).all fun i => spots .second z how (Slice.box sh 0) (r+i+1) (r+i+1) 0 (rung b r m E i) (rung b r m E i) && quiet z (Slice.box sh 0) (rung b r m E i) (rung b r m E i) &&
      quiet z (Slice.box sh 0) (rung b r m E i+1) (rung b r m E (i+1)) && Nat.blt (rung b r m E i) (rung b r m E (i+1)) && Nat.ble (rung b r m E (i+1)) 10000)

theorem Walked.columned (W : σ.Walked t i n (Second.outputs ++ Second.update) at_) (hσ : σ.lines = scriptOf) (flow : σ.Flow) (hr : role (wp t) = .second) {op : Contraction} {sh : Shape} {dst : Nat} {z zA zB : Zone} {r m b E ρ ρ' : Nat}
    {rr : Nat → Nat} {acc : Nat → Bool} (later : ∀ i, acc (i+1) = true) (form : ∀ i, op.piece i (n % op.depth) = ⟨sh,dst,zA.base+8*i,rr i,acc i⟩)
    (mid : ∀ a < m, ∃ v, (Second.outputs ++ Second.update)[r+a]? = some ⟨v,.product op.depth 0 (op.piece a)⟩) {p : Nat} {s₀ s₁ : Step} {o₀ o₁ : MbOp}
    (h₀ : (Second.outputs ++ Second.update)[p]? = some s₀) (h₁ : (Second.outputs ++ Second.update)[r+m]? = some s₁) (t₀ : s₀.act.tick i n = some o₀) (t₁ : s₁.act.tick i n = some o₁) (pr : p < r) (hm : 0 < m) (ok' : only .second (p+1) (r+m+1) (r+1) m = true)
    (ok : secondOk sh dst z zA zB r m b E ρ ρ' = true) {α β : Mat} (hA : ∀ e < 128, ∀ y < 8*m, σ.Kept [.cell t.1 e (zA.base+y)] (10000*n+ρ) (State.two (α e (2*y)) (α e (2*y+1)))) (lt : ∀ e y, α e y < 2^16)
    (hB : ∀ i < m, ∀ a, σ.During t a n (r+i+1) (r+i+1) → filled_ .second zB (some (AsyncOp.mma dst (sh.id.m,sh.id.n))) (r+i+1) 0 = true → ∃ V, σ.Finds_ t a (some (AsyncOp.mma dst (sh.id.m,sh.id.n))) (Slice.bCells ⟨sh,dst,zA.base+8*i,rr i,acc i⟩ t.1) V ∧
      ∀ s < sh.id.n, ∀ x < 16, bits V (16*(16*s+x)) 16 = β s (16*i+x))
    {z₀ : Mat} (h₀' : if acc 0 then ∀ e < sh.id.m, ∀ s < sh.id.n, σ.Kept [.cell t.1 e (dst+s)] (10000*n+(b+r+1)) (z₀ e s) else z₀ = fun _ _ => 0) :
    ∃ w : Mat, ∀ e < sh.id.m, ∀ s < sh.id.n, Product .tc 16 m (α e) (β s) (z₀ e s) (w e s) ∧ ∀ T, 10000*n+(b+r+m) < T → T ≤ 10000*n+E → σ.Kept [.cell t.1 e (dst+s)] T (w e s) := by
  unfold secondOk at ok
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨c1,c2⟩,c3⟩,c4⟩,c5⟩,c6⟩,c7⟩,c8⟩,c9⟩ := ok
  have c8 : ∀ i < m, _ := fun i hi => by have := List.all_eq_true.mp c8 i (List.mem_range.mpr hi); rwa [Bool.and_eq_true] at this
  have tensor_ : sh.id.m ≤ 128 ∧ (∀ i, Slice.aCells ⟨sh,dst,zA.base+8*i,rr i,acc i⟩ t.1.val = rectangle t.1 (zA.base+8*i) 128 8) := by cases sh <;> first | exact absurd rfl c5 | exact ⟨by decide,fun _ => rfl⟩
  have sA : zA.start (n+0) = zA.base := Zone.start_one c6
  obtain ⟨w,h⟩ := W.leaves hσ flow hr (op := op) (j := 0) (r := r) (m := m) (b := b) (E := E) (acc := acc) (l := fun i => zA.base+8*i) (rr := rr) later form mid h₀ h₁ t₀ t₁ pr le_rfl ok' (α := α) (β := β)
    (fun i hi a D => by
      obtain ⟨V,h1,h2⟩ := columns (z := zA) (m := m) (j := 0) hσ flow D hr (how := some (AsyncOp.mma dst (sh.id.m,sh.id.n))) (c8 i hi).2 (by rw [sA]) hi c7 (α := α) (by rw [sA]; exact hA) lt
      exact ⟨V,by rw [tensor_.2]; exact h1,fun r hr => h2 r (by omega)⟩)
    (fun i hi a D => hB i hi a D (c8 i hi).1) (z := z) (o := 0) c3 (by rw [Zone.start_one c1]; exact c2) (by omega) c9 (z₀ := z₀) (by
      split at h₀'
      · next h => rw [ite_eq_left h]; intro e he s hs; rw [wide c5]; have := h₀' e he s hs; unfold rung; rw [ite_eq_left hm]; exact this
      · next h => rw [ite_eq_right h]; exact h₀') hm
  exact ⟨w,fun e he s hs => ⟨(h e he s hs).1,fun T h1 h2 => by have := (h e he s hs).2 T h1 h2; rwa [wide c5] at this⟩⟩

/-- The rounded state times the keys, or the queries. -/
theorem Walked.predicted (W : σ.Walked t i n (Second.outputs ++ Second.update) at_) (hσ : σ.lines = scriptOf) (flow : σ.Flow) (hr : role (wp t) = .second) {I K Q : Mat} (lt : ∀ e y, I e y < 2^16)
    (hI : ∀ e < 128, ∀ y < 64, σ.Kept [.cell t.1 e (192+y)] (10000*n+5000) (State.two (I e (2*y)) (I e (2*y+1)))) (hK : σ.Rows t.1 .key n K) (hQ : σ.Rows t.1 .query n Q) :
    (∃ w : Mat, ∀ e < 128, ∀ s < 64, Product .tc 16 8 (I e) (K s) 0 (w e s) ∧ σ.Kept [.cell t.1 e (384+s)] (10000*n+100) (w e s)) ∧
    ∃ w : Mat, ∀ e < 128, ∀ s < 64, Product .tc 16 8 (I e) (Q s) 0 (w e s) ∧ σ.Kept [.cell t.1 e (128+s)] (10000*n+100) (w e s) := by
  constructor
  · obtain ⟨w,h⟩ := W.columned hσ flow hr (op := .ks) (sh := .tall) (dst := 384) (z := .solved) (zA := .rounded) (zB := .key) (r := 5) (m := 8) (b := 0) (E := 100) (ρ := 5000) (ρ' := 10000) (rr := fun i => Zone.key.start (n+0) + Contraction.offset i)
      (acc := fun i => i != 0) (fun _ => rfl) (fun _ => rfl) (fun a ha => by interval_cases a <;> exact ⟨_,rfl⟩) (p := 3) rfl rfl rfl rfl (by decide) (by decide) (by decide +kernel) (by decide +kernel) (α := I) (β := K) hI lt
      (fun i hi a D ok => upright (z := .key) (m := 8) (j := 0) hσ flow D hr ok rfl (by change 8192*(i/4)+8192 ≤ 16384; omega) hi hK) (z₀ := fun _ _ => 0) rfl
    exact ⟨w,fun e he s hs => ⟨(h e he s hs).1,(h e he s hs).2 _ (by omega) le_rfl⟩⟩
  · obtain ⟨w,h⟩ := W.columned hσ flow hr (op := .qs) (sh := .tall) (dst := 128) (z := .mixed) (zA := .rounded) (zB := .query) (r := 15) (m := 8) (b := 0) (E := 100) (ρ := 5000) (ρ' := 10000) (rr := fun i => Zone.query.start (n+0) + Contraction.offset i)
      (acc := fun i => i != 0) (fun _ => rfl) (fun _ => rfl) (fun a ha => by interval_cases a <;> exact ⟨_,rfl⟩) (p := 14) rfl rfl rfl rfl (by decide) (by decide) (by decide +kernel) (by decide +kernel) (α := I) (β := Q) hI lt
      (fun i hi a D ok => upright (z := .query) (m := 8) (j := 0) hσ flow D hr ok rfl (by change 8192*(i/4)+8192 ≤ 16384; omega) hi hQ) (z₀ := fun _ _ => 0) rfl
    exact ⟨w,fun e he s hs => ⟨(h e he s hs).1,(h e he s hs).2 _ (by omega) le_rfl⟩⟩

/-- The inverse times the residual. -/
theorem Walked.corrected (W : σ.Walked t i n (Second.outputs ++ Second.update) at_) (hσ : σ.lines = scriptOf) (flow : σ.Flow) (hr : role (wp t) = .second) {R A : Mat} (lt : ∀ e y, R e y < 2^16)
    (hR : ∀ i < 32, ∀ e < 128, σ.Kept [.cell t.1 e (448+i)] (10000*n+100) (State.two (R (2*i) e) (R (2*i+1) e))) (hA : ∀ r < 64, ∀ l < 64, σ.Kept (bytes t.1 2 (Zone.inverse.start n + entry r l)) (10000*n+5000) (A r l)) :
    ∃ w : Mat, ∀ e < 128, ∀ s < 64, Product .tc 16 4 (fun j => R j e) (A s) 0 (w e s) ∧ σ.Kept [.cell t.1 e (384+s)] (10000*n+300) (w e s) := by
  obtain ⟨w,h⟩ := W.columned hσ flow hr (op := .solve) (sh := .tall) (dst := 384) (z := .solved) (zA := .rest) (zB := .inverse) (r := 29) (m := 4) (b := 200) (E := 300) (ρ := 100) (ρ' := 100) (rr := fun i => Zone.inverse.start (n+0) + Contraction.offset i)
    (acc := fun i => i != 0) (fun _ => rfl) (fun _ => rfl) (fun a ha => by interval_cases a <;> exact ⟨_,rfl⟩) (p := 27) rfl rfl rfl rfl (by decide) (by decide) (by decide +kernel) (by decide +kernel) (α := fun e j => R j e) (β := A) (fun e he y hy => hR y hy e he) (fun e y => lt y e)
    (fun i hi a D ok => upright (z := .inverse) (m := 4) (j := 0) hσ flow D hr ok rfl (by change 8192*(i/4)+8192 ≤ 8192; omega) hi hA) (z₀ := fun _ _ => 0) rfl
  exact ⟨w,fun e he s hs => ⟨(h e he s hs).1,(h e he s hs).2 _ (by omega) le_rfl⟩⟩

/-- The weights times the correction, added to the scaled query products. -/
theorem Walked.answered (W : σ.Walked t i n (Second.outputs ++ Second.update) at_) (hσ : σ.lines = scriptOf) (flow : σ.Flow) (hr : role (wp t) = .second) {X M I : Mat} (lt : ∀ e y, X e y < 2^16)
    (hX : ∀ i < 32, ∀ e < 128, σ.Kept [.cell t.1 e (448+i)] (10000*n+300) (State.two (X (2*i) e) (X (2*i+1) e))) (hM : ∀ r < 64, ∀ l < 64, σ.Kept (bytes t.1 2 (Zone.weights.start n + entry r l)) (10000*n+5000) (M r l))
    (hI : ∀ i < 64, ∀ e < 128, σ.Kept [.cell t.1 e (128+i)] (10000*n+230) (I i e)) :
    ∃ w : Mat, ∀ e < 128, ∀ s < 64, Product .tc 16 4 (fun j => X j e) (M s) (I s e) (w e s) ∧ σ.Kept [.cell t.1 e (128+s)] (10000*n+300) (w e s) := by
  obtain ⟨w,h⟩ := W.columned hσ flow hr (op := .output) (sh := .tall) (dst := 128) (z := .mixed) (zA := .rest) (zB := .weights) (r := 39) (m := 4) (b := 200) (E := 300) (ρ := 300) (ρ' := 300) (rr := fun i => Zone.weights.start (n+0) + Contraction.offset i)
    (acc := fun _ => true) (fun _ => rfl) (fun _ => rfl) (fun a ha => by interval_cases a <;> exact ⟨_,rfl⟩) (p := 37) rfl rfl rfl rfl (by decide) (by decide) (by decide +kernel) (by decide +kernel) (α := fun e j => X j e) (β := M) (fun e he y hy => hX y hy e he) (fun e y => lt y e)
    (fun i hi a D ok => upright (z := .weights) (m := 4) (j := 0) hσ flow D hr ok rfl (by change 8192*(i/4)+8192 ≤ 8192; omega) hi hM) (z₀ := fun e s => I s e) (by
      simp only [ite_true]
      intro e he s hs
      have hs : s < 64 := hs
      have he : e < 128 := he
      refine (hI s hs e he).still (z := .mixed) (R := ((0,32),0,64)) (ρ' := 240) (c := t.1) hσ (fun l hl => ?_) (by decide +kernel) (by decide) (by omega) (by omega)
      obtain rfl := List.mem_singleton.mp hl
      exact ⟨e,s,by unfold Zone.loc; rw [Zone.start_one rfl]; rfl,⟨⟨Nat.zero_le _,Nat.mod_lt _ (by decide)⟩,Nat.zero_le _,hs⟩,he,hs⟩)
  exact ⟨w,fun e he s hs => ⟨(h e he s hs).1,(h e he s hs).2 _ (by omega) le_rfl⟩⟩

/-- The keys times the decayed correction, added to the decayed state. -/
theorem Walked.updated (W : σ.Walked t i n (Second.outputs ++ Second.update) at_) (hσ : σ.lines = scriptOf) (flow : σ.Flow) (hr : role (wp t) = .second) {D K Z : Mat} (lt : ∀ e y, D e y < 2^16)
    (hD : ∀ i < 32, ∀ e < 128, σ.Kept [.cell t.1 e (480+i)] (10000*n+5000) (State.two (D (2*i) e) (D (2*i+1) e))) (hK : σ.Rows t.1 .key n K)
    (hZ : ∀ e < 128, ∀ s < 128, σ.Kept [.cell t.1 e s] (10000*n+5000) (Z e s)) :
    ∃ w : Mat, ∀ e < 128, ∀ s < 128, Product .tc 16 4 (fun j => D j e) (fun j => K j s) (Z e s) (w e s) ∧ σ.Kept [.cell t.1 e s] (10000*n+10000) (w e s) := by
  obtain ⟨w,h⟩ := W.columned hσ flow hr (op := .state) (sh := .update) (dst := 0) (z := .state) (zA := .decayed) (zB := .key) (r := 47) (m := 4) (b := 5000) (E := 10000) (ρ := 5000) (ρ' := 10000) (rr := fun i => Zone.key.start (n+0) + 2048*i)
    (acc := fun _ => true) (fun _ => rfl) (fun _ => rfl) (fun a ha => by interval_cases a <;> exact ⟨_,rfl⟩) (p := 46) rfl rfl rfl rfl (by decide) (by decide) (by decide +kernel) (by decide +kernel) (α := fun e j => D j e) (β := fun s j => K j s) (fun e he y hy => hD y hy e he) (fun e y => lt y e)
    (fun i hi a D ok => turned (z := .key) (j := 0) hσ flow D hr ok rfl hi rfl hK) (z₀ := Z) (by
      simp only [ite_true]
      intro e he s hs
      have hs : s < 128 := hs
      have he : e < 128 := he
      rw [Nat.zero_add]
      refine (hZ e he s hs).still (z := .state) (R := ((0,32),0,128)) (ρ' := 5048) (c := t.1) hσ (fun l hl => ?_) (by decide +kernel) (by decide) (by omega) (by omega)
      obtain rfl := List.mem_singleton.mp hl
      exact ⟨e,s,by unfold Zone.loc; rw [Zone.start_one rfl]; change _ = Loc.cell _ _ (0+s); rw [Nat.zero_add],⟨⟨Nat.zero_le _,Nat.mod_lt _ (by decide)⟩,Nat.zero_le _,hs⟩,he,hs⟩)
  refine ⟨w,fun e he s hs => ⟨(h e he s hs).1,?_⟩⟩
  have := (h e he s hs).2 _ (by omega) le_rfl
  rwa [Nat.zero_add] at this

end Scene
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Scene.Walked.predicted
#print axioms Lachesis.GatedDelta.Scene.Walked.corrected
#print axioms Lachesis.GatedDelta.Scene.Walked.answered
#print axioms Lachesis.GatedDelta.Scene.Walked.updated
