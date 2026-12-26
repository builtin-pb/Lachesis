import Kernels.GemmFp4.DirectStage
import Proofs.Kit.TensorSeparation

/-! # The box sent to the output for each strip -/
namespace Lachesis.GemmFp4.Stage
open Front Static Warp
open Flow (Took State)
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {t t' : Thread ℓ} {V V' m n : Nat}
  {r : StepOut Loc}

/-- The tile's element of the output that a strip's box begins with. -/
def corner (ℓ : KLaunch) (t : Thread ℓ) (V : Nat) : Nat × Nat :=
  (256 * (tileOf ℓ (pair t) (V/8) / high ℓ % wide ℓ) + 32 * strip (V/8) (V%8),256 * (tileOf ℓ (pair t) (V/8) % high ℓ) + 128 * rank t)

/-- Byte `w` of element `(y,x)` of the output. -/
noncomputable def element (ℓ : KLaunch) (x y w : Nat) : Nat := tensor ℓ text.program 10 + (2 * (x + y * N ℓ) + w)

/-- An address of a copy's box is of an element of the strip in the output. -/
structure Within (t : Thread ℓ) (V n : Nat) : Prop where
  made : ∃ x y w, w < 2 ∧ x < N ℓ ∧ y < M ℓ ∧ (corner ℓ t V).1 ≤ x ∧ x < (corner ℓ t V).1 + 32 ∧ (corner ℓ t V).2 ≤ y ∧ y < (corner ℓ t V).2 + 128 ∧
    n = element ℓ x y w

theorem corner_small (h : Contract ℓ text.program) (t : Thread ℓ) (V : Nat) : (corner ℓ t V).1 < 2^31 ∧ (corner ℓ t V).1 % 32 = 0 ∧ (corner ℓ t V).2 < 2^31 := by
  have row : tileOf ℓ (pair t) (V/8) % high ℓ < high ℓ := Nat.mod_lt _ (by have := h.sizes; unfold high tiles; omega)
  have col : tileOf ℓ (pair t) (V/8) / high ℓ % wide ℓ < wide ℓ := Nat.mod_lt _ (by have := h.sizes; unfold wide tiles; omega)
  have := h.sizes; have := h.small; have := rank_lt t
  have s : strip (V/8) (V%8) < 8 := by unfold strip; split <;> omega
  unfold corner
  dsimp only
  generalize tileOf ℓ (pair t) (V/8) % high ℓ = a at row ⊢
  generalize tileOf ℓ (pair t) (V/8) / high ℓ % wide ℓ = b at col ⊢
  unfold high tiles at row; unfold wide tiles at col
  omega

/-- The record of a copy of stage `i` to a box of the output: from its bytes `ls` in the stage to the elements `ld`. -/
theorem _root_.Lachesis.GemmFp4.Contract.shipped (h : Contract ℓ text.program) {i cx cy : Nat} (hi : i < 4) {s z : State} (run : Took ((ℓ.prog text.program).env t) s
      (.cpBulk (.sp .global) (.sp .shared) (.imm 4398049394688) (.imm (place (rank t) (stagedAt i))) (.tile [[.imm cx,.imm cy]]) none none false) r z) :
    ∃ ps ls ld x, (output (tensor ℓ text.program 10) (M ℓ) (N ℓ)).bytes [toInt 32 cx,toInt 32 cy] (place (rank t) (stagedAt i)) = some ps ∧
      ls = (ps.filterMap fun p => p.1.map fun _ => p.2).map (fun a => octet t.1 (a - place (rank t) 0)) ∧
      (ps.filterMap (·.1)).mapM (ℓ.allocLoc 1) = some ld ∧ r = storeRec ls ld x ∧ ∀ l ∈ ls, ∃ j < 8192, l = octet t.1 (stagedAt i + j) := by
  have look := h.maps'.2.2.2.2
  have st : stagedAt i % 512 = 0 ∧ stagedAt i + 8192 ≤ 228352 := by unfold stagedAt; omega
  obtain ⟨_,_,step⟩ := run
  obtain ⟨map,ps,ls,ld,x,hm,hps,hs,hd,rfl,_⟩ := step_cpTileStore (by change (ℓ.maps.lookup 4398049394688).isSome; rw [look]; rfl) step
  obtain rfl := Option.some.inj (look.symm.trans hm)
  replace hps : (output (tensor ℓ text.program 10) (M ℓ) (N ℓ)).bytes [toInt 32 cx,toInt 32 cy] (place (rank t) (stagedAt i)) = some ps := hps
  have at_ {a : Nat} (ha : a ∈ ps.filterMap fun p => p.1.map fun _ => p.2) : ∃ j < 8192, a = place (rank t) (stagedAt i) + j := by
    obtain ⟨p,hp,e⟩ := List.mem_filterMap.mp ha
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨j,hj,rfl⟩ := ((output_lays (by unfold place stagedAt; omega)).mem hps).mp hp
    exact ⟨j,hj,rfl⟩
  have off (j : Nat) : place (rank t) (stagedAt i) + j - place (rank t) 0 = stagedAt i + j := by unfold place; omega
  refine ⟨ps,ls,ld,x,hps,?_,?_,rfl,fun l hl => ?_⟩
  · refine Option.some.inj (hs.symm.trans (mapM_some fun a ha => ?_))
    obtain ⟨j,hj,rfl⟩ := at_ ha
    change ((ℓ.prog text.program).env t).locate (.sp .shared) 1 _ = _
    rw [off,place_add,h.located .own (by omega) (Nat.mod_one _) (Nat.mod_one _)]
  · rw [show ((ℓ.prog text.program).env t).locate (.sp .global) 1 = ℓ.allocLoc 1 from funext output_loc] at hd
    exact hd
  · obtain ⟨a,ha,e⟩ := mapM_mem hs l hl
    obtain ⟨j,hj,rfl⟩ := at_ ha
    change ((ℓ.prog text.program).env t).locate (.sp .shared) 1 _ = _ at e
    rw [place_add,h.located .own (by omega) (Nat.mod_one _) (Nat.mod_one _)] at e
    exact ⟨j,hj,(Option.some.inj e).symm⟩

/-- A lane's record at the copy: from the bytes `ls` of the stage to the elements `ld`, both listed by the box. -/
theorem _root_.Lachesis.GemmFp4.Did.shipped (h : Contract ℓ text.program) (D : Did runs t (strips V 830) m r) : ∃ ps ls ld x, (output (tensor ℓ text.program 10) (M ℓ) (N ℓ)).bytes
      [toInt 32 (corner ℓ t V).1,toInt 32 (corner ℓ t V).2] (place (rank t) (stagedAt (V % 4))) = some ps ∧
    ls = (ps.filterMap fun p => p.1.map fun _ => p.2).map (fun a => octet t.1 (a - place (rank t) 0)) ∧
    (ps.filterMap (·.1)).mapM (ℓ.allocLoc 1) = some ld ∧ r = storeRec ls ld x ∧
    (∀ l ∈ ls, ∃ j < 8192, l = octet t.1 (stagedAt (V % 4) + j)) ∧ ∀ l ∈ ld, ∃ n, Within t V n ∧ ℓ.allocLoc 1 n = some l := by
  obtain ⟨s,z,run⟩ := D.took
  have call : ∀ x, callAt t (strips V 830) x = .cpBulk (.sp .global) (.sp .shared) (.imm 4398049394688) (.imm (place (rank t) (stagedAt (V % 8 % 4))))
      (.tile [[.imm (corner ℓ t V).1,.imm (corner ℓ t V).2]]) none none false := fun _ => rfl
  rw [call,show V % 8 % 4 = V % 4 by omega] at run
  obtain ⟨ps,ls,ld,x,hps,hls,hld,rfl,stage⟩ := h.shipped (Nat.mod_lt _ (by decide)) run
  refine ⟨ps,ls,ld,x,hps,hls,hld,rfl,stage,fun l hl => ?_⟩
  obtain ⟨n,hn,e⟩ := mapM_mem hld l hl
  obtain ⟨⟨g,u⟩,hp,rfl⟩ := List.mem_filterMap.mp hn
  obtain ⟨sx,_,sy⟩ := corner_small h t V
  refine ⟨n,?_,e⟩
  obtain ⟨_,ds,w,hw,bound,near,eq⟩ := Tmap.byte_digits (a0 := ⟨N ℓ,2,32,1⟩) rfl hps hp
  change Fin 2 → Nat at ds
  have num {x : Nat} (hx : x < 2^31) : toInt 32 x = x := by unfold toInt; rw [Nat.mod_eq_of_lt (by omega),ite_eq_left (by omega)]
  have n0 := near (0 : Fin 2) (x := toInt 32 (corner ℓ t V).1 / ((1 : Nat) : Int)) rfl
  have n1 := near (1 : Fin 2) (x := toInt 32 (corner ℓ t V).2) rfl
  rw [Nat.cast_one,Int.ediv_one,num sx] at n0
  rw [num sy] at n1
  refine ⟨ds 0,ds 1,w,hw,bound (0 : Fin 2),bound (1 : Fin 2),Int.ofNat_le.mp n0.1,?_,Int.ofNat_le.mp n1.1,?_,?_⟩
  · have : (ds 0 : Int) < (corner ℓ t V).1 + (32 : Nat) := n0.2; omega
  · have : (ds 1 : Int) < (corner ℓ t V).2 + (128 : Nat) := n1.2; omega
  · rw [eq]
    change tensor ℓ text.program 10 + (ds 0 * 2 + (ds 1 * (2 * N ℓ) + 0)) + w = _
    unfold element
    rw [Nat.mul_left_comm (ds 1)]
    omega

private theorem digit {D a b x y : Nat} (hx : D * a ≤ x ∧ x < D * a + D) (hy : D * b ≤ y ∧ y < D * b + D) (e : x = y) : a = b := by
  subst e
  rcases Nat.lt_trichotomy a b with lt | rfl | gt
  · have := Nat.mul_le_mul_left D (show a+1 ≤ b from lt); rw [Nat.mul_succ] at this; omega
  · rfl
  · have := Nat.mul_le_mul_left D (show b+1 ≤ a from gt); rw [Nat.mul_succ] at this; omega

/-- **An element's address tells the CTA and the strip that write it.** -/
theorem element_one (h : Contract ℓ text.program) (hV : V < 8 * turns ℓ (pair t)) (hV' : V' < 8 * turns ℓ (pair t')) (a : Within t V n) (b : Within t' V' n) :
    t.1.val = t'.1.val ∧ V = V' := by
  obtain ⟨x,y,w,hw,hx,_,x1,x2,y1,y2,e⟩ := a.made
  obtain ⟨x',y',w',hw',hx',_,x1',x2',y1',y2',e'⟩ := b.made
  rw [e] at e'
  have same : x + y * N ℓ = x' + y' * N ℓ := by unfold element at e'; omega
  have yy : y = y' := digit (D := N ℓ) (x := x + y * N ℓ) (y := x' + y' * N ℓ) (by rw [Nat.mul_comm (N ℓ)]; omega) (by rw [Nat.mul_comm (N ℓ)]; omega) same
  subst yy
  have xx : x = x' := by omega
  subst xx
  have rl := rank_lt t; have rl' := rank_lt t'
  have s : strip (V/8) (V%8) < 8 := by unfold strip; split <;> omega
  have s' : strip (V'/8) (V'%8) < 8 := by unfold strip; split <;> omega
  have near := h.pair_lt t; have near' := h.pair_lt t'
  have lt := (Role.turn_iff (ℓ := ℓ) (i := V/8) near).mp (by omega)
  have lt' := (Role.turn_iff (ℓ := ℓ) (i := V'/8) near').mp (by omega)
  have w0 : 0 < wide ℓ := by have := h.sizes; unfold wide tiles; omega
  have h0 : 0 < high ℓ := by have := h.sizes; unfold high tiles; omega
  have col {a : Nat} (lt : a < count ℓ) : a / high ℓ % wide ℓ = a / high ℓ := Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul lt)
  have whole (a : Nat) := Nat.div_add_mod a (high ℓ)
  unfold corner at x1 x2 y1 y2 x1' x2' y1' y2'
  dsimp only at x1 x2 y1 y2 x1' x2' y1' y2'
  rw [col lt] at x1 x2
  rw [col lt'] at x1' x2'
  have w1 := whole (tileOf ℓ (pair t) (V/8)); have w2 := whole (tileOf ℓ (pair t') (V'/8))
  generalize ea : tileOf ℓ (pair t) (V/8) = a at *
  generalize eb : tileOf ℓ (pair t') (V'/8) = b at *
  obtain ⟨c1,c2,c3,c4⟩ : a / high ℓ = b / high ℓ ∧ strip (V/8) (V%8) = strip (V'/8) (V'%8) ∧ a % high ℓ = b % high ℓ ∧ rank t = rank t' := by omega
  have tile : a = b := by rw [← w1,← w2,c1,c3]
  subst tile
  have turn : pair t = pair t' ∧ V/8 = V'/8 := by
    unfold tileOf at ea eb
    have q : V/8 = V'/8 := digit (D := crowd ℓ) (x := pair t + V/8 * crowd ℓ) (y := pair t' + V'/8 * crowd ℓ)
      (by rw [Nat.mul_comm (crowd ℓ)]; omega) (by rw [Nat.mul_comm (crowd ℓ)]; omega) (ea.trans eb.symm)
    rw [q] at ea; exact ⟨by omega,q⟩
  refine ⟨by rw [← own_eq t,← own_eq t',turn.1,c4],?_⟩
  have := turn.2
  rw [this] at c2
  unfold strip at c2
  split at c2 <;> omega

end Lachesis.GemmFp4.Stage
