import Kernels.GemmFp4.Copies
import Kernels.GemmFp4.Boxes
import Proofs.Kit.TensorSeparation

/-! # Every tensor copy has a step

A box fills its stretch of shared memory, and what it reads or writes inside its tensor is allocated. -/
namespace Lachesis.GemmFp4
open Front Static Flow

/-! ## The bytes of the tensors -/

variable {base rows K M N n q sh : Nat} {cs : List Int} {ps : List (Option Nat × Nat)}

/-- What the boxes of the three maps leave in shared memory. -/
theorem numbers_lays (al : sh % 1024 = 0) : Lays (numbers base rows K) cs sh 16384 (boxByte (numbers base rows K) 1 8 cs) :=
  lays (a := ⟨K / 2,1,128,1⟩) rfl (by simp [Tmap.pitch,numbers,taken]) ⟨rfl,by simp [numbers],by decide,le_rfl⟩ al (by simp [numbers,taken]) (by decide)
theorem factors_lays (al : sh % 128 = 0) : Lays (factors base rows K) cs sh 2048 (boxByte (factors base rows K) 2 1 cs) :=
  lays (a := ⟨256,2,256,1⟩) rfl (by simp [Tmap.pitch,factors,taken]) ⟨rfl,by simp [factors],by decide,by decide⟩ al (by simp [factors,taken]) (by decide)
theorem output_lays (al : sh % 512 = 0) : Lays (output base M N) cs sh 8192 (boxByte (output base M N) 2 4 cs) :=
  lays (a := ⟨N,2,32,1⟩) rfl (by simp [Tmap.pitch,output,taken]) ⟨rfl,by simp [output],by decide,by decide⟩ al (by simp [output,taken]) (by decide)

/-- A byte inside the tensor, or none. -/
theorem ite_map {p q : Prop} [Decidable p] [Decidable q] {a b c : Nat} (h : p ↔ q) (e : q → a + b = c) :
    (if p then some a else none).map (· + b) = if q then some c else none := by
  by_cases hq : q
  · rw [ite_eq_left (h.mpr hq),ite_eq_left hq,Option.map_some,e hq]
  · rw [ite_eq_right (h.not.mpr hq),ite_eq_right hq]; rfl

private theorem fold {d r w : Nat} (hd : d < r) : d * w + w ≤ r * w := by
  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hd

theorem numbers_byte (hb : (numbers base rows K).bytes cs sh = some ps) (hn : (some n,q) ∈ ps) : ∃ j < rows * (K / 2), n = base + j := by
  obtain ⟨_,ds,w,hw,bound,_,eq⟩ := Tmap.byte_digits (a0 := ⟨K / 2,1,128,1⟩) rfl hb hn
  change Fin 2 → Nat at ds
  have b0 : ds 0 < K / 2 := bound (0 : Fin 2)
  have b1 : ds 1 < rows := bound (1 : Fin 2)
  have z : w = 0 := Nat.lt_one_iff.mp hw
  have := fold (w := K / 2) b1
  refine ⟨ds 1 * (K / 2) + ds 0,by omega,?_⟩
  rw [eq,z]
  change base + (ds 0 * 1 + (ds 1 * (K / 2) + 0)) + 0 = _
  omega

theorem factors_byte (hb : (factors base rows K).bytes cs sh = some ps) (hn : (some n,q) ∈ ps) :
    ∃ j < 512 * (tiles rows 128 * tiles K 64), n = base + j := by
  obtain ⟨_,ds,w,hw,bound,_,eq⟩ := Tmap.byte_digits (a0 := ⟨256,2,256,1⟩) rfl hb hn
  change Fin 3 → Nat at ds
  have b0 : ds 0 < 256 := bound (0 : Fin 3)
  have b1 : ds 1 < tiles K 64 := bound (1 : Fin 3)
  have b2 : ds 2 < tiles rows 128 := bound (2 : Fin 3)
  replace hw : w < 2 := hw
  have := fold (w := tiles K 64) b2
  refine ⟨512 * (ds 2 * tiles K 64) + 512 * ds 1 + (ds 0 * 2 + w),by omega,?_⟩
  rw [eq]
  change base + (ds 0 * 2 + (ds 1 * 512 + (ds 2 * (512 * tiles K 64) + 0))) + w = _
  rw [Nat.mul_left_comm (ds 2)]
  omega

theorem output_byte (hb : (output base M N).bytes cs sh = some ps) (hn : (some n,q) ∈ ps) : ∃ j < 2 * M * N, n = base + j := by
  obtain ⟨_,ds,w,hw,bound,_,eq⟩ := Tmap.byte_digits (a0 := ⟨N,2,32,1⟩) rfl hb hn
  change Fin 2 → Nat at ds
  have b0 : ds 0 < N := bound (0 : Fin 2)
  have b1 : ds 1 < M := bound (1 : Fin 2)
  replace hw : w < 2 := hw
  have := fold (w := N) b1
  refine ⟨2 * (ds 1 * N) + (ds 0 * 2 + w),by rw [Nat.mul_assoc]; omega,?_⟩
  rw [eq]
  change base + (ds 0 * 2 + (ds 1 * (2 * N) + 0)) + w = _
  rw [Nat.mul_left_comm (ds 1)]
  omega

/-! ## The copies -/

variable {ℓ : KLaunch} {t : Thread ℓ} {s : State}

theorem imms {L : Type} {e : Env Nat L} (xs : List Nat) : (xs.map Src.imm).mapM (s.val e) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [TState.val,ih]

set_option maxRecDepth 100000 in
/-- The maps' addresses in the text are the parameters'. -/
theorem params : param text.program 2 = 4398047297536 ∧ param text.program 4 = 4398047821824 ∧ param text.program 6 = 4398048346112 ∧
    param text.program 8 = 4398048870400 ∧ param text.program 10 = 4398049394688 := by
  exact ⟨by by_reduction,by by_reduction,by by_reduction,by by_reduction,by by_reduction⟩


private theorem global {al n : Nat} (ok : (ℓ.allocLoc al n).isSome) :
    (((ℓ.prog text.program).env t).locate (.sp .global) al n).isSome := by
  change (ℓ.locate text.program t.1 t.2 (.sp .global) al n).isSome
  simp only [KLaunch.locate]
  split <;> first | rfl | exact ok

theorem origin (ha : ℓ.Admits text.program) {a : Nat} {m : Tmap} (look : ℓ.maps.lookup a = some m) : m.Ok ∧ m.base % 16 = 0 ∧
    (((ℓ.prog text.program).env t).locate (.sp .global) 16 m.base).isSome := by
  obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp look
  have ok := ha.maps (a,m) (by rw [eq]; simp)
  have at_ := Tmap.allocated (m := m) ok.2.2
  refine ⟨ok.1,?_,global at_⟩
  by_contra no
  rw [KLaunch.allocLoc,ite_eq_right no] at at_; cases at_

/-- The completion word a paired copy signals: in the CTA of the destination's pair whose parity is the operand's. -/
theorem signalled {L : Type} {e : Env Nat L} {d : Win × (Nat → Option Nat)} {m b c p q : Nat} (there : d.1 = .cluster) (go : d.2 m = some b)
    (hb : e.rank b = some p) (hm : e.rank m = some q) (back : e.mapa b (Lachesis.route true p q) = some c) (ok : (e.mbar .cluster c).isSome) :
    ((do let b ← d.2 m
         if true then e.mapa b (Lachesis.route true (← e.rank b) (← e.rank m)) else pure b).bind (e.mbar d.1)).isSome := by
  simpa [there,go,hb,hm,back] using ok

theorem homed {L : Type} {e : Env Nat L} {x m p q : Nat} (hx : e.rank x = some p) (hm : e.rank m = some q) (same : Lachesis.route true p q = q) :
    (do pure (Lachesis.route true (← e.rank x) (← e.rank m)) : Option Nat) = e.rank m := by simp [hx,hm,same]

/-- A load of a box has a step where the box fits a buffer and the tensor's bytes are there. -/
theorem Contract.loading (h : Contract ℓ text.program) (ha : ℓ.Admits text.program) {i dst a total : Nat} {m : Tmap} {tile : List Nat} {f : Nat → Option Nat} (hi : i < 5) (look : ℓ.maps.lookup a = some m) (plain : m.im2col = none) (flat : m.pad = 0)
    (al : dst % 128 = 0) (hi' : dst + total ≤ 228352) (some' : ∃ ps, m.bytes (tile.map (toInt 32)) (place (rank t) dst) = some ps)
    (box : Lays m (tile.map (toInt 32)) (place (rank t) dst) total f) (pos : 0 < total)
    (held : ∀ sh ps, m.bytes (tile.map (toInt 32)) sh = some ps → ∀ n q, (some n,q) ∈ ps →
      (((ℓ.prog text.program).env t).locate (.sp .global) 1 n).isSome) :
    Can ((ℓ.prog text.program).env t) s (load (rank t) i dst a tile) := by
  obtain ⟨ps,hps⟩ := some'
  have r := rank_lt t
  have f : full' i < 228352 := by unfold full'; omega
  have lands (d) (hd : d ∈ ((ℓ.prog text.program).env t).dests .cluster (some (2 - rank t))) {r' o : Nat} (hr : r' < 2) (ho : o < 228352) :
      d.1 = .cluster ∧ d.2 (place r' o) = some (place (1 - rank t) o) := by
    have := List.mem_map_of_mem (f := fun d : Win × (Nat → Option Nat) => (d.1,d.2 (place r' o))) hd
    rw [h.across hr ho] at this
    simpa using this
  have some' : ((ℓ.prog text.program).env t).dests .cluster (some (2 - rank t)) ≠ [] := by
    have r := rank_lt t
    rw [Env.dests, Ne, List.map_eq_nil_iff]; interval_cases rank t <;> decide
  refine loads (some' := some') (x := place (rank t) dst) (y := a) (m := place 0 (full' i)) (mask := some (2 - rank t)) (cv := tile) (ps := ps)
    rfl rfl rfl rfl (imms tile) (homed (h.ranked r (by omega)) (h.ranked (by decide) f) (by simp only [Lachesis.route,ite_true]; omega))
    look (origin ha look).2.2 plain flat ?_ hps (fun p hp n e => ?_) fun d hd => ?_
  · rw [h.located (.pair _ r) (by omega) (by decide) al]; rfl
  · obtain ⟨g,q⟩ := p; cases e; exact held _ _ hps _ _ hp
  refine ⟨fun p hp => ?_,?_⟩
  · obtain ⟨j,hj,rfl⟩ := (box.mem hps).mp hp
    dsimp only
    rw [place_add,(lands d hd r (by omega)).1,(lands d hd r (by omega)).2,Option.bind_some,
      h.located (.pair _ (by omega)) (by omega) (Nat.mod_one _) (Nat.mod_one _)]; rfl
  obtain ⟨w,g⟩ := lands d hd (r' := 0) (by decide) f
  refine signalled w g (h.ranked (by omega) f) (h.ranked (by decide) f) (c := place 0 (full' i))
    (by rw [show Lachesis.route true (1 - rank t) 0 = 0 by simp only [Lachesis.route,ite_true]; omega]; exact h.mapa (by omega) (by decide) f) ?_
  rw [h.mbar (.pair _ (by decide)) (by unfold full'; omega) (by unfold full'; omega)]; rfl

/-- The loads of the numbers and of the factors, whatever the tile. -/
theorem Contract.numbers_load (h : Contract ℓ text.program) (ha : ℓ.Admits text.program) {i dst a rows x y b : Nat} (hi : i < 5)
    (look : ℓ.maps.lookup a = some (numbers b rows (GemmFp4.K ℓ))) (held : ∀ j < rows * (GemmFp4.K ℓ / 2), (ℓ.allocLoc 1 (b+j)).isSome) (al : dst % 1024 = 0)
    (hx : x % 32 = 0) (hi' : dst + 16384 ≤ 228352) : Can ((ℓ.prog text.program).env t) s (load (rank t) i dst a [x,y]) := by
  obtain ⟨ok,b16,_⟩ := origin (t := t) ha look
  refine h.loading ha (total := 16384) hi look rfl rfl (by omega) hi' (bytes_some (a := ⟨GemmFp4.K ℓ / 2,1,128,1⟩) rfl ok rfl ?_ rfl ?_) (numbers_lays (by unfold place; omega))
    (by decide) fun sh ps e n q hn => ?_
  · have hx : toInt 32 x % 32 = 0 := by unfold toInt; split <;> omega
    change toInt 32 x % ((2 : Nat) : Int) = 0; omega
  · obtain ⟨z,hz⟩ : ∃ z : Int, ((GemmFp4.K ℓ / 2 : Nat) : Int) = 16 * z := ⟨(GemmFp4.K ℓ / 32 : Nat),by have := h.sizes.2.2.2.2.2; omega⟩
    have hx : toInt 32 x % 32 = 0 := by unfold toInt; split <;> omega
    change ((b : Int) + (toInt 32 x / ((2 : Nat) : Int) * ((1 : Nat) : Int) + (toInt 32 y * ((GemmFp4.K ℓ / 2 : Nat) : Int) + 0))) % 16 = 0
    replace b16 : b % 16 = 0 := b16
    rw [hz,show toInt 32 y * (16 * z) = 16 * (toInt 32 y * z) by ring]; omega
  obtain ⟨j,hj,rfl⟩ := numbers_byte e hn
  exact global (held j hj)

theorem Contract.factors_load (h : Contract ℓ text.program) (ha : ℓ.Admits text.program) {i dst a rows y z b : Nat} (hi : i < 5)
    (look : ℓ.maps.lookup a = some (factors b rows (GemmFp4.K ℓ))) (held : ∀ j < 512 * (tiles rows 128 * tiles (GemmFp4.K ℓ) 64), (ℓ.allocLoc 1 (b+j)).isSome)
    (al : dst % 128 = 0) (hi' : dst + 2048 ≤ 228352) : Can ((ℓ.prog text.program).env t) s (load (rank t) i dst a [0,y,z]) := by
  obtain ⟨ok,b16,_⟩ := origin (t := t) ha look
  refine h.loading ha (total := 2048) hi look rfl rfl al hi' (bytes_some (a := ⟨256,2,256,1⟩) rfl ok rfl (Int.emod_one _) rfl ?_) (factors_lays (by unfold place; omega))
    (by decide) fun sh ps e n q hn => ?_
  · change ((b : Int) + (toInt 32 0 / ((1 : Nat) : Int) * ((2 : Nat) : Int) + (toInt 32 y * ((512 : Nat) : Int) + (toInt 32 z * ((512 * tiles (GemmFp4.K ℓ) 64 : Nat) : Int) + 0)))) % 16 = 0
    replace b16 : b % 16 = 0 := b16
    have : toInt 32 0 / ((1 : Nat) : Int) = 0 := by decide
    rw [this,Nat.cast_mul,show toInt 32 z * (((512 : Nat) : Int) * (tiles (GemmFp4.K ℓ) 64 : Nat)) = 512 * (toInt 32 z * (tiles (GemmFp4.K ℓ) 64 : Nat)) by push_cast; ring]; omega
  obtain ⟨j,hj,rfl⟩ := factors_byte e hn
  exact global (held j hj)

/-- The store of a strip of the tile's half from a stage. -/
theorem Contract.store (h : Contract ℓ text.program) (ha : ℓ.Admits text.program) {i x y : Nat} (hi : i < 4) (hx : x < 2^31) (hx' : x % 8 = 0) (hy : y < 2^31) :
    Can ((ℓ.prog text.program).env t) s (.cpBulk (.sp .global) (.sp .shared) (.imm 4398049394688) (.imm (place (rank t) (stagedAt i)))
      (.tile [[.imm x,.imm y]]) none none false) := by
  have look := h.maps.2.2.2.2.2
  rw [params.2.2.2.2] at look
  obtain ⟨ok,b16,origin⟩ := origin (t := t) ha look
  have small {n : Nat} (hn : n < 2^31) : toInt 32 n = n := by
    unfold toInt; rw [Nat.mod_eq_of_lt (by omega),ite_eq_left (by omega)]
  have st : stagedAt i % 512 = 0 ∧ stagedAt i + 8192 ≤ 228352 := by unfold stagedAt; omega
  obtain ⟨ps,box⟩ := bytes_some (sh := place (rank t) (stagedAt i)) (cs := [toInt 32 x,toInt 32 y]) (a := ⟨N ℓ,2,32,1⟩) rfl ok rfl (Int.emod_one _) rfl (by
    obtain ⟨z,hz⟩ : ∃ z : Int, ((2 * N ℓ : Nat) : Int) = 16 * z := ⟨(N ℓ / 8 : Nat),by have := h.sizes.2.2.2.1; omega⟩
    change ((tensor ℓ text.program 10 : Int) + (toInt 32 x / ((1 : Nat) : Int) * ((2 : Nat) : Int) + (toInt 32 y * ((2 * N ℓ : Nat) : Int) + 0))) % 16 = 0
    replace b16 : tensor ℓ text.program 10 % 16 = 0 := b16
    rw [hz,show toInt 32 y * (16 * z) = 16 * (toInt 32 y * z) by ring,small hx,Nat.cast_one,Int.ediv_one]; omega)
  refine stores rfl rfl (cv := [x,y]) (imms [x,y]) look origin rfl rfl ?_ ?_ ?_ box (fun p hp => ?_) ?_
  · rw [h.located .own (by omega) (by decide) (by omega)]; rfl
  · simp [small hx,small hy]
  · -- `N` is a multiple of 8, so a strip's rows end on 16 bytes.
    have := h.sizes.2.2.2.1
    change decide (min (N ℓ - (toInt 32 x / ((1 : Nat) : Int)).toNat) 32 * 2 % 16 = 0) = true
    rw [small hx,Nat.cast_one,Int.ediv_one,Int.toNat_natCast,decide_eq_true_eq]; omega
  · obtain ⟨j,hj,rfl⟩ := ((output_lays (sh := place (rank t) (stagedAt i)) (by unfold place; omega)).mem box).mp hp
    dsimp only
    rw [place_add,h.located .own (by omega) (Nat.mod_one _) (Nat.mod_one _)]; rfl
  rintro ⟨g,q⟩ hp n e
  cases e
  obtain ⟨j,hj,rfl⟩ := output_byte box hp
  exact global (h.room j hj)

end Lachesis.GemmFp4
