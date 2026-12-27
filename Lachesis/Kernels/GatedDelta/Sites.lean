import Kernels.GatedDelta.Pieces
import Kernels.GatedDelta.ApartInverse

/-! # The place of a use: its buffer, its stage, its offset

A location of the buffers lies in one stage of one buffer, so two uses of one location are of the same buffer, and the
chunks that they count are of one stage. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {i n : Nat} {B : List Cue} {c : Cue} {l : Loc}

theorem stage_eq {b s x y o : Nat} (h : b + s*x ≤ o ∧ o < b + s*x + s) (h' : b + s*y ≤ o ∧ o < b + s*y + s) : x = y := by
  rcases lt_trichotomy x y with l | l | l
  · have := Nat.mul_le_mul_left s (show x+1 ≤ y from l); rw [Nat.mul_succ] at this; omega
  · exact l
  · have := Nat.mul_le_mul_left s (show y+1 ≤ x from l); rw [Nat.mul_succ] at this; omega

/-- The location is byte `o` of shared memory, or in the column `o` of Tensor Memory, within the stage of the chunk `n`. -/
structure Zone.Holds (z : Zone) (c : Fin k.nctas) (n o : Nat) (l : Loc) : Prop where
  has : z.Has n o
  cell : z.tensor = true → ∃ r < 128, l = .cell c r o
  byte : z.tensor = false → l = sm c o

theorem Zone.Holds.same {z z' : Zone} {c c' : Fin k.nctas} {n n' o o' : Nat} (h : z.Holds c n o l) (h' : z'.Holds c' n' o' l) : c = c' ∧ z = z' ∧ n % z.depth = n' % z.depth ∧ o = o' := by
  have hz : z.tensor = z'.tensor ∧ c = c' ∧ o = o' := by
    cases e : z.tensor <;> cases e' : z'.tensor
    · have := (h.byte e).symm.trans (h'.byte e'); simp only [sm,smem,Loc.byte.injEq,Prod.mk.injEq,Option.some.injEq] at this; exact ⟨rfl,Fin.ext (by simp_all),by simp_all⟩
    · obtain ⟨r,-,q⟩ := h'.cell e'; have := (h.byte e).symm.trans q; cases this
    · obtain ⟨r,-,q⟩ := h.cell e; have := (h'.byte e').symm.trans q; cases this
    · obtain ⟨r,-,q⟩ := h.cell e; obtain ⟨r',-,q'⟩ := h'.cell e'; have := q.symm.trans q'; simp only [Loc.cell.injEq] at this; exact ⟨rfl,Fin.ext this.1,this.2.2⟩
  obtain ⟨tens,rfl,rfl⟩ := hz
  refine ⟨rfl,?_⟩
  have a := h.has; have b := h'.has
  by_cases zz : z = z'
  · subst zz; exact ⟨rfl,stage_eq a b,rfl⟩
  exfalso
  have m := Nat.mod_lt n (show 0 < z.depth by cases z <;> decide)
  have m' := Nat.mod_lt n' (show 0 < z'.depth by cases z' <;> decide)
  unfold Zone.Has at a b
  revert tens a b m m'
  cases z <;> cases z' <;> simp only [Zone.tensor,Zone.base,Zone.size,Zone.depth,Zone.place] <;> intro tens a b m m' <;>
    first | exact absurd tens (by decide) | exact zz rfl | omega

/-- How many columns a transfer spans. -/
def _root_.Lachesis.TcShape.width (sh : TcShape) (n half : Nat) : Nat := if sh = .s32x32b then n else if sh = .s16x32bx2 then n + half else 2*n

/-- The part lies within the stage: what is seen from the cue alone. `even` says that the cue's chunk is. -/
def Use.inside (even : Bool) (u : Use) : Bool := match u.part with
  | .all => true
  | .half h => !u.zone.tensor && Nat.beq u.zone.size 16384 && Nat.blt h 2
  | .lanes q => !u.zone.tensor && Nat.beq u.zone.size 256 && Nat.blt q 2
  | .own _ => !u.zone.tensor
  | .span sh m half row col => u.zone.tensor && (Nat.beq u.zone.depth 1 || even && Nat.beq u.zone.depth 2) && Nat.beq (m%4) 0 && Nat.ble (row + if sh = .s32x32b then 32 else 16) 32 &&
      Nat.ble (u.zone.base + u.zone.size*(u.j%u.zone.depth)) col && Nat.ble (col + sh.width m half) (u.zone.base + u.zone.size*(u.j%u.zone.depth) + u.zone.size)
  | .rows _ w col => u.zone.tensor && (Nat.beq u.zone.depth 1 || even && Nat.beq u.zone.depth 2) && Nat.ble (u.zone.base + u.zone.size*(u.j%u.zone.depth)) col && Nat.ble (col + w) (u.zone.base + u.zone.size*(u.j%u.zone.depth) + u.zone.size)
  | .region => u.alloc

theorem column_lt {sh : TcShape} {m half lane j : Nat} (hj : j < m) (hm : m % 4 = 0) : tcColumn sh lane j half < sh.width m half := by
  have := Nat.mod_lt lane (show 0 < 4 by decide)
  cases sh <;> simp [tcColumn,TcShape.off,TcShape.width] <;> (try split_ifs) <;> omega

theorem Use.inside.holds {u : Use} {even : Bool} (ok : u.inside even = true) (he : even = true → n % 2 = 0) (ha : u.alloc = false)
    (own : ∀ pc, u.part = .own pc → ∀ s ∈ Own.spans t.2 n pc, u.start n ≤ s.1 ∧ s.1 + s.2 ≤ u.start n + u.zone.size) (h : u.Cells t n l) : ∃ o, u.zone.Holds t.1 (n+u.j) o l := by
  have stage {q : Nat} (h : (Nat.beq u.zone.depth 1 || even && Nat.beq u.zone.depth 2) = true) : (n+u.j)%u.zone.depth = u.j%u.zone.depth := by
    simp only [Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq] at h
    rcases h with h | ⟨e,h⟩ <;> rw [h]
    · omega
    · have := he e; omega
  unfold Use.Cells at h
  unfold Use.inside at ok
  unfold Use.start at own
  dsimp only at h
  split at h <;> rename_i e <;> rw [e] at ok <;> simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,Nat.blt_eq] at ok
  · split at h
    · next z => obtain ⟨r,hr,o,ho,rfl⟩ := h; exact ⟨o,ho,fun _ => ⟨r,hr,rfl⟩,fun f => by rw [z] at f; cases f⟩
    · next z => obtain ⟨o,ho,rfl⟩ := h; exact ⟨o,ho,fun f => (z f).elim,fun _ => rfl⟩
  · obtain ⟨o,ho,rfl⟩ := h
    exact ⟨_,⟨(by unfold Zone.Has; omega),(fun f => by rw [ok.1.1] at f; cases f),fun _ => rfl⟩⟩
  · obtain ⟨o,ho,rfl⟩ := h
    have : ln t < 32 := Nat.mod_lt _ (by decide)
    exact ⟨_,⟨(by unfold Zone.Has; omega),(fun f => by rw [ok.1.1] at f; cases f),fun _ => rfl⟩⟩
  · obtain ⟨s,hs,o,ho,rfl⟩ := h
    have := own _ e s hs
    exact ⟨_,⟨(by unfold Zone.Has; omega),(fun f => by rw [ok] at f; cases f),fun _ => rfl⟩⟩
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    rw [List.mem_range] at hj
    rename_i sh m half row col
    obtain ⟨⟨⟨⟨⟨z,dp⟩,m4⟩,rw_⟩,lo⟩,hi⟩ := ok
    have := column_lt (sh := sh) (half := half) (lane := ln t) hj m4
    have st := stage (q := 0) dp
    have low : row + (sh.off (ln t) j).1 < 32 := by
      have : ln t < 32 := Nat.mod_lt _ (by decide)
      cases sh <;> simp [TcShape.off] at rw_ ⊢ <;> omega
    exact ⟨_,⟨(by unfold Zone.Has; rw [st]; omega),fun _ => ⟨_,by omega,rfl⟩,fun f => by rw [z] at f; cases f⟩⟩
  · obtain ⟨r,hr,-,o,h1,h2,rfl⟩ := h
    obtain ⟨⟨⟨z,dp⟩,lo⟩,hi⟩ := ok
    have st := stage (q := 0) dp
    exact ⟨_,⟨(by unfold Zone.Has; rw [st]; omega),fun _ => ⟨r,hr,rfl⟩,fun f => by rw [z] at f; cases f⟩⟩
  · rw [ha] at ok; cases ok

/-- Every use of a piece lies in its stage. -/
theorem Piece.inside (p : Piece t i n B) : ∃ e : Bool, (e = true → n % 2 = 0) ∧ ∀ c ∈ B, ∀ u ∈ c.uses, u.inside e = true := by
  have all {e : Bool} {B : List Cue} (h : (B.all fun c => c.uses.all fun u => u.inside e) = true) : ∀ c ∈ B, ∀ u ∈ c.uses, u.inside e = true :=
    fun c hc u hu => List.all_eq_true.mp (List.all_eq_true.mp h c hc) u hu
  have ev := prior_even k t.1 i
  have m := p.mem
  have cl {r : Role} (h : ((texts r).all fun B => B.all fun c => c.uses.all fun u => u.inside (r == .inverse || r == .first)) = true) (e : role (wp t) = r) :
      ∀ c ∈ B, ∀ u ∈ c.uses, u.inside (r == .inverse || r == .first) = true := all (List.all_eq_true.mp h B (e ▸ m))
  cases p with
  | inverse r _ _ => exact ⟨_,fun _ => by omega,cl (by decide +kernel) r⟩
  | first r _ _ => exact ⟨_,fun _ => by omega,cl (by decide +kernel) r⟩
  | second r _ _ => exact ⟨_,fun h => (Bool.false_ne_true h).elim,cl (by decide +kernel) r⟩
  | loader r _ _ => exact ⟨_,fun h => (Bool.false_ne_true h).elim,cl (by decide +kernel) r⟩
  | opening r _ | state r _ _ | closing r _ => exact ⟨_,fun h => (Bool.false_ne_true h).elim,cl (by decide +kernel) r⟩
  | early r _ _ | fetch r _ _ | send r _ _ => exact ⟨_,fun h => (Bool.false_ne_true h).elim,cl (by decide +kernel) r⟩

/-! ## The lines that name their bytes by a layout -/

namespace Inverse
/-- The lines that store the weights. -/
def weighs : List Nat := [1941,1942,1984,1985,2037,2038,2080,2081]
def weighsOk (p : Nat) : Bool := weighs.all fun pc => within layout p pc && threadOk p pc 0

set_option maxRecDepth 100000 in
theorem weighed_ok : ((List.range 128).all weighsOk) = true := by decide +kernel

theorem within.le {L : Layout} {p pc : Nat} (h : within L p pc = true) : ∀ s ∈ L.spans p pc, s.1 + s.2 ≤ 8192 := fun s hs => by
  have := List.all_eq_true.mp h s hs
  simp only [Bool.and_eq_true,Nat.ble_eq] at this
  exact this.2

/-- The lines of a pair that name their bytes. -/
theorem owns {h : Nat} (hh : h < 2) : ∀ c ∈ block h, ∀ u ∈ c.uses, ∀ pc, u.part = .own pc → pc = c.pos ∧ u.alloc = false ∧ (u.zone = .inverse ∧ (c.pos,u.j) ∈ lines h ∨ u.zone = .weights ∧ c.pos ∈ weighs) := by
  have get {h : Nat} (e : ((block h).all fun c => c.uses.all fun u => match u.part with
      | .own pc => Nat.beq pc c.pos && !u.alloc && (decide (u.zone = .inverse) && (lines h).any (fun x => Nat.beq x.1 c.pos && Nat.beq x.2 u.j) || decide (u.zone = .weights) && weighs.any (Nat.beq c.pos)) | _ => true) = true) :
      ∀ c ∈ block h, ∀ u ∈ c.uses, ∀ pc, u.part = .own pc → pc = c.pos ∧ u.alloc = false ∧ (u.zone = .inverse ∧ (c.pos,u.j) ∈ lines h ∨ u.zone = .weights ∧ c.pos ∈ weighs) := by
    intro c hc u hu pc hp
    have := List.all_eq_true.mp (List.all_eq_true.mp e c hc) u hu
    rw [hp] at this
    simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Bool.not_eq_true',decide_eq_true_eq,List.any_eq_true] at this
    refine ⟨this.1.1,this.1.2,this.2.imp (fun ⟨z,x,hx,e1,e2⟩ => ⟨z,?_⟩) fun ⟨z,x,hx,e⟩ => ⟨z,e ▸ hx⟩⟩
    obtain ⟨a,b⟩ := x
    cases e1; cases e2; exact hx
  have : h = 0 ∨ h = 1 := by omega
  rcases this with rfl | rfl
  · exact get (by decide +kernel)
  · exact get (by decide +kernel)
end Inverse

namespace State
def withinOk (p : Nat) : Bool := rowed.all fun pc => (layout.spans (128+p) pc).all fun r => Nat.ble (r.1+r.2) 16384

set_option maxRecDepth 100000 in
theorem within_ok : ((List.range 128).all withinOk) = true := by decide +kernel

theorem owns {B : List Cue} (h : B ∈ texts .state) : ∀ c ∈ B, ∀ u ∈ c.uses, ∀ pc, u.part = .own pc → u.j = 0 ∧ u.alloc = false ∧ (u.zone = .value ∧ pc ∈ rowed ∨ u.zone = .output ∧ pc ∈ rowed' ∧ pc = c.pos) := by
  have e : ((texts .state).all fun B => B.all fun c => c.uses.all fun u => match u.part with
      | .own pc => Nat.beq u.j 0 && !u.alloc && (decide (u.zone = .value) && rowed.any (Nat.beq pc) || decide (u.zone = .output) && (rowed'.any (Nat.beq pc) && Nat.beq pc c.pos)) | _ => true) = true := by decide +kernel
  intro c hc u hu pc hp
  have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp e B h) c hc) u hu
  rw [hp] at this
  simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Bool.not_eq_true',decide_eq_true_eq,List.any_eq_true] at this
  exact ⟨this.1.1,this.1.2,this.2.imp (fun ⟨z,x,hx,e⟩ => ⟨z,e ▸ hx⟩) fun ⟨z,⟨x,hx,e⟩,q⟩ => ⟨z,e ▸ hx,q⟩⟩
end State

/-- **A use lies in its stage.** -/
theorem Piece.holds {u : Use} (p : Piece t i n B) (hc : c ∈ B) (hu : u ∈ c.uses) (ha : u.alloc = false) (h : u.Cells t n l) : ∃ o, u.zone.Holds t.1 (n+u.j) o l := by
  obtain ⟨e,even,ok⟩ := p.inside
  refine Use.inside.holds (ok c hc u hu) even ha (fun pc hp => ?_) h
  have m := p.mem
  have no {r : Role} (hr : role (wp t) = r) (h : ((texts r).all fun B => B.all fun c => c.uses.all fun u => match u.part with | .own _ => false | _ => true) = true) : ∀ s ∈ Own.spans t.2 n pc, u.start n ≤ s.1 ∧ s.1 + s.2 ≤ u.start n + u.zone.size := by
    have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h B (hr ▸ m)) c hc) u hu
    rw [hp] at this; cases this
  have laid {L : Layout} {z : Nat} (l : L.At t.2 n pc u) (hz : u.zone.size = z) (h : ∀ s ∈ L.spans t.2 pc, s.1 + s.2 ≤ z) : ∀ s ∈ Own.spans t.2 n pc, u.start n ≤ s.1 ∧ s.1 + s.2 ≤ u.start n + u.zone.size := by
    intro s hs
    rw [l.spans] at hs
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
    have := h r hr
    dsimp only; omega
  have inv (r : role (wp t) = .inverse) (ev : n % 2 = 0) (hB : B = Inverse.block (t.2/64)) : ∀ s ∈ Own.spans t.2 n pc, u.start n ≤ s.1 ∧ s.1 + s.2 ≤ u.start n + u.zone.size := by
    subst hB
    have hw : t.2.val < 128 := by unfold role at r; split_ifs at r with h; unfold wp at h; omega
    obtain ⟨rfl,-,z | z⟩ := Inverse.owns (by omega) c hc u hu pc hp
    · refine laid (Inverse.laid hw ev c hc u hu hp) (by rw [z.1]; rfl) (Inverse.within.le ?_)
      have ck := Inverse.checked hw
      simp only [Inverse.checks,Bool.and_eq_true] at ck
      have := List.all_eq_true.mp ck.1.1 _ z.2
      simp only [Bool.and_eq_true] at this
      exact this.1.1
    · refine laid (Inverse.laid hw ev c hc u hu hp) (by rw [z.1]; rfl) (Inverse.within.le ?_)
      have := List.all_eq_true.mp (List.all_eq_true.mp Inverse.weighed_ok t.2 (List.mem_range.mpr hw)) _ z.2
      rw [Bool.and_eq_true] at this
      exact this.1
  have st (r : role (wp t) = .state) : ∀ s ∈ Own.spans t.2 n pc, u.start n ≤ s.1 ∧ s.1 + s.2 ≤ u.start n + u.zone.size := by
    have hw : 128 ≤ t.2.val ∧ t.2.val < 256 := by unfold role at r; split_ifs at r with _ h; unfold wp at *; omega
    obtain ⟨hj,-,z | z⟩ := State.owns (r ▸ m) c hc u hu pc hp
    · obtain ⟨hz,hr⟩ := z
      have l := (State.laid (n := n) hw).1 pc hr
      refine laid (L := State.layout) (z := 16384) ⟨fun q hq => ?_,?_⟩ (by rw [hz]; rfl) fun s (hs : s ∈ State.layout.spans t.2 pc) => ?_
      · rw [l.addr q hq]; simp only [Use.start,hz,hj]
      · rw [l.spans]; simp only [Use.start,hz,hj]
      · have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp State.within_ok (t.2.val-128) (List.mem_range.mpr (by omega))) pc hr) s (by rwa [show 128+(t.2.val-128) = t.2.val by omega])
        exact Nat.le_of_ble_eq_true this
    · obtain ⟨hz,hr,-⟩ := z
      have l := (State.laid (n := n) hw).2 pc hr
      refine laid (L := State.layout) (z := 16384) ⟨fun q hq => ?_,?_⟩ (by rw [hz]; rfl) fun s (hs : s ∈ State.layout.spans t.2 pc) => ?_
      · rw [l.addr q hq]; simp only [Use.start,hz,hj]
      · rw [l.spans]; simp only [Use.start,hz,hj]
      · have ck := State.checked (p := t.2.val-128) (by omega)
        simp only [State.checks,Bool.and_eq_true] at ck
        have := List.all_eq_true.mp (List.all_eq_true.mp ck.2 pc hr) s (by rwa [show 128+(t.2.val-128) = t.2.val by omega])
        simp only [Bool.and_eq_true] at this
        exact Nat.le_of_ble_eq_true this.1.2
  cases p with
  | inverse r _ _ => exact inv r (by have := prior_even k t.1 i; omega) rfl
  | opening r _ | state r _ _ | closing r _ => exact st r
  | first r _ _ => exact no r (by decide +kernel)
  | second r _ _ => exact no r (by decide +kernel)
  | loader r _ _ => exact no r (by decide +kernel)
  | early r _ _ | fetch r _ _ | send r _ _ => exact no r (by decide +kernel)

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Piece.holds
