import Kernels.FA4SplitContext.MapSlot

/-! # Each forward CTA owns a complete V map slot, idle CTAs included -/

namespace Lachesis.FA4SplitContext.Tile
open Front

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}

def workspace (c : FA4SplitContext.Call) (k : KLaunch) (x i n : Nat) :=
  (arrayBytes c k .maps (128*x+i) n).map (some 1, ·)

theorem map_slot (H : History c S p f a) (ht : t.1.val = 1) :
    let x := t.2.1.val
    x < c.slots ∧ c.slots < 2^31 ∧
    Slot (S.prog.env t) (c.base .maps + 128*x) (paramWord t)
      (fun j => workspace c p.ℓ x (8*j) 8) (workspace c p.ℓ x 0 128) := by
  let x := t.2.1.val
  have hx : x < 148 := (limits H ht).1.trans_le (min_le_left _ _)
  have hs : x < c.slots := by unfold Call.slots; omega
  have small : c.slots < 2^31 := by
    have s := H.contract.splits_bounds.2
    have b := H.contract.selection.2.2.2.1
    have l := H.contract.selection.2.1
    have tb : c.batch ≤ 4 := by
      unfold Call.tiles at b
      exact le_trans (Nat.le_mul_of_pos_right _ (by omega)) b
    have q : c.queries ≤ 1024 := by
      exact H.contract.queries_le
    have h1 := Nat.mul_le_mul_right (c.splits) (show (c.queries/128+2*c.batch+1)*16 ≤ 272 by omega)
    unfold Call.slots
    omega
  obtain ⟨j,hj⟩ := (H.contract.arrays .maps).1
  change c.base .maps = 128*j at hj
  have access (i n) (pos : 0 < n) (align : (c.base .maps+128*x+i)%n = 0) (fit : i+n ≤ 128) :
      (S.prog.env t).bytes (.sp .global) n n (c.base .maps+128*x+i) =
        some (workspace c p.ℓ x i n) ∧ c.base .maps+128*x+i < 2^64 := by
    rw [Nat.add_assoc] at align ⊢
    unfold workspace
    simpa only [ht] using H.array_bytes .maps t (.inr rfl) pos align
      (by change _ ≤ 128*c.slots; omega)
  have full := access 0 128 (by decide) (by rw [hj]; omega) le_rfl
  have end_ := access 127 1 (by decide) (Nat.mod_one _) le_rfl
  refine ⟨hs, small, param_pair H ht, ?_, full.1, by simp [workspace,arrayBytes], by omega⟩
  intro k hk
  have line := access (32*k) 32 (by decide) (by rw [hj]; omega) (by omega)
  have al : ((S.prog.env t).locate (.sp .global) (8*4) (c.base .maps+128*x+32*k)).isSome :=
    (maps_aligned line.1).1
  have w (r : Nat) (hr : r < 4) := (maps_aligned
    (access (8*(4*k+r)) 8 (by decide) (by rw [hj]; omega) (by omega)).1).2
  have seg (r : Nat) (hr : r < 4) :
      (List.range 8).mapM (fun j => (S.prog.env t).locate (.sp .global) 1
        (c.base .maps+128*x+32*k+r*8+j)) =
        some (workspace c p.ℓ x (8*(4*k+r)) 8) := by
    rw [Nat.add_assoc (c.base .maps+128*x),show 32*k+r*8 = 8*(4*k+r) by omega]
    exact w r hr
  dsimp only [x] at seg al
  simp only [Env.elems,al,guard,↓reduceIte,Option.bind_eq_bind,Option.pure_def,Option.bind_some,
    show List.range 4 = [0,1,2,3] from rfl,List.mapM_cons,List.mapM_nil,
    seg 0 (by decide),seg 1 (by decide),seg 2 (by decide),seg 3 (by decide)]
  rfl

#print axioms map_slot
end Lachesis.FA4SplitContext.Tile
