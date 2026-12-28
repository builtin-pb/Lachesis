import Kernels.FA4SplitContext.CopySegment

/-! # From the live loader's dispatch to exit -/

namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Lachesis.Flow Prepare
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {b pair h s m : Nat}
  (H : History c S p f a) (ht : t.1.val = 1)

noncomputable def loadTile (c : FA4SplitContext.Call) (p f : Launched) (t : S.Thread)
    (b pair h s : Nat) :=
  let e := S.prog.env t
  let x := t.2.1.val
  let winner := Fin.ofNat 32 (f.ℓ.leader x (t.2.2.val/32) full)
  let w := c.width b (c.count b)
  let lo := s*w
  let hi := min (lo+w) (c.n b)
  offsets c (words c p.ℓ) b ++
    (changed e winner (workspace c p.ℓ x 0 128) c f.ℓ b 4294967295 ++
    segment e winner c p.ℓ f.ℓ x b pair h 4294967295 lo hi)

include H ht
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1300000 in
theorem load_tile (hb : b < c.batch) (hp : pair < c.pairs b)
    (hh : h < 16) (hs : s < c.count b) :
    Walk (S.prog.env t) 89301 980 m
      (startTile c (448+(S.prog.env t).lane.val) t.2.1.val b pair h s 4294967295 0 0)
      (loadTile c p f t b pair h s) := by
  have text := Tile.text H ht
  have valid := H.contract
  have box := (map_slot H ht).2.2
  have pick := chosen H ht
  have k (i : Nat) (hi : i ≤ c.batch) :
      (S.prog.env t).bytes (.sp .global) 4 4 (c.base .cuK+4*i) = some (words c p.ℓ .cuK i) ∧
      c.base .cuK+4*i < 2^64 := by
    have al : 4 ∣ c.base .cuK := (valid.arrays .cuK).1
    rw [Nat.dvd_iff_mod_eq_zero] at al
    have mem := H.array_bytes .cuK t (off:=4*i) (.inr rfl)
      (by decide : 0 < 4) (by omega) (by change _ ≤ 4*(c.batch+1); omega)
    rw [ht] at mem
    exact mem
  obtain ⟨_,_,_,_,_,live,limit,_⟩ := valid.block_bounds hb hs
  unfold loadTile
  refine load_lengths text valid (layout H ht) hb k ?_
  refine change text valid pick hb (by decide) box.whole box.length (Strip.decode H ht)
    (by have := box.room;omega) ?_
  refine block_count text valid hb hp ?_
  refine has_blocks text valid hb hs ?_
  exact Go.mono (segment_path H ht pick hb hp hh live limit) (by omega)

noncomputable def active (c : FA4SplitContext.Call) (p f : Launched) (t : S.Thread) (b : Nat) :=
  let r := t.2.1.val-c.tickets b
  let z := r / c.pairs b
  working c p f t b ++ read 973 (params t 17) c.batch ::
    loadTile c p f t b (r % c.pairs b) (z / c.count b) (z % c.count b)

theorem active_loader (warp : t.2.2.val/32 = 14)
    (hb : b < c.batch) (lo : c.tickets b ≤ t.2.1.val) (hi : t.2.1.val < c.tickets (b+1)) :
    Sim (S.prog.env t) (fun _ _ => True) (script (S.prog.env t)) 89547
      (S.prog.env t).start (active c p f t b) := by
  obtain ⟨_,hh,hs,_⟩ := H.contract.ticket_owner hb lo hi
  refine live_loader (n:=89319) H ht warp hb lo hi ?_
  refine open_tile (n:=89301) (Tile.text H ht) H.contract (layout H ht) ?_
  exact load_tile H ht hb (Nat.mod_lt _ (H.contract.pairs_bounds hb).1) hh hs

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.active_loader
