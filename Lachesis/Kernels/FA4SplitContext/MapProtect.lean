import Kernels.FA4SplitContext.MapProtectEntry
import Kernels.FA4SplitContext.MapProtectWrite
import Kernels.FA4SplitContext.TileStream

/-! # Global writes in the descriptor block stay within this CTA's 128 bytes -/

namespace Lachesis.FA4SplitContext.Tile
open Front Flow Exec
open Dispatch (Location Record)
variable {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call} {p f a : Launched}
  {s z y : State} {i n j k : Nat} {g : Guard Reg} {op : Instr Reg} {r : Record}
  {l : Location} {v : Ev Location}

namespace MapProtect

set_option maxRecDepth 16384 in
set_option maxHeartbeats 850000 in
private theorem checked : (List.range' 761 251).all (fun pc =>
    !modifies (lineAt pc).2 || suitable (lineAt pc).2) = true := by decide +kernel

variable (H : History c S p f a) {w : H.E}

theorem event (ht : t.1.val = 1) (path : Corr.Route H t i s n z)
    (seed : s.pc = 31) (b : Knows s (baseRegs c t.2.2.val t.2.1.val (t.2.2.val/32)))
    (lo : 761 ≤ z.pc) (hi : z.pc ≤ 1011)
    (line : (S.prog.env t).code[z.pc]? = some (g,op)) (writes : modifies op)
    (step : Next (S.prog.env t) z r y) (hr : (H.runs t)[j]? = some r)
    (ev : H.X.ev w = .own t (t,j) k v) (wr : H.X.Writes w) :
    ∃ d, v = .acc d ∧ Raw (workspace c p.ℓ t.2.1.val) d := by
  obtain ⟨_,_,eq,hx⟩ := H.own ev
  cases eq
  rw [ownAt,hr,Option.bind_some] at hx
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hx
  cases v with
  | acc d =>
    have good := List.all_eq_true.mp checked z.pc (List.mem_range'_1.mpr ⟨lo,by omega⟩)
    rw [(line_of H ht line).2,show (g,op).2 = op from rfl,writes,Bool.not_true,Bool.false_or] at good
    exact ⟨_,rfl,raw (map_slot H ht).2.2 (pointer ht path seed b lo hi) line good
      (List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩) step⟩
  | _ => simp [Writes,acc?,ev] at wr

local notation "I" => ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host

include H in
theorem atByte (ht : t.1.val = 1) {off len : Nat} (room : off+len ≤ 128)
    (hit : l ∈ (workspace c p.ℓ t.2.1.val off len).map (I).byte) :
    ∃ j < 128, AtByte f.ℓ (c.base .maps+128*t.2.1.val+j) l := by
  have hx := (map_slot H ht).1
  have size : 128*t.2.1.val+off+len ≤ c.bytes .maps := by
    change _ ≤ 128*c.slots
    omega
  rw [workspace,H.heap_names (i:=1) (by simp [H.launches])
    (fun _ => bytesAt.heap (H.bytes .maps size))] at hit
  obtain ⟨_,hl,rfl⟩ := List.mem_map.mp hit
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  have := List.mem_range.mp hj
  refine ⟨off+j,by omega,_,?_,rfl⟩
  simpa only [KLaunch.allocLoc,H.contract.same.1,Nat.add_assoc] using
    H.array_loc .maps (128*t.2.1.val+off+j) (by omega)

end MapProtect

theorem map_protected (H : History c S p f a) {w : H.E}
    (ht : t.1.val = 1) (path : Corr.Route H t i s n z)
    (seed : s.pc = 31) (b : Knows s (baseRegs c t.2.2.val t.2.1.val (t.2.2.val/32)))
    (lo : 761 ≤ z.pc) (hi : z.pc ≤ 1011)
    (line : (S.prog.env t).code[z.pc]? = some (g,op)) (writes : MapProtect.modifies op)
    (step : Next (S.prog.env t) z r y) (hr : (H.runs t)[j]? = some r)
    (ev : H.X.ev w = .own t (t,j) k v) (wr : H.X.Writes w) (hit : H.X.In w l) :
    ∃ j < 128, AtByte f.ℓ (c.base .maps+128*t.2.1.val+j) l := by
  obtain ⟨d,rfl,raw⟩ := MapProtect.event H ht path seed b lo hi line writes step hr ev wr
  rw [In,fp_own ev] at hit
  rcases raw with ⟨j,hj,_,_,rfl⟩ | ⟨_,_,_,rfl⟩
  · exact MapProtect.atByte H ht (off:=8*j) (len:=8) (by omega) hit
  exact MapProtect.atByte H ht (off:=0) (len:=128) le_rfl hit

end Lachesis.FA4SplitContext.Tile

#print axioms Lachesis.FA4SplitContext.Tile.map_protected
