import Kernels.FA4Backward.Main.LoadReadEvents
import Kernels.FA4Backward.Main.LoadReadMatrix

/-! # A TMA byte reaches one paired multiplication

Keep the ordering obligation local to one tile: the read-from writer
at each shared byte of the operand that overlaps this tile belongs to
the specified issue. Use the loaded and filled sets of the real issue
to determine the value. The fill and the normal copy are allowed to
be distinct events. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {H : History S} {u : S.Thread}
    {i j n : Nat} {f : Tile.Plane} {s : Tile.Index} {fp : List Place}
    {r q : H.E} {v : Val}

/-- Identifies the copy instruction, without assigning values to
either the TMA or MMA read. -/
def FromTile (D : Setup S) (H : History S) (u : S.Thread) (f : Tile.Plane)
    (i j : Nat) (r : H.E) : Prop :=
  let a := f.load D u i j
  ∃ k : Nat, ∃ y o,
    (H.runs u)[k]? = some (Tile.record D u a (f.start j) f.barrier y) ∧
    H.X.ev o = .own u (u,k) 0 (.issue .bulkMb) ∧
    ∀ w l, H.X.rf w l r → l ∈ sharedBytes (block u) (f.start j) a.credit →
      H.X.issueOf w = some o

/-- Both positions in the actual byte-mapped event graph. -/
def Supplied (H : History S) (r : H.E) (n x : Nat) : Prop :=
  ∃ w l p, H.X.rf w l r ∧ (H.X.fp r)[n]? = some l ∧ (H.X.fp w)[p]? = some l ∧
    (H.X.space l).bits = 8 ∧ (H.X.wv w).part 8 p = some x

theorem AtByte.supply (hit : AtByte D u f i j s fp n) (hu : Active D u)
    (hi : i < D.c.tiles) (all : S.prog.Executes H.runs H.X)
    (cf : Confined D.c D.A.ℓ H.X)
    (read : H.X.ev r = .unit q ⟨fp,.read .weak (.feed .src) v⟩)
    (src : FromTile D H u f i j r) :
    Supplied H r n (Tile.value D (f.load D u i j) s) := by
  let a := f.load D u i j
  let p := f.start j
  let l := Tile.localAt u p s
  have pos : (H.X.fp r)[n]? = some l := by
    rw [fp_unit read,List.getElem?_map,hit.raw,Option.map_some,Tile.local_byte]
  have reads : H.X.Reads r := by rw [Reads,acc?,read]; rfl
  obtain ⟨w,rf⟩ := H.ok.wf.rf_total r l reads (List.mem_of_getElem? pos)
  obtain ⟨k,y,o,hr,own,origin⟩ := src
  have here : l ∈ sharedBytes (block u) p a.credit :=
    mem_sharedBytes.mpr ⟨_,Tile.offset_lt hit.index,rfl⟩
  have atIssue := origin _ _ rf here
  obtain ⟨b,ev⟩ := unitOf_some atIssue
  unfold Tile.record at hr
  obtain ⟨o',rd,cp,sg,z,_,rdEv,cpEv,sgEv,zEv,only,covers⟩ := tile_events all hr
  have issue_eq := only o _ own
  subst o
  have in_w := (H.ok.wf.rf_wf _ _ _ rf).2.2.1
  have body : (∃ e w', H.X.ev w = .unit o'
      ⟨Tile.copied D.c u a p,.copy e⟩ ∧
      H.X.ev e = .unit o' ⟨Tile.sources D a,.read .weak (.feed .src) w'⟩) ∨
      H.X.ev w = .unit o' ⟨Tile.filled D.c u a p,.write .weak 0⟩ := by
    rcases covers w b ev with h|h|h|⟨ne,h⟩
    · have wr := (H.ok.wf.rf_wf _ _ _ rf).1
      rw [h] at wr
      simp [Writes,acc?,rdEv,Op.writes] at wr
    · rw [h]; exact .inl ⟨rd,_,cpEv,rdEv⟩
    · rw [h,In,fp_unit sgEv] at in_w
      have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone l :=
        Launches.lone (by simp [l,Tile.localAt,FA4Causal.sm_eq])
      have place : l ∈ sharedBytes (block u) f.barrier 8 := lone.mem.mp in_w
      have sep : f.barrier+8 ≤ p := by
        unfold p
        cases f <;> simp only [Tile.Plane.barrier,Tile.Plane.start] <;> omega
      exact (Nat.not_lt.mpr sep (sharedBytes_overlap here place).2.1).elim
    rw [h]; exact .inr (zEv ne)
  obtain ⟨d,ix,num⟩ := (f.valid hu hi hit.site).delivered cf body hit.index in_w
  refine ⟨w,l,d,rf,pos,ix,?_,num⟩
  rw [H.graph.space]
  simp [l,Tile.localAt,Launches.prog,D.ls,FA4Causal.sm_eq,Vars.spaceOf,Space.bits]

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.AtByte.supply
