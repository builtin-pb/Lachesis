import Kernels.FA4Backward.Main.LoadReadTraffic
import Kernels.FA4Backward.Main.LoadReadCensus

/-! # Inverting a fill event by a byte in shared storage -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 520000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p : Nat} {z : Feed} {b : Bool}
  {x y q f : H.E} {a : Tile.Plane} {v : Val} {r : Record}

theorem unmap {ls : List Place}
    (hit : (some 1,sm c p) ∈ ls.map (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).byte) :
    (some 1,sm c p) ∈ ls := by
  have one : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone (some 1,sm c p) :=
    Launches.lone (by simp [sm_eq])
  exact one.mem.mp hit

theorem mb_away {d l : Nat} (hp : 1024 ≤ p) (low : l ≤ 352) :
    (some 1,sm c p) ∉ sharedBytes d l 8 := by
  intro hit
  obtain ⟨z,hz,eq⟩ := mem_sharedBytes.mp hit
  simp [sm_eq] at eq
  omega

theorem arrival_body {ls ld lf : List Place} {l d : Nat} {w : Val}
    (all : S.prog.Executes H.runs H.X)
    (hr : (H.runs t)[n]? = some (tileRec ls ld (sharedBytes d l 8) lf k v w))
    (src : (some 1,sm c p) ∉ ls) (hp : 1024 ≤ p) (low : l ≤ 352)
    (here : AtIssue H t n x) (loc : H.X.In x (some 1,sm c p)) :
    ∃ o, H.X.ev o = .own t (t,n) 0 (.issue .bulkMb) ∧
      H.X.issueOf x = some o ∧ H.X.Writes x ∧ H.X.obj x = false := by
  rcases here.raw hr with ⟨s,m,y,hit,own⟩ | ⟨o,u,m,y,b,op,hb,own,_,unit,_⟩
  · cases s <;> cases m <;> simp [tileRec] at hit
    subst y
    rw [In,fp_own own] at loc
    cases loc
  have hx : u = 0 := by
    cases u
    · rfl
    simp [tileRec] at hb
  subst u
  have he : y = .issue .bulkMb := (Option.some.inj hb).symm
  subst y
  obtain ⟨o',rd,cp,sg,ze,_,read,copy,sig,zero,only,cover⟩ := tile_events all hr
  have eq := only o _ own
  subst o'
  refine ⟨o,own,by rw [issueOf,unit],?_⟩
  rcases cover x _ unit with rfl|rfl|rfl|⟨ne,rfl⟩
  · rw [In,fp_unit read] at loc
    exact (src (unmap loc)).elim
  · exact ⟨by rw [Writes,acc?,copy]; rfl,(obj_unit copy).trans rfl⟩
  · rw [In,fp_unit sig] at loc
    exact (mb_away hp low (unmap loc)).elim
  exact ⟨by rw [Writes,acc?,zero ne]; rfl,(obj_unit (zero ne)).trans rfl⟩

theorem tile_source_ne_sm {g : Tile} (hp : 1024 ≤ p) :
    (some 1,sm c p) ∉ Tile.sources D g := by
  intro hit
  obtain ⟨s,_,eq⟩ := List.mem_map.mp hit
  rw [Tile.host,FA4Causal.hostAt] at eq
  cases loc : D.A.ℓ.allocLoc 1 (g.address D.c s) with
  | none => simp [loc,sm_eq] at eq; omega
  | some l =>
    obtain ⟨_,_,_,_,_,address⟩ := allocLoc_byte loc
    rw [loc,Option.getD_some,address,sm_eq] at eq
    cases eq

theorem linear_source {a n : Nat} :
    (some 1,sm c p) ∉ D.localBytes t a n := by
  intro hit
  obtain ⟨l,hl,eq⟩ := List.mem_map.mp hit
  cases hb : bytesAt D.A.ℓ a n with
  | none => simp [hb] at hl
  | some ls =>
    rw [hb,Option.getD_some] at hl
    obtain ⟨_,_,rfl⟩ := bytesAt.heap hb hl
    simp [sm_eq] at eq

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.arrival_body
