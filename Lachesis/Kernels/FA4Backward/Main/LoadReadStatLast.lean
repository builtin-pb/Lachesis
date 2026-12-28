import Kernels.FA4Backward.Main.LoadReadVisitOrder
import Kernels.FA4Backward.Main.LoadReadResult

/-! # Read-from for an arbitrary scalar or pair of statistics -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 520000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p : Nat} {z : Feed} {b : Bool}
  {x y q f : H.E} {a : Tile.Plane} {v : Val} {r : Record}


theorem StatUse.latest (r : StatUse D H pos t z i y)
    (a : StatFill D H pos u z i x) (traffic : Traffic D H pos)
    (path : Evidence D H pos) (same : block u = block t)
    (wr : H.X.Writes q) (ni : ¬ H.X.IsInit q) (ov : H.X.Overlap q y) (ne : q ≠ x) :
    H.X.Cause q x ∨ H.X.Cause y q := by
  obtain ⟨l,hq,hy⟩ := ov
  obtain ⟨_,k,j,_,_,_,_,lo,hi,event⟩ := r.read
  have hl := hy
  rw [In,(fp_own event).trans (Reduction.shared_map S _ _ k)] at hl
  obtain ⟨b,hb,rfl⟩ := mem_sharedBytes.mp hl
  have region := r.region hy
  have loc := region.2.2.2
  have vis := traffic.classify path (.inr loc) ni (.inr wr) hq
  rcases vis.writer wr with ⟨_,_,_,_,w⟩|⟨_,_,_,_,w⟩|⟨v,g,m,w⟩
  · exact (tile_only ((w.contains path.runs hq).2.region w.split) loc).elim
  · exact (tile_only (w.bay hq).1.region loc).elim
  obtain ⟨cta,feed⟩ := same_page w.kind r.kind (w.region path.runs hq) region
  subst g
  have eq := cta.trans same.symm
  rcases lt_trichotomy m i with lt|e|lt
  · have hx : H.X.In x (some 1,sm (block t) (j+b)) := by
      obtain ⟨_,_,_,_,_,cp⟩ := a.body path.runs
      rw [In,(fp_unit cp).trans (Reduction.shared_map S _ _ 512)]
      exact mem_sharedBytes.mpr ⟨j+b-statBase z,by omega,
        by rw [same,Nat.add_sub_of_le (by omega : statBase z ≤ j+b)]⟩
    exact .inl (w.overwrite a path eq hq hx ne lt)
  · subst m
    exact (ne (w.unique a path eq)).elim
  exact .inr (r.before_fill w path cta.symm hq lt)

open Compute (Producer StatOrigin element)

theorem stat_value (p₀ : Producer D) (r : StatUse D H pos p₀.t z p₀.i y)
    (traffic : Traffic D H pos) (path : Evidence D H pos) (hc : S.prog.Complete H.runs)
    (cf : Confined D.c D.A.ℓ H.X) (origin : StatOrigin D H)
    (read : H.X.ev y = .own p₀.t (p₀.t,n) 0 (.acc ⟨sharedBytes (block p₀.t) j m,
      .read .weak .ret v⟩)) (lo : statBase z ≤ j) (hi : j+m ≤ statBase z+512)
    {value : Nat}
    (take : ∀ w o e k, H.X.ev w = .unit o ⟨sharedBytes (block p₀.t) (statBase z) 512,.copy e⟩ →
      (∀ l ∈ sharedBytes (block p₀.t) j m, H.X.rf w l y) →
      (H.X.wv w).part 32 p₀.column = some k → value = k) :
    let arg := element D p₀.t p₀.i p₀.g p₀.j
    Backward.Final D.A.ℓ H.X
      (statistic D.c (statBuffer z) (batch D p₀.t) arg.h arg.i) 4 value := by
  obtain ⟨u,w,same,a⟩ := r.writer path
  obtain ⟨o,e,s,b,_,own,src,copy,_⟩ := a.signal path
  have first : firstTile D u = firstTile D p₀.t := by unfold firstTile pairX; rw [same]
  rw [first] at src
  have hx : statBuffer z = .dot ∨ statBuffer z = .log₂ := by
    rcases r.kind with rfl|rfl <;> simp [statBuffer]
  obtain ⟨k,hk,fin⟩ := p₀.delivered path.runs hc cf origin a.ticket.active same hx own src copy
  rw [same] at copy
  have rf := stat_rf copy read lo hi (a.publish r path same le_rfl)
    (fun _ => r.latest a traffic path same)
  rw [take _ _ _ _ copy rf hk]
  exact fin

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.stat_value
