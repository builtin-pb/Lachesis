import Kernels.FA4Backward.Main.ReductionCuts
import Kernels.FA4Backward.Main.LoadReadBay
import Kernels.FA4Backward.Main.ReduceCells

/-! # Both users of a dQ staging byte

Every thread of warps zero to three writes two vectors. The
elected thread in warp zero reads the entire 4 KiB strip. -/

namespace Lachesis.Backward.Main.Reduce.Shared
open Front Setup Exec Script
open FA4Causal (sm sm_eq)
open Load (Evidence Book)

set_option maxHeartbeats 800000
set_option maxRecDepth 12000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p s b g : Nat}
  {x y q f : H.E} {a : Act} {v : Val} {r : Record}


structure Store (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (t : S.Thread) (n j : Nat) (x : H.E) : Prop where
  active : Active D t
  role : warp t < 4
  turn : n < 8*work D t
  half : j < 2
  event : ∃ r < 4, ∃ v, H.X.ev x = .own t (t,pos t (startAt D t n+j)) 0
      (.acc ⟨sharedBytes (block t) (offset t (n%8) j+r*4) 4,.write .weak v⟩)

structure Copy (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (t : S.Thread) (n : Nat) (x : H.E) : Prop where
  active : Active D t
  role : warp t = 0
  chosen : lane t = leader D t
  turn : n < 8*work D t
  event : ∃ o v, H.X.ev o = .own t (t,pos t (startAt D t n+5)) 0 (.issue .bulkGroup) ∧
    H.X.ev x = .unit o ⟨sharedBytes (block t) (source (n%8)) 4096,.read .weak (.feed .src) v⟩

structure Page (n c p : Nat) (t : S.Thread) : Prop where
  home : block t = c
  lo : source (n%8) ≤ p
  hi : p < source (n%8)+4096

theorem Page.matching (a : Page n c p t) (b : Page m c p u) :
    block t = block u ∧ n%4 = m%4 := by
  obtain ⟨ta,lo,hi⟩ := a
  obtain ⟨tb,low,up⟩ := b
  unfold source at lo hi low up
  exact ⟨ta.trans tb.symm,by omega⟩

theorem Copy.page (r : Copy D H pos t n x) (hit : H.X.In x (some 1,sm c p)) :
    Page n c p t := by
  obtain ⟨_,_,_,ev⟩ := r.event
  rw [In,Load.source_fp ev] at hit
  obtain ⟨b,hb,eq⟩ := mem_sharedBytes.mp hit
  simp [sm_eq] at eq
  exact ⟨by omega,by omega,by omega⟩

theorem Store.page (w : Store D H pos t n j x) (hit : H.X.In x (some 1,sm c p)) :
    Page n c p t ∧ offset t (n%8) j ≤ p ∧ p < offset t (n%8) j+16 := by
  obtain ⟨_,hr,_,ev⟩ := w.event
  rw [In,(fp_own ev).trans (Reduction.shared_map S _ _ 4)] at hit
  obtain ⟨b,hb,eq⟩ := mem_sharedBytes.mp hit
  have lo := w.half
  have bound := w.role
  unfold warp at bound
  simp [sm_eq] at eq
  unfold offset at eq ⊢
  exact ⟨⟨by omega,by omega,by omega⟩,by omega,by omega⟩

theorem Store.meet_store (a : Store D H pos t n j x) (b : Store D H pos u m k y)
    (hx : H.X.In x (some 1,sm c p)) (hy : H.X.In y (some 1,sm c p)) :
    t = u ∧ j = k ∧ n%4=m%4 := by
  obtain ⟨ag,lo,hi⟩ := a.page hx
  obtain ⟨bg,low,up⟩ := b.page hy
  obtain ⟨same,page⟩ := ag.matching bg
  have ht := a.role
  have hu := b.role
  unfold warp at ht hu
  unfold offset source at lo hi low up
  refine ⟨?_,by omega,page⟩
  exact thread_ext (u:=t) (v:=u) (a.active.launch.trans b.active.launch.symm) same (by omega)

theorem Store.writes (w : Store D H pos t n j x) : H.X.Writes x := by
  obtain ⟨_,_,_,ev⟩ := w.event
  rw [Writes,acc?,ev]
  rfl

theorem Store.word_index (w : Store D H pos t n k x)
    (path : Evidence D H pos) (hit : H.X.In x (some 1,sm c p))
    {name : H.E → Name S.Thread Place}
    (hn : ∀ e, S.prog.evAt H.runs (name e) = some ((H.X.ev e).mapE name)) :
    name x = .own t (pos t (startAt D t n+k)) 0 ((p - offset t (n%8) k)/4) := by
  obtain ⟨l,hl,v,own⟩ := w.event
  obtain ⟨idx,j,eq,hx,hj⟩ := Prog.own_name hn own
  obtain rfl : idx = pos t (startAt D t n+k) := (Prod.mk.inj eq).2.symm
  obtain ⟨_,_,hr,sh⟩ := path.shaped w.active
    (stores D w.role w.turn w.half) own (by simp [Fields.read])
  obtain ⟨ws,rfl⟩ := sh.1
  rw [ownAt,hr,Option.bind_some] at hj
  have bound : j < 4 := by
    rw [← Load.spill_width ws t (offset t (n%8) k)]
    exact List.getElem?_eq_some_iff.mp (show
      ((Reduce.spill t (offset t (n%8) k) ws.val).own[0]?.getD [])[j]? =
        some (.acc ⟨sharedBytes (block t) (offset t (n%8) k+l*4) 4,.write .weak v⟩) from hj) |>.1
  obtain ⟨_,cell⟩ := Load.spill_event ws t (offset t (n%8) k) bound
  have loc := (Lachesis.Access.mk.inj (Ev.acc.inj (Option.some.inj (cell.symm.trans hj)))).1
  rw [In,(fp_own own).trans (Reduction.shared_map S _ _ 4),←loc] at hit
  obtain ⟨b,hb,e⟩ := mem_sharedBytes.mp hit
  simp [sm_eq] at e
  rwa [show (p - offset t (n%8) k)/4 = j by omega]

theorem Store.unique (w : Store D H pos t n k x) (z : Store D H pos t n k y)
    (path : Evidence D H pos)
    (hx : H.X.In x (some 1,sm c p)) (hy : H.X.In y (some 1,sm c p)) : x = y := by
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  exact inj ((w.word_index path hx hn).trans (z.word_index path hy hn).symm)

end Lachesis.Backward.Main.Reduce.Shared
#print axioms Lachesis.Backward.Main.Reduce.Shared.Store.unique
