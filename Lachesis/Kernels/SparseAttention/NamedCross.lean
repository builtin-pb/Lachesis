import Kernels.SparseAttention.NamedMatch
import Kernels.SparseAttention.NamedOutput
import Kernels.SparseAttention.SoftFamilyLinks

/-! # The named barriers which publish scores, peaks and sums -/

namespace Lachesis.SparseAttention.Named
open Front Soft

variable {k : KLaunch} {d : KDecoded} {s t : Thread k} {H : History k d}
  {m n x y i j pc pc' r I : Nat} {w z : Profile} {b : Bar}

theorem Clock.cross {xs ys : List Tree.Item} {f g : Nat → Nat}
    (left : Clock H s m x y) (right : Clock H t n x y) (hc : s.1 = t.1)
    (p : Tree.Positions (H.runs s) xs f) (p' : Tree.Positions (H.runs t) ys g)
    (put : Soft.Site xs i m (Tree.bar s pc b .done))
    (get : Soft.Site ys j n (Tree.bar t pc' b .done))
    (id : b = .all ∨ b = sync (wp s) ∧ b = sync (wp t)) :
    Matched H.X s t (f i) (g j) b := by
  intro a q u v z ha hq
  obtain ⟨_,hr⟩ := barAt (H := H) p put
  obtain ⟨_,hr'⟩ := barAt (H := H) p' get
  have l := (barBell hr).index left (H.past_of ha)
  have r := (barBell hr').index right (H.past_of hq)
  apply matched (H := H) hc _ a q u v z ha hq
  rcases id with rfl|⟨e,e'⟩
  · rw [l.2,hc,r.2]
  · rw [e,l.1,hc,← e,e',r.1]

variable (left : Clock H s m x y) (right : Clock H t n x y)
  (sv : w.Valid s (H.runs s) r I m) (tv : z.Valid t (H.runs t) r I n)
include left right sv tv

theorem openingCross (pair : Partners s t) (hj : j < tiles k r) :
    Matched H.X s t ((w.stage j).body.pos 0) ((z.stage j).body.pos 0) (sync (wp s)) := by
  have a := sv.steps _ hj
  have b := tv.steps _ hj
  have same : sync (wp t) = sync (wp s) := by
    rw [pair.warp]
    exact (by decide : ∀ w < 4, sync w = sync (peer w)) _ pair.small
  have rightBar := b.sites.fetch.beginTile
  rw [same] at rightBar
  exact (left.tile sv hj).cross (right.tile tv hj) pair.block a.body b.body
    a.sites.fetch.beginTile rightBar (.inr ⟨rfl,same.symm⟩)

theorem tileCross (pair : Partners s t) (hj : j < tiles k r) :
    Matched H.X s t ((w.stage j).body.pos 18) ((z.stage j).body.pos 18) (sync (wp s)) ∧
    Matched H.X s t ((w.stage j).body.pos 32) ((z.stage j).body.pos 32) .all := by
  have a := sv.steps _ hj
  have b := tv.steps _ hj
  obtain ⟨s4,s5,_⟩ := (left.tile sv hj).stage a
  obtain ⟨t4,t5,_⟩ := (right.tile tv hj).stage b
  have same : sync (wp t) = sync (wp s) := by
    rw [pair.warp]
    exact (by decide : ∀ w < 4, sync w = sync (peer w)) _ pair.small
  have rightBar := b.sites.paired.barrier
  rw [same] at rightBar
  exact ⟨s4.cross t4 pair.block a.body b.body a.sites.paired.barrier rightBar
      (.inr ⟨rfl,same.symm⟩),
    s5.cross t5 pair.block a.body b.body a.sites.barrier b.sites.barrier (.inl rfl)⟩

theorem afterCross (hc : s.1 = t.1) :
    Matched H.X s t (w.stats.pos 2) (z.stats.pos 2) .all ∧
    Matched H.X s t w.firstOutput z.firstOutput .all := by
  have a := left.terminal sv
  have b := right.terminal tv
  have sa := sv.outSites.batches 0 (by decide)
  have sb := tv.outSites.batches 0 (by decide)
  simp only [Nat.zero_mul,Nat.add_zero] at sa sb
  have x0 := (a.stats sv).loaded sv.output sa
  have y0 := (b.stats tv).loaded tv.output sb
  exact ⟨a.cross b hc sv.stats tv.stats sv.endSites.barrier tv.endSites.barrier (.inl rfl),
    x0.cross y0 hc sv.output tv.output sa.sync sb.sync (.inl rfl)⟩

end Lachesis.SparseAttention.Named
#print axioms Lachesis.SparseAttention.Named.afterCross
