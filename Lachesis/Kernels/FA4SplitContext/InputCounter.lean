import Kernels.FA4SplitContext.InputHeap
import Kernels.FA4SplitContext.W15CounterReads
import Kernels.FA4SplitContext.MapProtectDomains

/-! # The scheduler counter has no plain read in forward -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Exec
open Dispatch (Location)
variable {c : Call} {S : Launches} {p f a : Launched} {H : History c S p f a}

theorem counterReaders (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (C : Soft.Certified H) (K : Corr.Fix.Certified H)
    (all : ∀ t, H.Present t)
    (engine : ∀ {t : S.Thread}, t.1.val=1 → ∀ {r z : H.E} {b : Access Location H.E .unit}
      {l : Location}, H.X.ev r = .unit z b → H.X.thOf r = some t → H.X.Reads r → H.X.In r l →
      H.X.space l = .global →
      (∃ x ∈ [Buffer.q,.k,.v], ∃ j<c.bytes x, AtByte f.ℓ (c.base x+j) l) ∨
      ∃ j<c.bytes .maps, AtByte f.ℓ (c.base .maps+j) l) :
    W15.CounterReaders H := by
  intro e l read hit byte launch
  obtain ⟨t,who,cta⟩ := H.by_thread read.not_init
  have ht := cta.symm.trans launch
  by_cases warp : t.2.2.val/32=15
  · exact W15.on_counter F D G ht warp (all t) who hit byte
  obtain ⟨j,hj,at_⟩ := W15.belongs H (x:=.counter) (i:=0) (j:=4) le_rfl byte
  cases ev : H.X.ev e with
  | init => simp [Reads,acc?,ev] at read
  | unit z b =>
    rcases engine ht ev who read hit (by rw [H.graph.space]; rfl) with
      ⟨x,hx,q,hq,loc⟩|⟨q,hq,loc⟩
    · obtain rfl := (at_.same H.contract hj hq loc).1
      simp at hx
    exact nomatch (at_.same H.contract hj hq loc).1
  | own v q k a =>
    obtain rfl : v=t := by simpa [thOf,ev] using who
    obtain ⟨i,_,rfl,_⟩ := H.own ev
    cases a <;> try simp [Reads,acc?,ev] at read
    case acc y =>
      have less : v.2.2.val/32<15 := by have := (limits H ht).2; omega
      have src := thread F D G R C K ht less ev (by simpa [Reads,acc?,ev] using read)
      have bad := (Source.heap F D ht src ev hit hj at_).1
      simp at bad

end Lachesis.FA4SplitContext.Tile.Input
#print axioms Lachesis.FA4SplitContext.Tile.Input.counterReaders
