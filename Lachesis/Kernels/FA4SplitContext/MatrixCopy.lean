import Kernels.FA4SplitContext.CopyRead
import Kernels.FA4SplitContext.MatrixData
import Kernels.FA4SplitContext.MatrixGroupOrder

/-! # Which completed transfers a row needs

A score instruction reads a single strip from Q and a single strip
from K. A value instruction reads both strips of a V tile. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Exec Prepare
open Dispatch (Location Record)
open Corr.Fix (Block)
open Soft.Feed (MatrixLane Commit Received Port)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c} {x u j k i d : Nat}

open Strip (Moved Ready sources written zeroed)
open Partial (start high)
variable {g : Groups H} {L : Leader H B t}

def Supplied (H : History c S p f a) (q : H.E) (cta : Nat) (x : Buffer)
    (n col row h off : Nat) : Prop :=
  ∃ z m k, Moved H z (Strip.sources c p.ℓ x n col row h) (Strip.written cta x n row off) m
    (zeroed cta x n row off) k ∧ Ready H z q

structure Strips (H : History c S p f a) (B : Block c) (x u : Nat) (g : Groups H) : Prop where
  query : ∀ j < Soft.size B, ∀ d < 12, Supplied H (g.qk j d).left x .q
    c.queries (64*(d/4)) (c.q B.b+B.m*256+128*u) B.h (Loader.query u (d/4))
  key : ∀ j < Soft.size B, ∀ d < 12, Supplied H (g.qk j d).right x .k
    c.keys (64*(d/4)) (c.k B.b+Partial.start (Partial.high c B.b B.s) j) B.h (Loader.slice (2*j) (d/4))
  value : ∀ j < Soft.size B, ∀ d < 4, ∀ i < 2, Supplied H (g.pv j d).right x .v
    (c.k (B.b+1)) (64*i) (c.k B.b+Partial.start (Partial.high c B.b B.s) j) B.h (Loader.slice (2*j+1) i)

theorem gotten {r y e : Nat} {q w : H.E} {op : Op H.E .unit} {ls : List Location}
    (read : H.X.ev q = .unit w ⟨ls,op⟩)
    (get : ls[i]?=some (Strip.toByte x d (r,e,y))) :
    (H.X.fp q)[i]? = some (Strip.toByte x d (r,e,y)) := by
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
      (Strip.toByte x d (r,e,y)) := by unfold Strip.toByte; infer_instance
  rw [fp_unit read]
  simp only [List.getElem?_map,get,Option.map_some,lone.byte]

end Lachesis.FA4SplitContext.Tile.Matrix
