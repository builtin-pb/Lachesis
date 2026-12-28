import Kernels.FA4Backward.Main.HandleSafeCensus

/-! # Records outside the publication protocol

The classification uses all offered stages, even a stage missing
from the history. This permits reuse on any admitted prefix. -/

namespace Lachesis.Backward.Main.Handle
open Front Setup

def Protected (l : Place) : Prop :=
  ∃ c, l ∈ sharedBytes c 288 4 ∨ l = Alloc.hand c ∨ l = gate c

def Avoid (r : Record) : Prop :=
  (∀ st ∈ r.own, ∀ e ∈ st, ∀ l ∈ e.fp, ¬Protected l) ∧
  (∀ st ∈ r.unit, ∀ a ∈ st, ∀ l ∈ a.fp, ¬Protected l)

variable {S : Launches}

def Outside (t : S.Thread) (a : Act) : Prop :=
  ∀ m r, shape t a m r → Avoid r

end Lachesis.Backward.Main.Handle
