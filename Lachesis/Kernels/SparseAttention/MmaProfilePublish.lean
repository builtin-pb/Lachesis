import Kernels.SparseAttention.MmaProfileArrive
import Kernels.SparseAttention.MmaProfileOrder

/-! # The P vector reaches the A input of each value product

The last proxy fence in the sending lane covers the four vector stores.
The arrival following it synchronizes with the issuer's wait for P.
The issuer's after-fence then reaches all eight products of the tile. -/

namespace Lachesis.SparseAttention.Mma
open Front Layout

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {r p I j u i h l : Nat} {w : Profile t (H.runs t) r p I}
    {F : Soft.Family k H.runs t.1 r I}

def ReadyP (H : History k d) (w : Profile t (H.runs t) r p I)
    (F : Soft.Family k H.runs t.1 r I) :=
  ∀ j < tiles k r, ∀ b < 2, ∀ h < 64,
    let s := (F.lane b h).stage j
    Arrived H (F.thread b h) t (s.send.pos (Soft.oldPV j+6+Soft.scaleLength j s.tile.moves))
      (w.pos (valueAt (tiles k r) j)) 229552 (I+j+1)

namespace Events

variable (M : Events H.X w)

theorem valueLater (hj : j < tiles k r) (hu : u < 2) (hi : i < 4) :
    w.pos (valueAt (tiles k r) j+2) < (M.values j u i).n := by
  rw [M.pvIndex _ hj _ hu _ hi]
  apply w.placed.mono
  unfold pvAt
  omega

theorem published (exe : (k.prog d).Executes H.runs H.X)
    (ord : ReadyP H w F) (hj : j < tiles k r) (hu : u < 2) (hh : h < 64) (hl : l < 64)
    {wr : H.E} {fp : List Loc} {n : Nat}
    (ev : H.X.ev wr = .own (F.thread (l/32) h) (F.thread (l/32) h,
      ((F.lane (l/32) h).stage j).send.pos (Soft.oldPV j+1+(l%32)/8)) 0
      (.acc ⟨fp,.write .weak n⟩)) :
    H.X.Cause wr ((M.values j u (l/16)).event 0) := by
  have hb : l/32 < 2 := by omega
  have step := (F.valid _ hb _ hh).steps _ hj
  obtain ⟨fence,ef⟩ := getFence exe step.send step.handoff.after
  have hi : l/16 < 4 := by omega
  have prod := M.pv j hj u hu _ hi
  have reach := (ord j hj _ hb _ hh).cross exe step.send w.placed ef (.inr rfl) (by omega)
    step.handoff.arrive (w.valueWait hj) (w.valueAfter hj) prod.head rfl (M.valueLater hj hu hi)
  refine History.source_cause (F.block _ hb _ hh) ev ef prod.head prod.a ?_
    (step.send.mono (by omega)) reach
  intro x hx
  simp only [probs,rows16,List.mem_flatMap,List.mem_map] at hx
  obtain ⟨_,_,_,_,_,_,rfl⟩ := hx
  exact ⟨_,rfl⟩

end Events
end Lachesis.SparseAttention.Mma
#print axioms Lachesis.SparseAttention.Mma.Events.published
