import Kernels.FA4SplitContext.CorrDistribution
import Kernels.FA4SplitContext.CorrThread

/-! # The only ordinary stores in the entire correction script
Every live row emits one log and four stripes in each lane owning a
stripe. The shared tile, in contrast, has a producer even on padding. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile
variable {S : Launches} {t : S.Thread} {p f : Launched} {c : FA4SplitContext.Call}
  {B : Block c} {k : KLaunch} {A : Nat → Nat → Factors}
  {a : Entry (Option Nat × Loc)} {z : Nat → Packed} {F : Nat → Final}

def marker (t : S.Thread) (u : Nat) :=
  named (S.prog.env t) (done u+3) 1 128 true

section
variable {u j v d : Nat}
def pieceAt (t : S.Thread) (u j d : Nat) (F : Final) :=
  write4 (writePC u j d) (vec t.2.1.val u (t.2.2.val%128) (2*j+d)) (F.chunk j d)

theorem piece_mem (t : S.Thread) (u : Nat) (F : Final) (hj : j<16) (hd : d<2) :
    pieceAt t u j d F ∈ publish t u F := by
  refine List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,?_⟩))
  rcases show d=0 ∨ d=1 by omega with rfl|rfl
  · exact List.mem_cons_of_mem _ (List.mem_cons_self)
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))

private theorem published {E : Final} (h : a ∈ publish t u E) :
    Passive a ∨ a = marker t u ∨ ∃ j<16, ∃ d<2, a = pieceAt t u j d E := by
  rcases List.mem_append.mp h with body | rest
  · obtain ⟨j,hj,x⟩ := List.mem_flatMap.mp body
    simp only [transfer,List.mem_cons,List.not_mem_nil,or_false] at x
    rcases x with rfl|rfl|rfl
    · exact .inl .tc
    · exact .inr (.inr ⟨j,List.mem_range.mp hj,0,by decide,rfl⟩)
    exact .inr (.inr ⟨j,List.mem_range.mp hj,1,by decide,rfl⟩)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at rest
  rcases rest with rfl|rfl|rfl|rfl <;> first | exact .inl .tcDone | exact .inl .fence | exact .inr (.inl rfl)

end
namespace Block
def logAt (B : Block c) (k : KLaunch) (tid u : Nat) (F : Final) :=
  Combine.store (5277+12*u) (B.logLoc k tid u) (F.log 0x3e47c895)

inductive Site (B : Block c) (k : KLaunch) (t : S.Thread)
    (F : Nat → Final) (z : Nat → Packed) : Entry (Option Nat × Loc) → Prop where
  | pad {u j d} (stage : u<2) (index : j<16) (half : d<2) :
      Site B k t F z (pieceAt t u j d (F u))
  | part {u j v} (stage : u<2) (group : j<8) (stripe : v<4) (valid : B.has t.2.2.val u j) :
      Site B k t F z (B.packetAt k t.2.2.val u j v (z u))
  | logs {u} (stage : u<2) (valid : B.live t.2.2.val u) :
      Site B k t F z (B.logAt k t.2.2.val u (F u))

variable {u j v d : Nat}
private theorem in_stage (hu : u<2) (h : a ∈ B.stageOut k t u (F u) (z u)) :
    Passive a ∨ (∃ u<2, a = marker t u) ∨ B.Site k t F z a := by
  rw [stageOut,List.mem_append,List.mem_append] at h
  rcases h with h|h|h
  · exact .inl (stats_free h)
  · rcases published h with free|mark|⟨j,hj,d,hd,rfl⟩
    · exact .inl free
    · exact .inr (.inl ⟨_,hu,mark⟩)
    exact .inr (.inr (.pad hu hj hd))
  rcases distribution_shape h with free|⟨j,hj,valid,v,hv,rfl⟩
  · exact .inl free
  exact .inr (.inr (.part hu hj hv valid))

private theorem log_site (hu : u<2) (h : a ∈ B.putLog k t.2.2.val u (F u)) : B.Site k t F z a := by
  unfold putLog at h
  split at h
  next ok =>
    cases List.mem_singleton.mp h
    exact .logs hu ok
  cases h

theorem store_shape (h : a ∈ B.script p f t A F z) :
    Passive a ∨ (∃ u<2, a = marker t u) ∨ B.Site p.ℓ t F z a := by
  simp only [script,ending,List.mem_append] at h
  rcases h with (h|h)|h|h|h|h
  · exact .inl (cue_free h)
  · exact .inl (series_free h)
  · exact in_stage (u:=0) (by decide) h
  · exact in_stage (u:=1) (by decide) h
  · simp only [logs,List.mem_cons,List.mem_append] at h
    rcases h with rfl|h|h
    · exact .inl .arrive
    · exact .inr (.inr (log_site (u:=0) (by decide) h))
    exact .inr (.inr (log_site (u:=1) (by decide) h))
  exact .inl (handoff_free h)

theorem Site.mem (site : B.Site p.ℓ t F z a) : a ∈ B.ending p f t F z := by
  simp only [ending,List.mem_append]
  cases site with
  | @pad u j d hu hj hd =>
    have mem : pieceAt t u j d (F u) ∈ B.stageOut p.ℓ t u (F u) (z u) :=
      List.mem_append.mpr (.inr (List.mem_append.mpr (.inl (piece_mem _ _ _ hj hd))))
    rcases show u=0 ∨ u=1 by omega with rfl|rfl
    · exact .inl mem
    exact .inr (.inl mem)
  | @part u j v hu hj hv valid =>
    have mem : B.packetAt p.ℓ t.2.2.val u j v (z u) ∈ B.stageOut p.ℓ t u (F u) (z u) :=
      List.mem_append.mpr (.inr (List.mem_append.mpr (.inr (B.issued _ _ _ hj hv valid))))
    rcases show u=0 ∨ u=1 by omega with rfl|rfl
    · exact .inl mem
    exact .inr (.inl mem)
  | @logs u hu valid =>
    have mem : B.logAt p.ℓ t.2.2.val u (F u) ∈ B.putLog p.ℓ t.2.2.val u (F u) := by
      rw [putLog,if_pos valid]
      exact List.mem_cons_self
    refine .inr (.inr (.inl (List.mem_cons_of_mem _ (List.mem_append.mpr ?_))))
    rcases show u=0 ∨ u=1 by omega with rfl|rfl
    · exact .inl mem
    exact .inr mem

end Block
end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.store_shape
