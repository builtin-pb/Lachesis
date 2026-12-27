import Kernels.DeepSeekRouter.Cluster.TileWrites
import Kernels.DeepSeekRouter.Cluster.FinalScan
import Kernels.DeepSeekRouter.Cluster.ScanWrites

/-! # The epilogue writes the two counters and the two maps -/

namespace Lachesis.Router.Cluster.Trace
open Front

variable {g : Gate} {S : Launches} {A B : Launched}
    {t : S.Thread} {V : Values A.ℓ} {weight : Nat → Nat}
    {i stage l val : Nat} {sem : Strength Wr} {ls : List Location} {r : Record}
    (R : Trace t V weight)

theorem place_eq (H : History g S A B) (ht : t.1.val = 1)
    (act : slot t < 8*rows A.ℓ) :
    placeWord R.d R.z.offset =
      if V.expert (slot t) < 256 then V.place (slot t) else 0xffffffff := by
  have he := (R.active act).1
  rw [placeWord,← he]
  split
  · rename_i valid
    obtain ⟨ticket,base,_⟩ := R.live act valid
    exact placed_eq H ht act valid he ticket base
  · rfl

theorem place_lt (H : History g S A B) (ht : t.1.val = 1)
    (act : slot t < 8*rows A.ℓ) : placeWord R.d R.z.offset < 2^32 := by
  rw [R.place_eq H ht act]
  split
  · rename_i he
    have := (V.place_bound H.contract act he).trans_le (padLimit H.contract)
    omega
  · decide

theorem token (H : History g S A B) (ht : t.1.val = 1)
    (act : slot t < 8*rows A.ℓ) (valid : R.d.high.bits < 256) :
    R.z.token = writeAt t A.ℓ .tokenAt (V.place (slot t)) (slot t/8) := by
  obtain ⟨ticket,base,out⟩ := R.live act valid
  exact token_eq H ht act valid (R.active act).1 ticket base out

theorem map_write (H : History g S A B) (ht : t.1.val = 1)
    (h : (i,r) ∈ routed t A.ℓ R.d (routingAt t R.j) R.z.offset R.z.token)
    (hit : (r.own[stage]?).bind (·[l]?) = some (.acc ⟨ls,.write sem val⟩)) :
    stage = 0 ∧ sem = .weak ∧ R.Store (g := g) i l ls val := by
  unfold routed at h
  split at h
  · rename_i active
    rcases List.mem_append.mp h with h|h
    · unfold offsetRead at h
      split at h
      · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
        exact ((no_read _ _).contra hit).elim
      · contradiction
    · rw [maps,List.mem_append] at h
      rcases h with h|h
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
        unfold writeAt at hit
        obtain ⟨a,rfl,c,e,hv⟩ := one_written hit
        rw [Nat.mod_eq_of_lt (R.place_lt H ht active),R.place_eq H ht active] at hv
        subst val
        exact ⟨a,c,_,_,.forward active,e⟩
      · split at h
        · rename_i valid
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
          rw [R.token H ht active valid,writeAt] at hit
          obtain ⟨a,rfl,c,e,hv⟩ := one_written hit
          have := (slot_bound H ht).1
          rw [Nat.mod_eq_of_lt (by omega)] at hv
          subst val
          exact ⟨a,c,_,_,.inverse active ((R.active active).1 ▸ valid),e⟩
        · contradiction
  · contradiction

theorem counter_write (H : History g S A B)
    (h : (i,r) ∈ counters t A.ℓ (R.j+8) R.s.total R.z.election)
    (hit : (r.own[stage]?).bind (·[l]?) = some (.acc ⟨ls,.write sem val⟩)) :
    stage = 0 ∧ sem = .weak ∧ R.Store (g := g) i l ls val := by
  unfold counters at h
  split at h
  · rename_i last
    rcases List.mem_append.mp h with h|h
    · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      exact ((no_ballot _ _ _ _ _).contra hit).elim
    split at h
    · rename_i won
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · unfold writeAt at hit
        obtain ⟨a,rfl,c,e,hv⟩ := one_written hit
        rw [R.exactScan.padded H] at hv
        have := (Nat.mul_le_mul_right (Router.tile A.ℓ) V.fits).trans (padLimit H.contract)
        rw [Nat.mod_eq_of_lt (by unfold first; omega)] at hv
        subst val
        exact ⟨a,c,_,_,.padded last won,e⟩
      · unfold writeAt at hit
        obtain ⟨a,rfl,c,e,hv⟩ := one_written hit
        rw [R.exactScan.total H] at hv
        have := V.fits.trans (room H.contract)
        rw [Nat.mod_eq_of_lt (by omega)] at hv
        subst val
        exact ⟨a,c,_,_,.tiles last won,e⟩
    · contradiction
  · contradiction

end Lachesis.Router.Cluster.Trace
