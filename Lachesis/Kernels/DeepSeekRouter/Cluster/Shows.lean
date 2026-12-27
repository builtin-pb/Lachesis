import Kernels.DeepSeekRouter.Cluster.Classify

/-! # Every labelled output has a write at its stated step -/

namespace Lachesis.Router.Cluster.Trace
open Front

variable {g : Gate} {S : Launches} {A B : Launched}
    {t : S.Thread} {V : Values A.ℓ} {weight : Nat → Nat}
    {i l idx val : Nat} {x : Arr} {R : Trace t V weight}

private theorem full_word {k : KLaunch} (t : S.Thread) (x : Arr) (idx v : Nat)
    (small : v < 2^32) :
    ((writeAt t k x idx v).own[0]?).bind (·[0]?) =
      some (.acc ⟨arrayBytes (S := S) k t x (4*idx) 4,.write .weak v⟩) := by
  change some (Ev.acc ⟨arrayBytes (S := S) k t x (4*idx) 4,.write .weak (v%2^32)⟩) = _
  rw [Nat.mod_eq_of_lt small]

theorem Origin.shows (src : R.Origin i l x idx val) (H : History g S A B) (ht : t.1.val = 1) :
    ∃ r, (i,r) ∈ R.events ∧
      (r.own[0]?).bind (·[l]?) = some (.acc ⟨arrayBytes (S := S) A.ℓ t x
        (x.width g * idx) (x.width g),.write .weak val⟩) := by
  have he := (limits H ht).2
  have hs := (slot_bound H ht).1
  have cap := V.fits.trans (room H.contract)
  have end_ := (Nat.mul_le_mul_right (Router.tile A.ℓ) V.fits).trans (padLimit H.contract)
  simp only [events,List.mem_append]
  cases src with
  | weightStore active =>
    refine ⟨Cluster.weightStore t A.ℓ R.d.low,.inl (.inl (.inl ?_)),?_⟩
    · apply List.mem_append_right
      rw [Contribution.actions,ite_eq_left active]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    · rw [← (R.active active).2]
      rfl
  | forward active =>
    refine ⟨writeAt t A.ℓ .placeOf (slot t) (placeWord R.d R.z.offset),.inr ?_,?_⟩
    · simp only [Suffix.events,List.mem_append]
      refine .inl (.inr ?_)
      rw [routed,ite_eq_left active]
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self _))
    · rw [full_word _ _ _ _ (R.place_lt H ht active),R.place_eq H ht active]
      rfl
  | inverse active valid =>
    have good : R.d.high.bits < 256 := (R.active active).1.symm ▸ valid
    refine ⟨R.z.token,.inr ?_,?_⟩
    · simp only [Suffix.events,List.mem_append]
      refine .inl (.inr ?_)
      rw [routed,ite_eq_left active,maps,ite_eq_left good]
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _))
    · rw [R.token H ht active good]
      exact full_word _ _ _ _ (by omega)
  | padded last won =>
    refine ⟨writeAt t A.ℓ .padded 0 (R.s.total * Router.tile A.ℓ % 2^32),.inr ?_,?_⟩
    · simp only [Suffix.events,List.mem_append]
      refine .inl (.inl (.inl (.inr ?_)))
      rw [counters,ite_eq_left last,ite_eq_left won]
      exact List.mem_append_right _ List.mem_cons_self
    · rw [R.exactScan.padded H]
      exact full_word _ _ _ _ (by unfold first; omega)
  | tiles last won =>
    refine ⟨writeAt t A.ℓ .tiles 0 R.s.total,.inr ?_,?_⟩
    · simp only [Suffix.events,List.mem_append]
      refine .inl (.inl (.inl (.inr ?_)))
      rw [counters,ite_eq_left last,ite_eq_left won]
      exact List.mem_append_right _ (List.mem_cons.mpr (.inr (List.mem_singleton_self _)))
    · rw [R.exactScan.total H]
      exact full_word _ _ _ _ (by omega)
  | batch op =>
    refine ⟨_,.inl (.inr (mem_emit.mpr ⟨_,op,rfl⟩)),?_⟩
    exact full_word _ _ _ _ (by omega)
  | limit op =>
    refine ⟨_,.inl (.inr (mem_emit.mpr ⟨_,op,rfl⟩)),?_⟩
    have lim := (V.hi_le (R.tile.valid _ op).2).trans (V.end_le he)
    exact full_word _ _ _ _ (by unfold tileStop; unfold first at lim; omega)
  | pad op lane =>
    refine ⟨_,.inl (.inr (mem_emit.mpr ⟨_,op,rfl⟩)),?_⟩
    dsimp only [TileWrite.record]
    rw [pad_row _ _ _ _ (R.tile.valid _ op).2.1]
    simp only [List.getElem?_cons_zero,Option.bind_some,List.getElem?_map,List.getElem?_range lane]
    rfl

end Lachesis.Router.Cluster.Trace
