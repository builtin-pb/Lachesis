import Kernels.FA4SplitContext.CombineRegular

/-! # Defined operations, allocator state and shared-memory lifetime -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Exec
open Dispatch (Location)
variable {S : Launches} {c : Call} {t : S.Thread} {p f a : Launched}
  {H : History c S p f a} {w : H.E} {l : Location}
  {y : Ev Location} {i k off n : Nat}

private theorem shared_read {v : Nat}
    (ht : t.1.val = 2) (who : H.X.thOf w = some t)
    (ev : H.X.ev w = .own t (t,i) k (.acc ⟨localBytes t off n,.read .weak .ret (.num v)⟩)) :
    Proper H w := by
  have no : ¬H.X.Writes w := by simp [Writes,acc?,ev,Op.writes]
  refine ⟨?_,by simp [mbUpdate,upd?,acc?,ev],fun h => (no h).elim,
    fun _ h => .inr (.inr (.inl (here ht who (Shared.fp ev) h))),fun h => (no h).elim⟩
  intro op mem
  simp only [Option.mem_def,acc?,ev,Option.some.injEq] at mem
  subst op; rfl

private theorem shared_write (ht : t.1.val = 2) (who : H.X.thOf w = some t)
    (fp : H.X.fp w = localBytes t off n) (val : ∃ v, H.X.wv w = .num v)
    (defined : ∀ op ∈ H.X.acc? w, op.2.defined = true) (phase : ¬H.X.mbUpdate w) :
    Proper H w := by
  refine ⟨defined,phase,?_,fun _ h => .inr (.inr (.inl (here ht who fp h))),
    fun _ _ h => .inl ⟨val,.inr (here ht who fp h)⟩⟩
  intro _
  rw [val.choose_spec]; rfl

set_option maxHeartbeats 1200000 in
theorem sound (F : Frame H) (G : Supply H) (U : H.Units)
    (ht : t.1.val = 2) (pres : H.Present t) (who : H.X.thOf w = some t) : Proper H w := by
  cases observe F G U ht pres who with
  | output A T ev =>
    apply Proper.lift ht who
    apply Prepare.Proper.data ev
    intro l h
    obtain ⟨_,_,loc⟩ := (H.combine_bytes (target_size H A T)).2 _ (fp_own ev) h
    rw [Nat.add_assoc] at loc
    exact .inl (global_of H loc)
  | transfer _ live D which =>
    obtain ⟨v,rfl⟩ := D.number G ht live
    rcases which with rfl|rfl
    · have no : ¬H.X.Writes w := by simp [Writes,acc?,D.read,Op.writes]
      refine ⟨?_,by simp [mbUpdate,upd?,acc?,D.read],fun h => (no h).elim,?_,fun h => (no h).elim⟩
      · intro op mem
        simp only [Option.mem_def,acc?,D.read,Option.some.injEq] at mem
        subst op; rfl
      intro l h
      obtain ⟨_,_,_,_,loc⟩ := D.heap G ht live h
      exact .inl (global_of H loc)
    refine shared_write ht who (D.footprint rfl) ⟨_,D.value⟩ ?_ (by simp [mbUpdate,upd?,acc?,D.write])
    intro op mem
    simp only [Option.mem_def,acc?,D.write,Option.some.injEq] at mem
    subst op; rfl
  | own ev role =>
    cases role with
    | empty fp non _ => exact Proper.empty ev fp non
    | arg j o n v dec =>
      have decl := parameter H ht dec
      apply Proper.lift ht who
      apply Prepare.Proper.read ev ⟨_,rfl⟩
      intro l hl
      rw [In,fp_own ev] at hl
      obtain ⟨_,hx,rfl⟩ := List.mem_map.mp hl
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
      exact .inr (.inl (H.param_space _ (List.mem_of_getElem? decl) (o+q)))
    | input _ _ _ live =>
      apply Proper.lift ht who
      apply Prepare.Proper.read ev ⟨_,rfl⟩
      intro l hl
      obtain ⟨_,_,loc⟩ := CScan.word_byte H ht (input_size live) ev hl
      exact .inl (global_of H loc)
    | localR => exact shared_read ht who ev
    | localW off v =>
      refine shared_write ht who (Shared.fp ev) ⟨v,by rw [wv,acc?,ev]; rfl⟩ ?_
        (by simp [mbUpdate,upd?,acc?,ev])
      intro op mem
      simp only [Option.mem_def,acc?,ev,Option.some.injEq] at mem
      subst op; rfl
    | warp m fp =>
      have hit : H.X.In w ((S.prog.env t).meet full m) := by
        rw [In,fp_own ev,fp,History.meet]
        exact .head _
      rw [History.meet,ht] at hit
      refine Proper.lift ht who (Prepare.counted_proper H
        (Prepare.counted H (instances H) _ _ _ _) ?_ hit (not_init_own ev))
      simp only [H.graph.space,Launches.prog,Option.bind_some,H.launches,thirdIndex]
      rfl
    | bar fp =>
      refine Proper.lift ht who (Prepare.barrier_proper H (barriers H) ht ?_ (not_init_own ev))
      rw [In,fp_own ev,fp,History.bar]
      exact .head _

end Lachesis.FA4SplitContext.Combine

#print axioms Lachesis.FA4SplitContext.Combine.sound
