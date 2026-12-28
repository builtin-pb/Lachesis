import Kernels.FA4Backward.Collect
import Proofs.Kit.Value.Observe

/-! # From the writer classification to one complete accumulator

Only the label, block, source slice and destination of each update need to
be found in the trace. Their order and their read values come from the model.
There is no common permutation assumption across adjacent words. -/

namespace Lachesis.Backward.Collect
open Front Exec

theorem writer_injective {c : Call} (hc : c.Sizes) (y : Cell) : Function.Injective (writer c y) := by
  intro p q eq
  by_cases h : y.x = .q
  · simp only [writer, ite_eq_left h] at eq; omega
  simp only [writer, ite_eq_right h, Nat.add_left_cancel_iff] at eq
  have hk := hc.positive.2.2.2
  have pos : 0 < 2*c.pairs := by unfold Call.pairs; omega
  have := Nat.eq_of_mul_eq_mul_left pos eq
  omega

variable {Th E : Type} {host : HostProgram (Nat × Nat) (Option Nat × Loc)}
    {X : Exec (ids Th (Nat × Nat) (Nat × Nat) (Option Nat × Loc) host) E}
    {c : Call} {a : KLaunch} {y : Cell} {w : Nat → Nat} {ev : Nat → E}
    {ls : List Loc}

/-- The main launch contributes once for each distinct writer. This gives both
the accumulator's final word and every intermediate value, even if some of
those values are infinities or NaNs. -/
theorem collect (h : X.Admitted) (hc : c.Sizes)
    (bytes : bytesAt a (accumulator c y) 4 = some ls)
    (global : ∀ l ∈ ls, X.space (none,l) = .global)
    (prod : ∀ p ∈ labels c y, X.ctaOf (ev p) = (1,writer c y p) ∧
      X.fp (ev p) = ls.map (none, ·) ∧
      ∃ u dst v old j, X.ev (ev p) = .unit u (Bulk.update dst add v old j) ∧
        v.part 32 j = some (w p))
    (atomic : ∀ p ∈ labels c y, ∀ q ∈ labels c y, X.AtomicWith (ev p) (ev q))
    (zero : ∀ l ∈ ls,
      let other := fun z => X.Writes z ∧ ¬ X.IsInit z ∧ X.In z (none,l) ∧ z ∉ (labels c y).map ev
      if y.x = .q then ∃ z, other z ∧ X.wv z = .num 0 ∧ (X.ctaOf z).1 = 0 ∧
        (∀ e, other e → e = z) ∧ ∀ e ∈ (labels c y).map ev, X.Cause z e
      else (∀ e, ¬other e) ∧ ∃ z, X.ev z = .init (none,l) (.num 0)) :
    ∃ r, Collected c a X y w r ∧ Final a X (accumulator c y) 4 r := by
  let fp : List (Option Nat × Loc) := ls.map (none, ·)
  have len : fp.length = 4 := by
    unfold fp; rw [List.length_map]
    exact (mapM_getElem? bytes).1.trans List.length_range
  have bits8 : ∀ l ∈ fp, (X.space l).bits = 8 := by
    intro l hl
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
    rw [global k hk]; rfl
  have nd : fp.Nodup := (bytesAt.distinct bytes).map (fun _ _ h => (Prod.mk.inj h).2)
  have mem (p) (hp : p ∈ labels c y) :
      X.Reads (ev p) ∧ X.Writes (ev p) ∧ X.fp (ev p) = fp := by
    obtain ⟨_,hf,u,d,v,o,j,hu,_⟩ := prod p hp
    refine ⟨?_,?_,hf⟩
    · rw [Exec.Reads,Exec.acc?,hu]; rfl
    · simp only [Exec.Writes,Exec.acc?,hu]; rfl
  have unique : ((labels c y).map ev).Nodup := by
    refine List.nodup_range.map_on fun p hp q hq he => writer_injective hc y ?_
    exact (Prod.mk.inj (((prod p hp).1.symm.trans (congrArg X.ctaOf he)).trans (prod q hq).1)).2
  have ov (p) (hp : p ∈ labels c y) (q) (hq : q ∈ labels c y) : X.Overlap (ev p) (ev q) := by
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil fp (by intro e; rw [e] at len; cases len)
    refine ⟨l,?_,?_⟩ <;> unfold Exec.In
    · rwa [(mem p hp).2.2]
    · rwa [(mem q hq).2.2]
  obtain ⟨π,perm,distinct,ord⟩ := order h unique (fun p hp => (mem p hp).2.1) ov
  have lift (e) := (perm.map ev).mem_iff (a := e)
  have mem' (p) (hp : p ∈ π) := mem p (perm.mem_iff.mp hp)
  have atomic' (p) (hp : p ∈ π) (q) (hq : q ∈ π) :=
    atomic p (perm.mem_iff.mp hp) q (perm.mem_iff.mp hq)
  have hit (e) (he : e ∈ π.map ev) (l) (hl : l ∈ ls) : X.Writes e ∧ ¬ X.IsInit e ∧ X.In e (none,l) := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    obtain ⟨r,wr,hf⟩ := mem' p hp
    refine ⟨wr, r.not_init, ?_⟩
    rw [Exec.In,hf]
    exact List.mem_map_of_mem hl
  have base : Cleared X fp (π.map ev) := by
    intro t ht
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ht
    have hz := zero l hl
    dsimp only at hz
    simp only [← lift] at hz
    split at hz
    · obtain ⟨z,⟨wz,nz,iz,ne⟩,val,_,one,cause⟩ := hz
      refine ⟨z,wz,iz,val,fun e he => ?_,fun x wx ix nx => ?_⟩
      · obtain ⟨we,_,ie⟩ := hit e he l hl
        exact ⟨h.co_of_cause wz we ⟨_,iz,ie⟩ (by rintro rfl; contradiction) (cause e he),
          .inr (cause e he)⟩
      by_cases init : X.IsInit x
      · exact .inr (h.wf.co_init x z init wz ⟨_,ix,iz⟩ (by rintro rfl; contradiction))
      exact .inl (one x ⟨wx,init,ix,nx⟩)
    · obtain ⟨only,z,ez⟩ := hz
      have zi : X.IsInit z := ⟨_,_,ez⟩
      have zl : X.In z (none,l) := by simp [Exec.In,Exec.fp,ez]
      refine ⟨z,by rw [Exec.Writes,ez]; trivial,zl,by rw [Exec.wv,ez],
        fun e he => ?_, fun x wx ix nx => ?_⟩
      · obtain ⟨we,ni,ie⟩ := hit e he l hl
        exact ⟨h.wf.co_init z e zi we ⟨_,zl,ie⟩ (by rintro rfl; contradiction),.inl zi⟩
      by_cases init : X.IsInit x
      · by_cases eq : x = z
        · exact .inl eq
        exact .inr (h.wf.co_init x z init (by rw [Exec.Writes,ez]; trivial) ⟨_,ix,zl⟩ eq)
      exact (only x ⟨wx,init,ix,nx⟩).elim
  have write (p) (hp : p ∈ π) (x) (hx : x < 2^32) (rv : X.rv (ev p) = .num x) :
      X.wv (ev p) = .num (add.apply x [w p]) := by
    obtain ⟨_,_,u,d,v,o,j,hu,hv⟩ := prod p (perm.mem_iff.mp hp)
    exact (Bulk.add_value rfl hu hv rv hx).2.2
  refine ⟨reduce w π,⟨ls,bytes,π,ev,perm,rfl,distinct,ord,?_,?_⟩,
    ⟨ls,bytes,final_word h bits8 nd len ord base mem' atomic' write⟩⟩
  · intro i hi
    obtain ⟨cta,hfp,u,d,v,o,j,hu,hv⟩ := prod _ (perm.mem_iff.mp (List.getElem_mem hi))
    have rv := prefixes h bits8 nd len ord base mem' atomic' write i hi
    exact ⟨cta,hfp,(Bulk.add_value rfl hu hv rv (reduce_lt w _)).2⟩
  intro l hl
  have hz := zero l hl
  dsimp only at hz ⊢
  simp only [← lift] at hz
  split at hz <;> rename_i eq
  · rw [ite_eq_left eq]
    obtain ⟨z,other,val,hz,one,cause⟩ := hz
    refine ⟨z,other,val,hz,one,fun e he => ?_⟩
    obtain ⟨we,_,ie⟩ := hit e he l hl
    exact h.co_of_cause other.1 we ⟨_,other.2.2.1,ie⟩
      (fun heq => other.2.2.2 (heq.symm ▸ he)) (cause e he)
  rw [ite_eq_right eq]
  exact hz.1

end Lachesis.Backward.Collect

#print axioms Lachesis.Backward.Collect.collect
#print axioms Lachesis.Backward.Accounted.results
