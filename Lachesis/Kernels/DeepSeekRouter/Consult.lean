import Kernels.DeepSeekRouter.Contributors

/-! # Ordering the peer reads of one histogram word -/

namespace Lachesis.Router.Cluster.Watch
open Front Exec

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t u : S.Thread} {i j r p : Nat} {a b : H.E} {l : Location}
    {x : Op Empty .thread} {v : Val}
    (D : Watch H)

def Consult (r p : Nat) (b : H.E) : Prop :=
  r < 8 ∧ p < 256 ∧ ∃ (t : S.Thread) (ht : t.1.val = 1) , ∃ i v,
    H.X.ev b = .own t (t,i) 0 (.acc ⟨Region.hist.word r p,.read .weak .ret v⟩) ∧
    (D.view t ht).d.arrived t A.ℓ + 1 < i

theorem consulted (ni : ¬H.X.IsInit b) (mem : H.X.IsMemOp b) (nw : ¬H.X.Writes b)
    (hl : l ∈ Region.hist.word r p) (hit : H.X.In b l) : D.Consult r p b := by
  obtain ⟨t,ht,i,y,ev,h⟩ := D.on_word ni mem hit hl
  cases h with
  | peer q hq =>
    rw [In,Region.fp ev] at hit
    obtain ⟨_,rfl,rfl⟩ := Region.disjoint hit hl
    refine ⟨hq,(limits H ht).2,t,ht,_,_,ev,?_⟩
    have := (peer_bounds A.ℓ (readAt t A.ℓ (D.view t ht).d) q).1
    unfold readAt at *
    omega
  | vector | lookup =>
    rw [In,Region.fp ev] at hit
    cases (Region.disjoint hit hl).1
  | _ => exact (nw (by rw [Writes,acc?,ev]; rfl)).elim

theorem announced (ht : t.1.val = 1) (hu : u.1.val = 1)
    (ha : H.X.ev a = .own t (t,i) 0 (.acc ⟨Region.hist.word r p,x⟩))
    (hb : H.X.ev b = .own u (u,j) 0 (.acc ⟨Region.hist.word r p,.read .weak .ret v⟩))
    (normal : x = .write .weak 0 ∨ ∃ y, x = addOne y) (small : i < (D.view t ht).d.arrived t A.ℓ) (late : (D.view u hu).d.arrived u A.ℓ+1 < j) :
    H.X.Cause a b := by
  have pub := D.everyone hu hb late
  have ar := ((D.path t).agree _ (pub t ht).lt).trans (congrArg some (D.view t ht).record_arrive)
  have wr := ((D.path u).agree _ (late.trans (D.before hu hb rfl))).trans
    (congrArg some (D.view u hu).record_wait)
  have ta : H.X.tcgen05 a = false := by rcases normal with rfl | ⟨_,rfl⟩ <;> rw [tcgen05,ha]
  have pa : H.X.proxy a = .generic := by rcases normal with rfl | ⟨_,rfl⟩ <;> rw [proxy,ha]
  exact H.round_cause ha hb ht hu ar small wr late
    ta (by rw [tcgen05,hb])
    pa (by rw [proxy,hb]) (by rw [address,address,ha,hb]; rfl)

theorem published_before (wr : Cleared H r p a ∨ D.Added r p a)
    (read : D.Consult r p b) : a ≠ b ∧ H.X.Cause a b := by
  obtain ⟨_,_,u,hu,j,v,hb,late⟩ := read
  rcases wr with ⟨t,ht,_,_,ha⟩|⟨t,ht,live,valid,_,_,ha⟩
  · refine ⟨?_,D.announced ht hu ha hb (.inl rfl) ?_ late⟩
    · rintro rfl
      cases (Event.own.inj (ha.symm.trans hb)).2.2.2
    unfold Contribution.arrived Contribution.afterAtom
    split_ifs <;> decide
  refine ⟨?_,D.announced ht hu ha hb (.inr ⟨_,rfl⟩) ?_ late⟩
  · rintro rfl
    cases (Event.own.inj (ha.symm.trans hb)).2.2.2
  rw [Contribution.arrived,ite_eq_left live,Contribution.afterAtom,ite_eq_left valid]
  decide

include D in
theorem hist_safe (hl : l ∈ Region.hist.word r p) : ¬H.X.RaceAt l := by
  rintro ⟨a,b,wa,mem,na,nb,hit,hit',diff,weak,ab,ba,_⟩
  have first := D.writers wa na hl hit
  by_cases wb : H.X.Writes b
  · rcases first with z|x <;> rcases D.writers wb nb hl hit' with y|w
    · exact ne_of_conflict wa na diff weak (D.reset_same z y)
    · exact ab (D.reset_first z w)
    · exact ba (D.reset_first y x)
    exact weak (D.atomic x w)
  exact ab (D.published_before first (D.consulted nb mem wb hl hit')).2

end Lachesis.Router.Cluster.Watch
