import Proofs.Kit.Protocol.Count

/-!
# Contributions to two kinds of counters

Single arrivals and a transaction of one fixed size. No update is
assumed defined. In particular, the lower bound on completions still
holds if an extra expect or completion was issued after a failure.
-/

namespace Lachesis.Exec.Protocol.Counter

variable {I : Ids} [I.One] {E : Type} {G : Exec I E} {fp : List I.Loc} {j : I.Cta}
  {a : E} {s : MbState} {k : Nat} {dt : Int} {count : E → Prop}

private theorem updated (w : G.wv a = .mbar s) (u : Update G a (.mb k dt)) :
    ∃ p, G.rv a = .mbar p ∧ p.phase ≤ s.phase ∧
      (s = p ∨ k ≤ p.pending ∧ s = p.step k dt) := by
  have val := (u.modifies (by rfl)).value.symm.trans w
  change (Upd.mbStep k dt (G.rv a)).getD (G.rv a) = .mbar s at val
  cases rv : G.rv a <;> rw [rv] at val <;> try contradiction
  rename_i p
  refine ⟨_,rfl,?_⟩
  simp only [Upd.mbStep] at val
  split at val
  · rename_i h
    have eq := Val.mbar.inj val
    refine ⟨?_,.inr ⟨h.1,eq.symm⟩⟩
    rw [←eq,MbState.step]
    dsimp only
    split <;> simp
  have eq := Val.mbar.inj val
  exact ⟨eq ▸ le_rfl,.inl eq.symm⟩

variable (finite : Set.Finite {e | ¬G.IsInit e})
  (unique : ∀ {z w}, G.IsMbarInit z → G.fp z = fp → G.IsMbarInit w → G.fp w = fp → z = w)

include finite unique in
theorem arrivals {n : Nat} (pos : 0 < n)
    (cover : ∀ {a l s}, G.Writes a → G.In a l → l ∈ fp → G.wv a = .mbar s →
      G.fp a = fp ∧ (G.IsMbarInit a ∧ s = MbState.fresh n ∨
        G.ctaOf a = j ∧ Update G a (.mb 1 0) ∧ count a)) :
    ∃ inv, Counter G fp j n count inv := by
  refine ⟨fun p i => p = MbState.after n i,finite,unique,?_,?_⟩
  · rintro _ i rfl
    exact Nat.mul_div_le i n
  intro a l s wr hit mem w
  obtain ⟨loc,kind⟩ := cover wr hit mem w
  refine ⟨loc,?_⟩
  rcases kind with ⟨init,rfl⟩|⟨cta,upd,pay⟩
  · exact .inl ⟨init,rfl,(MbState.after_zero n).symm⟩
  obtain ⟨p,rv,lo,_⟩ := updated w upd
  refine .inr ⟨cta,_,_,p,upd,rv,lo,?_⟩
  rintro i rfl
  have step := (upd.modifies rfl).value.symm.trans w
  change (Upd.mbStep 1 0 (G.rv a)).getD (G.rv a) = .mbar s at step
  rw [rv,MbState.after_succ pos] at step
  exact .inr ⟨pay,(Val.mbar.inj step).symm⟩

private def balance (b : Int) (s : MbState) (n : Nat) :=
  s.count = 1 ∧ s.pending ≤ 1 ∧ s.phase ≤ n ∧
    b * s.phase + (if s.pending = 0 then b else 0) = b * n + s.tx

private theorem expect {b : Int} (hb : 0 < b) {n} (h : balance b s n) (pos : 1 ≤ s.pending) :
    balance b (s.step 1 b) n := by
  obtain ⟨one,lo,le,eq⟩ := h
  have pending : s.pending = 1 := by omega
  simp only [balance,MbState.step,pending,one,Nat.sub_self,beq_self_eq_true,
    Bool.true_and,beq_iff_eq,one_ne_zero,ite_false] at eq ⊢
  split
  · rename_i done
    have : s.phase ≠ n := by intro e; rw [e] at eq; omega
    simp only [Nat.cast_add,Nat.cast_one,mul_add,mul_one,one_ne_zero,ite_false]
    exact ⟨trivial,le_rfl,by omega,by omega⟩
  exact ⟨rfl,Nat.zero_le _,le,by simp; omega⟩

private theorem complete {b : Int} {n} (h : balance b s n) :
    balance b (s.step 0 (-b)) (n+1) := by
  obtain ⟨one,lo,le,eq⟩ := h
  simp only [balance,MbState.step,one,Nat.sub_zero,Bool.and_eq_true,beq_iff_eq]
  split
  · rename_i done
    rw [ite_eq_left done.1] at eq
    simp only [Nat.cast_add,Nat.cast_one,mul_add,mul_one,one_ne_zero,ite_false]
    exact ⟨trivial,le_rfl,by omega,by omega⟩
  simp only [Nat.cast_add,Nat.cast_one,mul_add,mul_one]
  exact ⟨trivial,lo,by omega,by omega⟩

include finite unique in
theorem completions {bytes : Int} (pos : 0 < bytes)
    (cover : ∀ {a l s}, G.Writes a → G.In a l → l ∈ fp → G.wv a = .mbar s →
      G.fp a = fp ∧ (G.IsMbarInit a ∧ s = MbState.fresh 1 ∨
        G.ctaOf a = j ∧ (Update G a (.mb 1 bytes) ∨ Update G a (.mb 0 (-bytes)) ∧ count a))) :
    ∃ inv, Counter G fp j 1 count inv := by
  refine ⟨balance bytes,finite,unique,?_,?_⟩
  · intro p n h
    rw [one_mul]
    exact h.2.2.1
  intro a l s wr hit mem w
  obtain ⟨loc,kind⟩ := cover wr hit mem w
  refine ⟨loc,?_⟩
  rcases kind with ⟨init,rfl⟩|⟨cta,upd|⟨upd,pay⟩⟩
  · exact .inl ⟨init,rfl,by simp [balance,MbState.fresh]⟩
  · obtain ⟨p,rv,lo,step⟩ := updated w upd
    refine .inr ⟨cta,_,_,p,upd,rv,lo,?_⟩
    intro n h
    rcases step with rfl|⟨le,rfl⟩
    · exact .inl h
    exact .inl (expect pos h le)
  obtain ⟨p,rv,lo,step⟩ := updated w upd
  refine .inr ⟨cta,_,_,p,upd,rv,lo,?_⟩
  intro n h
  rcases step with rfl|⟨_,rfl⟩
  · exact .inl h
  exact .inr ⟨pay,complete h⟩

#print axioms arrivals
#print axioms completions
end Lachesis.Exec.Protocol.Counter
