import Kernels.SparseAttention.SafetyCommit

/-! # Covering every performed Tensor Memory data read -/

namespace Lachesis.SparseAttention.Safety
open Front Memory Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {c h z i j w p I : Nat} {e : H.E} {S : Memory.Cursor}

private theorem received (he : (k.prog d).Executes H.runs H.X)
    (O : Order H) (soft : wp t < 4) (hz : z < 256) (lo : h < 128)
    (hit : H.X.In e (.cell t.1 h z))
    (use : Tensor H e t i w p I h z S .tcLd (some .tmem) false)
    (hj : j < tiles k w) (stamp : Stamp H t S (Job.receive k ⟨w,p,I⟩ j)) :
    EarlierWrite H t.1 h z e := by
  obtain ⟨s,same,issuer⟩ := issuing H t.1
  have ready := Region.value_ready issuer (H.setup.tasks_jobs H.issued.2.2 s.1)
    (show z/128 < 2 by omega)
  refine earlier_commit he O issuer soft same ready ?_ lo hit use stamp
    (.pvDone issuer hj) (.received soft hj) le_rfl ?_ rfl ?_
  · change 128*(z/128) ≤ z ∧ z < 128*(z/128)+128
    omega
  · dsimp; omega
  · intro r head unit
    exact ⟨unit,.inr ⟨head,_,_,rfl,by dsimp; omega⟩⟩

theorem supplied (he : (k.prog d).Executes H.runs H.X)
    (bank : ∀ c o, o < 204800 → Sources H (sm c o))
    (O : Order H) (c h z : Nat) : Covered H c h z := by
  intro e hit iss rd
  have no := (unit_value he bank O.clock hit iss).simple rd
  obtain ⟨t,i,w,p,I,S,op,x,b,rfl,lo,use⟩ := tensor O.clock hit iss
  have noWrite : b = false := Bool.eq_false_iff.mpr fun eq => no (use.body.writes.mpr eq)
  subst b
  have jobs := H.setup.tasks_jobs H.issued.2.2 t.1
  cases use.site with
  | query hw _ hi inside =>
    refine earlier_issue he (Region.query_ready hw jobs hi) inside lo hit use ?_ rfl
    exact fun _ _ head unit _ => ⟨unit,head⟩
  | score hw _ _ inside d =>
    rcases d with ⟨rfl,_⟩|⟨_,bad⟩
    · refine earlier_issue he (Region.score_ready hw jobs) inside lo hit use ?_ rfl
      exact fun _ _ head unit acc => ⟨unit,.inl ⟨head,acc rfl⟩⟩
    · cases bad
  | product hw _ _ hu inside d =>
    rcases d with ⟨rfl,_⟩|⟨_,bad⟩
    · refine earlier_issue he (Region.value_ready hw jobs hu) inside lo hit use ?_ ?_
      · exact fun _ _ head unit acc => ⟨unit,.inl ⟨head,acc rfl⟩⟩
      · simp [Region.writer,Exec.pipes]
    · cases bad
  | fetch soft row hj hv inside =>
    obtain ⟨s,same,issuer⟩ := issuing H t.1
    have ready := Region.score_ready issuer (H.setup.tasks_jobs H.issued.2.2 s.1)
    refine earlier_commit he O issuer soft same ready ?_ lo hit use
      (.fetch soft use.visit hj) (.scoreFull issuer hj) (.scores soft hj) ?_ ?_ rfl ?_
    · change 400 ≤ z ∧ z < 464
      omega
    · exact Nat.le_succ _
    · dsimp; omega
    · intro r head unit
      exact ⟨unit,.inr ⟨head,_,_,rfl,by dsimp; omega⟩⟩
  | @scaleIn j u hw row hj nz hu inside =>
    exact received he O hw (by omega) lo hit use (j := j-1) (by omega)
      (.scale hw use.visit hj nz)
  | finalIn hw row ha inside =>
    have := two_le_tiles k w
    exact received he O hw (by omega) lo hit use (j := tiles k w-1) (by omega)
      (.finalIn hw use.visit)

end Lachesis.SparseAttention.Safety
#print axioms Lachesis.SparseAttention.Safety.supplied
