import Kernels.AllReduce.TransferShape

/-! # The two accesses of an asynchronous copy

The copy's second event names its first as the source. The two event
names exhaust the unit, and determine the destination event uniquely. -/

namespace Lachesis.AllReduce.History
open Front

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {p : ℕ} {src dst : List Location} {v : Val}

theorem copy_events (full : S.prog.Executes H.runs H.X)
    (recp : (H.runs t)[p]? = some (Norm.copied src dst v)) :
    ∃ i f a, H.X.ev i = .own t (t,p) 0 (.issue .cpAsync) ∧
      H.X.ev f = .unit i ⟨src,.read .weak (.feed .src) v⟩ ∧ H.X.ev a = .unit i ⟨dst,.copy f⟩ ∧
      ∀ ⦃y x b⦄, H.X.ev y = .own t (t,p) 0 (.issue .cpAsync) → H.X.ev x = .unit y b →
        x = f ∨ x = a := by
  obtain ⟨name,inj,cov,valid,_⟩ := full
  obtain ⟨f,nf⟩ := cov (.unit t p 0 0) (by simp [Prog.evAt,recp,Norm.copied])
  obtain ⟨a,na⟩ := cov (.unit t p 0 1) (by simp [Prog.evAt,recp,Norm.copied])
  obtain ⟨i,⟨l,op⟩,ef,ni,eqf⟩ := Prog.unit_ev valid nf recp
    (b0 := ⟨src,.read .weak (.feed .src) v⟩) rfl
  obtain ⟨j,⟨m,op'⟩,ea,nj,eqa⟩ := Prog.unit_ev valid na recp
    (b0 := ⟨dst,.copy 0⟩) rfl
  have hji : j = i := inj (nj.trans ni.symm)
  subst j
  have issue : H.X.ev i = .own t (t,p) 0 (.issue .cpAsync) :=
    Prog.ev_own valid ni (by rw [ownAt,recp]; rfl)
  refine ⟨i,f,a,issue,?_,?_,?_⟩
  · cases op <;> simp [Op.mapR] at eqf
    obtain ⟨rfl,rfl,rfl,rfl⟩ := eqf
    exact ef
  · cases op' <;> simp [Op.mapR] at eqa
    obtain ⟨rfl,h⟩ := eqa
    obtain rfl := inj (h.trans nf.symm)
    exact ea
  intro y x b hy hx
  obtain ⟨s,n,u,k,rc,_,nx,hr,hu,ny,_⟩ := Prog.unit_name valid hx
  obtain ⟨q,l,eq,ey,_⟩ := Prog.own_name valid hy
  rw [ey] at ny
  cases ny
  obtain rfl : p = n := (Prod.mk.inj eq).2
  rw [recp] at hr
  cases hr
  rcases u with _|u <;> rcases k with _|_|k <;> simp [Norm.copied] at hu
  · exact .inl (inj (nx.trans nf.symm))
  · exact .inr (inj (nx.trans na.symm))

end Lachesis.AllReduce.History
