import Proofs.Snapshot.Fp8Gemm.CLC.Release
import Proofs.Snapshot.Fp8Gemm.CLC.Refill

/-! # The two orders that protect a slot on reuse -/
namespace Lachesis.Gemm.CLC
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {l : Fin 32}
  {x y : Actor} {n i : Nat}
variable {h : Host ℓ program a b c} (v : View h runs G) (u : Fin ℓ.nctas)
  {e f q : E} {m : Nat} {s : Fin 2} {z : Member}

/-- Selecting any reader in the destination proves both orders, even
when the buffer is reused many times. No induction over executions. -/
theorem before_refill (hx : x ∈ readers) (lt : n < m)
    (next : deposits v u x.1.1 (turn s m) e) :
    ∃ a y, reading v u x (turn s n) a ∧ deposits v u x.1.1 (turn s n) y ∧
      G.Cause a e ∧ G.Cause y e := by
  classical
  obtain ⟨q,g,i,_,_,ask,hq,hg,qg,gi,issued,async,dst⟩ := refilled v u next
  obtain ⟨lo,all⟩ := (matched v u).acquired (reuse v u ask)
  obtain ⟨b,hb,path⟩ := all n (lt_of_lt_of_le lt lo) (.reader x) ((recipient x).mpr hx)
  have credit : returnAt v u x (turn s n) b := hb.2
  obtain ⟨_,ev⟩ := credit_event v u credit
  obtain ⟨f,a,y,z,hf,fb,read,af,old,zf⟩ := released v u credit
  have sync := path.restricted hf ev hq hg fb qg
    ((v.cluster_own hf).trans (v.cluster_own hg).symm)
  have same : G.ctaOf e = G.ctaOf f := dst.trans (v.cta_own hf).symm
  have byte {l} (atL : l ∈ dataBytes ℓ u x.1.1 (turn s n)) :
      G.space l = .shared ∧ G.home l = G.ctaOf f :=
    ⟨(v.at_byte atL).1,(v.at_byte atL).2.trans (v.cta_own hf).symm⟩
  have cross : G.ProxyFence f g e := by
    obtain ⟨_,_,_,start,out⟩ := data_event v u next
    refine ⟨by simp [Exec.originCta,out,v.cta_own start,v.cta_own hg],?_⟩
    rw [hf,hg]
    refine ⟨async,?_⟩
    rw [Exec.Restricts,hf]
    exact ⟨.inr (by rw [Exec.Writes,Exec.acc?,out]; rfl),fun l mem => by
      rw [Exec.In,Exec.fp,out] at mem
      exact ⟨(v.at_byte mem).1,(v.at_byte mem).2.trans (v.cta_own hf).symm⟩⟩
  refine ⟨a,y,read,old.bytes,?_,?_⟩
  · obtain ⟨_,_,load⟩ := load_event v u read
    refine Protocol.return_before hf hg sync gi issued cross async same ?_ ?_ af.reach ?_ ?_
    · exact .inl (by rw [Exec.Reads,Exec.acc?,load]; rfl)
    · intro l mem
      rw [Exec.In,Exec.fp,load] at mem
      exact byte mem
    · exact .inl (by rw [Exec.proxy,load])
    · rintro rfl; cases read.2.2.symm.trans next.2
  · obtain ⟨_,_,_,_,_,start,put,done⟩ := old.issued
    have completed := (Copy.unit_completes start rfl put rfl done rfl).2
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,asyn,cta⟩ := refilled v u old.bytes
    refine Protocol.return_before hf hg sync gi issued cross async same ?_ ?_
      (completed.reach.path zf) (.inr ⟨asyn,cta.trans (v.cta_own hf).symm⟩) ?_
    · exact .inr (by rw [Exec.Writes,Exec.acc?,put]; rfl)
    · intro l mem
      rw [Exec.In,Exec.fp,put] at mem
      exact byte mem
    · rintro rfl
      have eq := (Name.unit.inj (old.bytes.2.symm.trans next.2)).2.1
      exact lt.ne (turn_inj _ ((pos_inc _ _).injective (Nat.add_right_cancel eq)))

end Lachesis.Gemm.CLC
