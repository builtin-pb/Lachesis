import Proofs.Snapshot.Fp8Gemm.Prologue.Origin
import Proofs.Snapshot.Fp8Gemm.Prologue.Readers

/-! # Publication at the first actual user of any physical mbarrier -/
namespace Lachesis.Gemm.Prologue
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {l : Fin 32}
  {y : Actor} {i j k : Nat}

  {h : Host ℓ program a b c} {v : View h runs G}
  {e : E} {m p q r₀ w off : Nat}
  {win : Nat → Nat → Fin 32}

open Traffic

/-- Include queries that are absent from the ledger, such as a first
probe whose blocking partner has not been admitted. The write side
only needs to give the instruction that issues a later object update. -/
theorem used (v : View h runs G) (u : Fin ℓ.nctas) (al : Aligned off)
    (later : ∀ {y}, G.Writes y → ¬G.IsInit y → (∃ p ∈ bytes u off 8, G.In y p) →
      ¬early v y → Uses v u y)
    (obj : G.obj e) (hit : ∃ p ∈ bytes u off 8, G.In e p) : Uses v u e := by
  obtain ⟨p,mem,point⟩ := hit
  by_cases wr : G.Writes e
  swap
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
    exact read_late v obj wr point
  have real : ¬G.IsInit e := by
    rintro ⟨_,_,init⟩
    simp [Exec.obj,Exec.acc?,init] at obj
  apply later wr real ⟨p,mem,point⟩
  intro first
  obtain ⟨⟨_,_,_,_,_,fresh⟩,_⟩ := origin v u al wr mem point first
  simp [Exec.obj,Exec.acc?,fresh,Op.obj,Op.mapR] at obj

theorem initialized (v : View h runs G) (u : Fin ℓ.nctas) (al : Aligned off)
    (later : ∀ {y}, G.Writes y → ¬G.IsInit y → (∃ p ∈ bytes u off 8, G.In y p) →
      ¬early v y → Uses v u y)
    (present : ∃ e, G.obj e ∧ G.fp e = bytes u off 8) :
    ∃ z t i, G.ev z = .own t (t,i) 0 (.acc ⟨bytes u off 8,.fresh (amount (ℓ.clusters.rank u) off)⟩) ∧
      (∀ e, G.Writes e → G.Overlap e z → early v e → e = z) ∧
      ∀ e, G.obj e → G.SameFp e z → G.Cause z e := by
  obtain ⟨win,elections⟩ := Warp.issued_winners v.issued v.met
  obtain ⟨t,i,rfl,only,make⟩ := assigned v u al elections
  obtain ⟨e,obj,fp⟩ := present
  obtain ⟨p,mem⟩ : ∃ p, p ∈ bytes t.1 off 8 := ⟨_,List.mem_map.mpr ⟨0,by simp,rfl⟩⟩
  have applies := used v t.1 al later obj ⟨p,mem,by rw [Exec.In,fp]; exact mem⟩
  obtain ⟨z,hz,fresh,_⟩ := published v elections (s := t) applies obj make
  have same : G.fp z = bytes t.1 off 8 := by rw [Exec.fp,fresh]; rfl
  refine ⟨z,_,_,fresh,?_,?_⟩
  · rintro a wr ⟨l,atA,atZ⟩ first
    rw [Exec.In,same] at atZ
    obtain ⟨_,s,k,pos,atHome,live,site⟩ := origin v t.1 al wr atZ atA first
    obtain ⟨rfl,rfl⟩ := only s k atHome live site
    exact v.index.inj (pos.trans hz.symm)
  intro a is word
  have atA := (word p).mpr (by rw [Exec.In,same]; exact mem)
  obtain ⟨y,hy,_,ok⟩ := published v elections (s := t)
    (used v t.1 al later is ⟨p,mem,atA⟩) is make
  obtain rfl := v.index.inj (hy.trans hz.symm)
  exact ok word

end Lachesis.Gemm.Prologue
