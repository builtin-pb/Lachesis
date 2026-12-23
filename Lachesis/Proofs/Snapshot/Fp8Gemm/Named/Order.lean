import Proofs.Snapshot.Fp8Gemm.Named.Ledger
import Proofs.Snapshot.Shared.Project.Units

/-! # The order a CTA barrier gives

Number a thread's records by how many times it has used the barrier. What a thread does before its use `m` reaches
whatever any thread of the crew does after its own use `m`. -/
namespace Lachesis.Project.Named
open Front Warp Exec Flow Protocol

variable {ℓ : KLaunch} {d : KDecoded} {E : Type}
  {runs : Seat ℓ → List (StepOut Loc)} {G : Exec (ids (Seat ℓ) Nat Nat Loc) E} {name : E → Name (Seat ℓ) Loc}
  {c : Nat} {b : BarId} {seats : Finset (Seat ℓ)} {n : Nat} {t t' : Seat ℓ} {i j m : Nat} {y : E} {q : Ev Loc}
  (I : Index (ℓ.prog d) runs G name) (C : Crew runs c b seats n) (ad : G.Admitted)
  (one : ∀ t ∈ seats, t.1.val = c)

include I C ad one

/-- The arrival of `t` and the wait of `t'` at use `m`, and the synchronization between them. -/
theorem passes (mem : t ∈ seats) (hj : Waits runs c b t' j) (eq : turn runs c b t' j = m)
    (pos : name y = .own t' j 3 0) :
    ∃ a i, Hit runs c b t i ∧ turn runs c b t i = m ∧ name a = .own t i 2 0 ∧ G.BasePath a y := by
  obtain ⟨_,u,v,_,_,hy,_⟩ := waited I C hj pos
  have M := matched I C ad
  obtain ⟨bound,all⟩ := M.acquired (w := ()) (n := m+1) (q := y) ⟨t',j,hj,by rw [eq],pos⟩
  obtain ⟨a,post,car⟩ := all m (by omega) t mem
  obtain ⟨i,w,hi,turnI,posA,ha⟩ := posted I C post
  refine ⟨a,i,hi,turnI,posA,?_⟩
  have cta : G.ctaOf a = G.ctaOf y := by
    rw [I.part.events.own_cta ha,I.part.events.own_cta hy]
    change t.1.val = t'.1.val
    rw [one t mem,one t' (C.member (C.only hj))]
  have moral : G.MorallyStrong a y := MorallyStrong.of_cta ha hy cta rfl rfl
  have sync : G.Sync a y := by
    refine Sync.of_obs (car.observes moral) (by rw [Exec.rel,Exec.acc?,ha]; rfl)
      (heads_own hy (by simp [Op.readOp]) (by simp [Op.query])) (by rw [Exec.acq,Exec.acc?,hy]; rfl) moral ?_
    rintro rfl
    cases ha.symm.trans hy
  exact sync.base (not_restrictedFence_acc ha) (not_restrictedFence_acc hy)

end Lachesis.Project.Named
