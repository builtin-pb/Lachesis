import Kernels.FA4Backward.Main.LifeWait

/-! # The eleven loader words, including the final drain -/

namespace Lachesis.Backward.Main.Life
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {e y o v w a q z : H.E} {i j k n m c d p r : Nat}
  {x : Ev Place} {l : Place}


variable
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (rounds : ∀ t, Active D t → ∀ k, Cluster.Events H (Cluster.sites D pos) t k)
    (all : S.prog.Executes H.runs H.X) (hc : S.prog.Complete H.runs)
    (prot : (plan D H pos).Protocol Word.mode H.X)

open Load

include emb all hc prot in
theorem input (pay : Load.Arr D H pos (.mb c p) i k a) :
    ∃ y, H.X.IsExit y ∧ H.X.ctaOf y = (1,c) ∧ H.X.BaseOrBefore a y := by
  have arr : (plan D H pos).arr (.mb c p) i k a := .inl pay
  obtain ⟨t,z,b,d,ticket,eq,_⟩ := pay
  cases eq
  have h := ticket.active
  have base := ticket.blockEq
  have same : c-c%2 = block t-block t%2 := by
    unfold Feed.fromBlock at base
    cases b
    · simp only [Bool.false_eq_true,↓reduceIte] at base
      split at base <;> omega
    by_cases vote : z.extra c k = true
    · obtain ⟨_,even,_⟩ : z.localWord = false ∧ c%2 = 0 ∧ k = 1 := of_decide_eq_true vote
      simp [vote] at base
      omega
    simp [vote] at base
    rw [base]
  have bound {u : S.Thread} (hu : block u = c) : i < work D u := by
    rw [work_eq (t:=t) D (by rw [hu,same])]
    exact ticket.turn
  cases b with
  | false =>
    obtain ⟨u,hu,cu,tid⟩ := peer h same (by decide : 416 < 512)
    refine load_done (b:=true) (j:=i+1) (z:=z) emb all hc prot arr hu cu ?_ ?_ rfl
    · change warp u = 13
      rw [warp,tid]
    exact ⟨bound cu,fun eq => by cases (ticket.kt eq).1⟩
  | true =>
    have valid (u : S.Thread) (cu : block u = c) : z.Valid false (work D u) i :=
      ⟨bound cu,fun eq => ⟨rfl,(ticket.kt eq).2⟩⟩
    by_cases localWord : z.localWord
    · obtain ⟨u,hu,cu,tid⟩ := peer h same (by decide : 128 < 512)
      refine load_done (b:=false) (z:=z) emb all hc prot arr hu cu ?_ (valid u cu) rfl
      simp [Feed.roleOf,localWord,warp,tid]
    obtain ⟨u,hu,cu,tid⟩ := peer h same (by decide : 384 < 512)
    refine load_done (b:=false) (z:=z) emb all hc prot arr hu cu ?_ (valid u cu) rfl
    simp [Feed.roleOf,localWord,warp,tid]

end Lachesis.Backward.Main.Life
#print axioms Lachesis.Backward.Main.Life.input
