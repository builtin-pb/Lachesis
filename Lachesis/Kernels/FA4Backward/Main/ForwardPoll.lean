import Kernels.FA4Backward.Main.Plan
import Kernels.FA4Backward.Main.NamedReady
import Kernels.FA4Backward.Ring.Last

/-! # Passing a parity wait

The phase just requested needs every participant, not a sum of
weights without identities. Exclude the following complete phase
as well. In phase zero the nonblocking test already present in
the prefix identifies the live object. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Exec Script Warp Named

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j k m p c : Nat} {b : σ.E} {sc : Scope} {rd : Rd}

theorem polling (pending : Pending σ D t i)
    (ha : (actions D t)[i]? = some (.poll (sharedBytes c p 8) sc (m%2 == 0) rd)) :
    ∃ b j v, σ.X.Blocked σ.D σ.G b ∧
      σ.X.ev b = .own t (t,j) 1 (.acc ⟨sharedBytes c p 8,
        .read (.strong rd sc) (.wait (.parity (m%2 == 0))) v⟩) ∧
      ∃ a u, σ.H.X.ev a = .own t (t,j) 0 (.acc ⟨sharedBytes c p 8,
        .read (.strong .relaxed sc) (.test (.parity (m%2 == 0))) u⟩) := by
  obtain ⟨x,hx,b,wait,bad,j,k,d,y,r,ev,hr,atY,sh⟩ := pending
  cases Option.some.inj (hx.symm.trans ha)
  obtain ⟨⟨u,rfl⟩,_⟩ := sh
  have block := wait.1.2.1
  rcases k with _|_|k <;> cases d <;> simp [pollRecord] at atY
  · subst y
    simp [blocks,acc?,ev,Op.blocks] at block
  subst y
  obtain ⟨a,ea⟩ := σ.before_wait wait.1 ev (n:=0) (j:=0)
    (y:=.acc ⟨sharedBytes c p 8,.read (.strong .relaxed sc)
      (.test (.parity (m%2 == 0))) (u.own 0)⟩)
    (.inr ⟨rfl,by decide⟩) (by rw [ownAt,hr]; rfl)
  exact ⟨b,j,_,bad,ev,a,_,ea⟩

theorem next_phase
    (prot : (plan D σ.H pos).Protocol Word.mode σ.H.X)
    (ha : (actions D t)[i]? = some (.poll (sharedBytes c p 8) sc ((m+1)%2 == 0) rd))
    (complete : (plan D σ.H pos).Full Word.mode (.mb c p) m)
    (missing : ¬ (plan D σ.H pos).Full Word.mode (.mb c p) (m+1)) :
    ¬ Pending σ D t i := by
  intro pending
  obtain ⟨b,j,v,bad,ev,_⟩ := polling pending ha
  obtain ⟨a,seat⟩ := complete 0 (Ring.Mode.valid_slots (prot.valid _ _))
  obtain ⟨z,word⟩ := prot.word _ ⟨a,.inl ⟨_,_,seat⟩⟩
  have same : ∀ l, σ.X.In b l ↔ σ.H.X.In z l := by
    intro l
    have bytes := (fp_own ev).trans (Reduction.shared_map S c p 8)
    rw [← word.arr a ⟨_,_,seat⟩ l,In,In,plan.arr_bytes seat,bytes]
    rfl
  exact (Ring.Plan.Protocol.parity_answer (m:=m+1) (fun _ => trivial) prot σ.H.ok word
    plan.unnamed same ⟨_,_,_,_,_,_,_,ev⟩ (fun n eq => by cases eq; exact complete)
    missing).not_blocked bad

theorem first_phase
    (prot : (plan D σ.H pos).Protocol Word.mode σ.H.X)
    (ha : (actions D t)[i]? = some (.poll (sharedBytes c p 8) sc true rd))
    (installed : ∀ a j u, σ.H.X.ev a = .own t (t,j) 0 (.acc ⟨sharedBytes c p 8,
        .read (.strong .relaxed sc) (.test (.parity true)) u⟩) →
      ∃ z, (plan D σ.H pos).Word σ.H.X (.mb c p) z ∧ σ.H.X.SameFp a z)
    (missing : ¬ (plan D σ.H pos).Full Word.mode (.mb c p) 0) :
    ¬ Pending σ D t i := by
  intro pending
  obtain ⟨b,j,v,bad,ev,a,u,ea⟩ := polling (m:=0) pending ha
  obtain ⟨z,word,fp⟩ := installed _ _ _ ea

  have same : ∀ l, σ.X.In b l ↔ σ.H.X.In z l := by
    intro l
    have bytes := (fp_own ev).trans (Reduction.shared_map S c p 8)
    have initial := (fp_own ea).trans (Reduction.shared_map S c p 8)
    rw [← fp l,In,In,bytes,initial]
  exact (Ring.Plan.Protocol.parity_answer (m:=0) (fun _ => trivial) prot σ.H.ok word
    plan.unnamed same ⟨_,_,_,_,_,_,_,ev⟩ (by intro n e; omega)
    missing).not_blocked bad

theorem single (prot : (plan D σ.H pos).Protocol Word.mode σ.H.X)
    (ha : (actions D t)[i]? = some (.poll (sharedBytes c p 8) sc false))
    (port : p ∈ [112,120,296,328])
    (complete : (plan D σ.H pos).Full Word.mode (.mb c p) 0) :
    ¬ Pending σ D t i := by
  apply next_phase (m:=0) prot ha complete
  intro all
  obtain ⟨a,arr⟩ := all 0 (Ring.Mode.valid_slots (prot.valid _ _))
  obtain ⟨_,_,_,site,eq,_⟩ := plan.pulse (by simp [Pulse.offsets] at port ⊢; omega) arr
  obtain ⟨rfl,rfl⟩ := Word.mb.inj eq
  exact Nat.succ_ne_zero _ (site.single port)

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.next_phase
#print axioms Lachesis.Backward.Main.Forward.single
