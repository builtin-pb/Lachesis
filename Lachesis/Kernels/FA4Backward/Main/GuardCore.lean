import Kernels.FA4Backward.Main.GuardHandle
import Kernels.FA4Backward.Main.GuardResources
import Kernels.FA4Backward.Main.GuardParam
import Kernels.FA4Backward.Main.LifePort
import Kernels.FA4Backward.Main.MeetingSafeClipped
import Kernels.FA4Backward.SafeLocal

/-! # Private memory protection from the two payload arguments

Split on physical location, including the padding between reserved
counters. The only ordinary word in the header is the TMEM handle.
The payload arguments see only performed accesses in their range. -/

namespace Lachesis.Backward.Main.Guard
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {e y o v w a q z : H.E} {i j k n m c d p r : Nat}
  {x : Ev Place} {l : Place}

variable {r' : Record} {st : List (Lachesis.Access Place Nat .unit)}
  {b : Lachesis.Access Place Nat .unit} {z' : Loc}
local notation "I" => ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host

variable
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (rounds : ∀ t, Active D t → ∀ k, Cluster.Events H (Cluster.sites D pos) t k)
    (all : S.prog.Executes H.runs H.X) (hc : S.prog.Complete H.runs)
    (prot : (plan D H pos).Protocol Word.mode H.X)

local notation "finished" => (S.prog.Executes H.runs H.X ∧ S.prog.Complete H.runs)

include emb rounds all prot in
theorem header (lt : p < 1024) (ni : ¬H.X.IsInit e)
    (hit : H.X.In e (some 1,sm c p)) :
    H.X.Protected (some 1,sm c p) finished := by
  have tag := (Option.some.inj (History.private_tag ni hit
    (by rw [Load.shared_space D]; decide))).symm
  have port {d q : Nat} (hp : q ∈ Init.offsets) (fp : H.X.fp e = sharedBytes d q 8) :
      H.X.Protected (some 1,sm c p) finished := by
    rw [In,fp] at hit
    exact Port.protect emb rounds prot hp hit
      (fun d _ remote => Life.port emb rounds all d.2 prot hp hit remote)
  cases Port.classify emb ni tag with
  | init hp _ fresh => exact port hp fresh.fp
  | use hp _ h => exact port hp h.fp
  | ordinary _ room =>
    have bound : 1024 ≤ p ∨ 288 ≤ p ∧ p < 292 := by simpa only [Port.clear,sm_eq] using room _ hit
    apply handle emb all (c:=c)
    exact mem_sharedBytes.mpr ⟨p-288,by omega,by rw [Nat.add_sub_of_le (by omega)]⟩

include emb rounds all prot in
theorem guarded
    (data : ∀ {c p} {e : H.E}, 1024 ≤ p → ¬H.X.IsInit e → H.X.IsMemOp e →
      H.X.In e (some 1,sm c p) → H.X.Protected (some 1,sm c p) finished)
    (cells : ∀ {c r n} {e : H.E}, ¬H.X.IsInit e → H.X.IsMemOp e →
      H.X.In e (some 1,.cell c r n) → H.X.Protected (some 1,.cell c r n) finished) :
    Guarded H := by
  have ok : H.Sound := .inl all
  refine ⟨?_,fun ni hm ht hf => clipped D ok ni hm ht hf,plan.phases D ok⟩
  rintro e ⟨o,l⟩ ni hm hit (tag : o = some 1)
  subst o
  rcases private_use D ok ni hit rfl with ⟨t,h,whereL⟩|⟨sp,init,_⟩
  · cases l with
    | heap => contradiction
    | byte v addr p =>
      rcases addr with _|⟨c,_|tid⟩
      · contradiction
      · change v = FA4Causal.smem at whereL
        subst v
        rw [← sm_eq] at hit ⊢
        rcases Nat.lt_or_ge p 1024 with low|high
        · exact header emb rounds all prot low ni hit
        exact data high ni hm hit
      contradiction
    | bar c b => exact Named.protect emb prot c b
    | cround c n =>
      change c = block t-block t%2 at whereL
      subst c
      have hc := cluster (done:=finished) rounds h n
      rw [Cluster.word,h.launch] at hc
      exact hc
    | meet c w μ m => exact Meeting.protect D ok c w μ m
    | alloc c n =>
      change c = block t-block t%2 ∧ n = 2 at whereL
      rw [whereL.1,whereL.2]
      exact allocator emb all (block t)
    | hand c =>
      change c = block t-block t%2 at whereL
      subst c
      exact hand emb all prot (block t)
    | wg c g => exact Wg.safe D ok
    | cell => exact cells ni hm hit
  exact param D ok rfl sp init

end Lachesis.Backward.Main.Guard
#print axioms Lachesis.Backward.Main.Guard.guarded
