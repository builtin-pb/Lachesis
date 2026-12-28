import Kernels.FA4Backward.Main.LifeOpen
import Kernels.FA4Backward.Main.ForwardSites

/-! # Each local handle has just one publishing lane

The even allocator deposits the handle at stage six. The odd
allocator writes its own copy at stage three after the handoff.
Both stores have a singleton stage in the grant record. -/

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


theorem handle_stage (g : Handle.Grant H t i)
    (ev : H.X.ev e = .own t (t,i) k x)
    (mem : l ∈ sharedBytes c 288 4) (hit : l ∈ x.fp) :
    block t = c ∧ lane t = 0 ∧ k = (if c%2 = 0 then 6 else 3) ∧
    (∃ n, x = .acc ⟨sharedBytes c 288 4,.write .weak n⟩) ∧
    ∀ name : H.E → Name S.Thread Place,
      (∀ e, S.prog.evAt H.runs (name e) = some ((H.X.ev e).mapE name)) →
      name e = .own t i k 0 := by
  obtain ⟨m,rec,hr,alloc,ok⟩ := g
  obtain ⟨u,p,legal,rr⟩ := Alloc.passed (Alloc.grant_clean t m) alloc ok
  have off : l ≠ (S.prog.env t).meet full m ∧ l ≠ Alloc.word (block t) ∧
      l ∉ Alloc.cells (block t) ∧ l ∉ Alloc.cells (block t+1) ∧ l ≠ Alloc.hand (block t) := by
    obtain ⟨_,_,rfl⟩ := mem_sharedBytes.mp mem
    simp [Alloc.word,Alloc.hand,Alloc.mem_cells,sm,shuffle_slot]
  obtain ⟨meet,word,cells,peer,hand⟩ := off
  have same (use : l ∈ sharedBytes (block t) 288 4) : block t = c := by
    obtain ⟨_,_,rfl⟩ := mem_sharedBytes.mp mem
    obtain ⟨_,_,eq⟩ := mem_sharedBytes.mp use
    simp [sm_eq] at eq
    exact eq.1
  have shape {j : Nat} (atJ : ownAt H.runs t i k j = some x) :
      j = 0 ∧ block t = c ∧ lane t = 0 ∧ k = (if c%2 = 0 then 6 else 3) ∧
      ∃ n, x = .acc ⟨sharedBytes c 288 4,.write .weak n⟩ := by
    by_cases lead : lane t = 0
    · rcases Nat.mod_two_eq_zero_or_one (block t) with even|odd
      · by_cases tail : p.num 1 = 0
        all_goals
          rcases k with _|_|_|_|_|_|_|_|_|_|k <;> rcases j with _|_|j <;>
            simp [ownAt,hr,rr,Alloc.grant,syncEvs,meetEv,lead,even,tail] at atJ
        all_goals subst x
        all_goals try (simp [Ev.fp,meet,word,cells,peer,hand] at hit; done)
        all_goals rw [← same hit,ite_eq_left even]
        all_goals exact ⟨rfl,rfl,lead,rfl,_,rfl⟩
      rcases k with _|_|_|_|_|_|_|k <;> rcases j with _|_|j <;>
        simp [ownAt,hr,rr,Alloc.grant,syncEvs,meetEv,lead,odd] at atJ
      all_goals subst x
      all_goals try (simp [Ev.fp,meet,hand] at hit; done)
      rw [← same hit,odd]
      exact ⟨rfl,rfl,lead,rfl,_,rfl⟩
    rcases k with _|_|_|k <;> rcases j with _|_|j <;>
      simp [ownAt,hr,rr,Alloc.grant,syncEvs,meetEv,lead] at atJ
    all_goals subst x
    all_goals simp [Ev.fp,meet] at hit
  obtain ⟨n,j,eq,hy⟩ := H.own ev
  have hn : n = i := (Prod.mk.inj eq).2.symm
  subst n
  obtain ⟨_,ct,lane,stage,op⟩ := shape hy
  refine ⟨ct,lane,stage,op,?_⟩
  intro name named
  obtain ⟨n,j,eq,no,hy⟩ := Prog.own_name named ev
  have hn : n = i := (Prod.mk.inj eq).2.symm
  subst n
  rwa [(shape hy).1] at no

end Lachesis.Backward.Main.Guard
#print axioms Lachesis.Backward.Main.Guard.handle_stage
