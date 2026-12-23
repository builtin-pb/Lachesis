import Proofs.Snapshot.Shared.Project.Head
import Proofs.Kit.Warp.Participants

/-! # Proving a shuffle result before proving the rest of the warp safe

Agreement can be justified by a *previous* offer at the same word.
An instruction after a fault is allowed to supply an offer. If its
thread also had to make a particular offer there, `Prog.Met` gives
equality without needing to rule out the later instruction.

The wait that yields all 32 participants is a separate step of the
argument. In a hang the full execution need not be admitted. Then a
thread taking another valid step already has its source lane.
-/

namespace Lachesis.Project
open Warp Flow Front

theorem prescribed {Th Cta Clu L R : Type} [Inhabited Cta]
    {P : Prog Th Cta Clu L R} {runs : Th → List (StepOut L)} {t i k j l o ins}
    (instanceOk : P.Met runs) (h : ownAt runs t i k j = some (.meet l o ins))
    (f : Fin 32 → Offer)
    (supplied : ∀ u m a b y other, ownAt runs u m a b = some (.meet l y other) →
       ∃ m' a' b' other', ownAt runs u m' a' b' = some (.meet l (f (P.env u).lane) other'))
    (q : Fin 32) {y : Offer} (present : ins q = some y) : y = f q := by
  have iff := instanceOk _ _ _ _ _ _ _ h
  obtain ⟨u,m,a,b,other,ev,lane⟩ := (iff q y).mp present
  obtain ⟨m',a',b',other',ev'⟩ := supplied u m a b y other ev
  subst q
  exact Option.some.inj (present.symm.trans ((iff _ _).mpr ⟨u,m',a',b',other',ev',rfl⟩))

variable {L : Type} {e : Env Nat L} {s z : State}
  {r : StepOut L} {d p w : Nat} {a : Src Nat}

/-- Invert a full-mask broadcast from lane zero, before reading any
guarantee about synchronization or even the presence of lane zero. -/
theorem Issued.broadcast
    (issued : Issued e s r z) (hf : s.fault = false)
    (line : e.code[s.pc]? = some (none,.shfl .idx d p a (.imm 0) (.imm 31) (.imm full)))
    (input : s.val e a = some w) (fits : w < 2^32) (ne : d ≠ p) :
    ∃ ins, (r.own[0]?).bind (·[0]?) = some (.meet (e.meet s.meets) ⟨s.pc,w⟩ ins) ∧
      (MeetOk s ins →
        (z.meets + z.fault.toNat = s.meets+1 ∧ z.clu = s.clu ∧ z.elected = s.elected) ∧
        (∃ v, (r.own[1]?).bind (·[0]?) =
         some (.acc ⟨[e.meet s.meets], .read .weak (.wait (.reached e.peers)) v⟩)) ∧
        (ins 0 = none → z.fault = true ∧ z.pc = s.pc) ∧
        ∀ o, ins 0 = some o → z.fault = false ∧ z.pc = s.pc+1 ∧ z.regs d = some o.arg) := by
  let empty : Meet := (fun _ => none,.num 0,.num 0)
  have ready : Ready e s := by
    apply Can.valid line rfl hf
    refine ⟨empty,?_⟩
    simp only [Instr.step,Option.bind_eq_bind,input,Option.bind_some]
    simp [meetStep,Instr.mask,TState.val,guard,full,Option.pure_def]
    split <;> exact ⟨_,_,rfl⟩
  obtain ⟨⟨ins,v,b⟩,result⟩ := took line rfl hf (ready.valid issued)
  have source : shflSrc .idx e.lane 0 31 = (0,true) := shflSrc_idx_last (b := 0) rfl rfl
  simp only [Instr.step,Option.bind_eq_bind,input,Option.bind_some,Nat.mod_eq_of_lt fits] at result
  simp [meetStep,Instr.mask,TState.val,guard,full,source,Option.pure_def] at result
  refine ⟨ins,?_⟩
  by_cases all : MeetOk s ins
  · simp [all] at result
    obtain ⟨rfl,rfl⟩ := result
    refine ⟨rfl,fun _ => ⟨?_,⟨b,rfl⟩,?_,?_⟩⟩
    · cases h : ins 0 <;> simp [TState.adv,TState.set,hf]
    · intro none
      rw [none]
      exact ⟨rfl,rfl⟩
    · intro o got
      rw [got]
      exact ⟨hf,rfl,by simp [TState.adv,TState.set,ne]⟩
  simp [all] at result
  obtain ⟨rfl,rfl⟩ := result
  exact ⟨rfl,fun yes => (all yes).elim⟩

end Lachesis.Project
