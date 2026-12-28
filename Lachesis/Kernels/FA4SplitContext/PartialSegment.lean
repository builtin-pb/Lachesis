import Kernels.FA4SplitContext.PartialRead
import Kernels.FA4SplitContext.Text

/-! # Walking an arithmetic stretch of the decoded forward text

All instructions in a stretch read earlier or supplied registers,
write once, have a step, and leave the rest of the state unchanged.
The returned facts refer to the same valuation for every register.
-/

namespace Lachesis.FA4SplitContext.Partial.Read
open Front Flow
open FA4Causal (segOk Held Same bitsOf bitsOf_mem lookup_mem fr)
variable {L Q T : Type} {e : Env Reg L} {Ok : State → StepOut L → Prop}
  {P : Plan L Q T} {K : State → Prop} {q : Q} {n m pc len : Nat} {b : Regs}

def Facts (f : Nat → Nat) (pc len : Nat) : Prop :=
  ∀ p, (Nat.ble pc p && Nat.blt p (pc+len)) = true → fact f (forward.line p).2

private theorem run (text : OfText e forward.line 5309 0) :
    ∀ {len pc S S' : Nat} {s : State}, segOk forward.line len pc S = some S' →
    pc + len ≤ 5309 → At K s pc m [] → Held S s →
    (∀ z, At K z (pc + len) m [] → Held S' z → Same S s z →
      (∀ f, (∀ r v, z.regs r = some v → f r = v) → Facts f pc len) →
      Sim e Ok P n z q) → Sim e Ok P (n+len) s q
  | 0, pc, S, S', s, hc, _, ha, hs, cont => by
    cases hc
    refine cont s ha hs (fun _ _ => rfl) ?_
    intro f _ p hp
    simp [Nat.ble_eq,Nat.blt_eq] at hp
    omega
  | len+1, pc, S, S', s, hc, hp, ha, hs, cont => by
    unfold segOk at hc
    split at hc
    · rename_i S1 h1
      have hl := ha.fetch text (Nat.ble_eq_true_of_le (by omega)) rfl
      obtain ⟨hg,can,hS,did⟩ := line (e:=e) (g:=(forward.line pc).1)
        (i:=(forward.line pc).2) h1 text.window hs
      have hg' : Guard.eval e s (forward.line pc).1 = some true := by rw [hg]; rfl
      refine .inr (.inr ⟨can.valid hl hg',fun r z hv _ => .inl ?_⟩)
      obtain ⟨rfl,e1,e2,e3,hz,h2,hL⟩ := did r z (took hl hg' hv)
      refine ⟨P.idle,q,by rw [e2]; exact P.idles _ _,?_⟩
      refine run text hc (by omega) ⟨by rw [e1,ha.pc],by rw [e2,ha.mt],nofun,by rw [e3]; exact ha.rest⟩
        hz fun y hy hy1 hy2 hy3 => ?_
      refine cont y (by rwa [show pc+(len+1)=pc+1+len by omega]) hy1
        (h2.trans (hy2.sub hS)) ?_
      intro f hf p hp
      simp only [Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at hp
      rcases Nat.eq_or_lt_of_le hp.1 with rfl|lt
      · exact hL y hy2 f hf
      exact hy3 f hf p (by simp only [Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq]; omega)
    contradiction

theorem segment (text : OfText e forward.line 5309 0) (len : Nat) (ks want : List Nat)
    (hk : b.map Prod.fst = ks)
    (hc : (Nat.ble (pc+len) 5309 && (segOk forward.line len pc (bitsOf ks)).any fun S =>
      want.all S.testBit) = true)
    (next : ∀ f, Facts f pc len → (∀ r v, b.lookup r = some v → f r = v) →
      Go e Ok P K n (pc+len) m (fr want f ++ b) q) :
    Go e Ok P K (n+len) pc m b q := by
  intro s hs
  subst ks
  simp only [Bool.and_eq_true,Nat.ble_eq,List.all_eq_true,Option.any_eq_true] at hc
  obtain ⟨hp,S,hS,hw⟩ := hc
  refine run text hS hp ⟨hs.pc,hs.mt,nofun,hs.rest⟩ (fun r hr => ?_) fun z hz h1 h2 h3 => ?_
  · obtain ⟨v,hv⟩ := lookup_mem.2 (bitsOf_mem.1 hr)
    rw [hs.kn hv]; rfl
  let f := fun r => (z.regs r).getD 0
  have kn : Knows z b := fun r v hr =>
    (h2 r (bitsOf_mem.2 (lookup_mem.1 ⟨v,hr⟩))).trans (hs.kn hr)
  have hf : ∀ r v, z.regs r = some v → f r = v := fun r v hv => by unfold f; rw [hv]; rfl
  refine next f (h3 f hf) (fun _ _ h => hf _ _ (kn h))
    z ⟨hz.pc,hz.mt,?_,hz.rest⟩
  intro r v hr
  clear next h3
  induction want with
  | nil => exact kn hr
  | cons x xs ih =>
    change List.lookup r ((x,f x)::(fr xs f ++ b)) = _ at hr
    rw [List.lookup_cons] at hr
    split at hr
    · next eq =>
      cases hr; cases beq_iff_eq.mp eq
      obtain ⟨u,hu⟩ := Option.isSome_iff_exists.1 (h1 r (hw r (.head _)))
      rw [hf _ _ hu]
      exact hu
    exact ih (fun y hy => hw y (.tail _ hy)) hr

end Lachesis.FA4SplitContext.Partial.Read
