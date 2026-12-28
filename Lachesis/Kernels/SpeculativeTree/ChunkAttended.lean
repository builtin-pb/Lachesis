import Kernels.SpeculativeTree.ChunkAccept

/-! # The argument, wait and possible failure of an issued offer

Offers at a single program point in one state have the same argument.
A successful step has a wait and thus, when present, every lane has
offered. A failed step can touch only the rendezvous word. -/
namespace Lachesis.SpeculativeTree.Meet
open Front Warp

variable {S : Launches} {n : Nat} {calls : Nat → Batch}
    {H : History S programs n calls} {t : S.Thread} {i : Nat}
    {s z : TState Reg} {r : Record} {l : Location} {o : Offer} {ins : Offers}

def Posted (t : S.Thread) (x : Nat) (r : Record) : Prop :=
  ∀ l o ins, MeetR r l o ins → o.arg = x ∧
    (r ≠ refused l o ins → ∃ sem v μ, (r.own[1]?).bind (·[0]?) = some
      (.acc ⟨[l],.read sem (.wait (.reached ((S.prog.env t).peers μ))) v⟩) ∧
      ∃ m, l = (S.prog.env t).meet μ m) ∧
    (r ≠ refused l o ins → (∀ q, (ins q).isSome) → r.fails = false) ∧
    (r.fails = true → ∀ k j : Nat, ∀ a : Access Location Empty .thread,
      (r.own[k]?).bind (·[j]?) = some (.acc a) → a.fp = [l])

private theorem posted {op : Instr Reg} {x : Nat} {ord : Bool} {u : Told}
    {c : Pick} {post : Option (TState Reg)}
    (step : meetStep (S.prog.env t) s op x ord u c [] post = some (r,z))
    (ready : (∀ q, (u.ins q).isSome) → post.isSome) :
    Posted (S:=S) t x r := by
  obtain ⟨_,eq,_⟩ := meetStep_read step
  rw [← eq]
  cases test : MeetOk s u.ins
  · intro l o a h
    obtain ⟨st,hs,hm⟩ := h.mem
    simp [StepOut.fail] at hs
    rcases hs with rfl|rfl <;> simp [meetEv] at hm
    obtain ⟨rfl,rfl,rfl⟩ := hm
    refine ⟨rfl,fun h => (h rfl).elim,fun h => (h rfl).elim,?_⟩
    intro _ k j a hit
    rcases k with _|_|k <;> cases j <;> simp [StepOut.fail,meetEv] at hit
  simp only [Bool.and_self,↓reduceIte,List.append_nil]
  cases post with
  | some val =>
    intro l o a h
    obtain ⟨st,hs,hm⟩ := h.mem
    simp [syncEvs] at hs
    rcases hs with rfl|rfl <;> simp [meetEv] at hm
    obtain ⟨rfl,rfl,rfl⟩ := hm
    exact ⟨rfl,fun _ => ⟨_,_,_,rfl,_,rfl⟩,fun _ _ => rfl,by intro h; cases h⟩
  | none =>
    intro l o a h
    obtain ⟨st,hs,hm⟩ := h.mem
    simp [StepOut.fail,syncEvs] at hs
    rcases hs with rfl|rfl|rfl <;> simp [meetEv] at hm
    obtain ⟨rfl,rfl,rfl⟩ := hm
    refine ⟨rfl,fun _ => ⟨_,_,_,rfl,_,rfl⟩,fun _ h => (Bool.false_ne_true (ready h)).elim,?_⟩
    intro _ k j a hit
    rcases k with _|_|_|k <;> rcases j with _|_|j <;>
      simp [StepOut.fail,syncEvs,meetEv] at hit <;> subst a <;> rfl

private theorem bar {u : Told} {c : Pick}
    (step : (Instr.bar (.imm 0) (.imm 0) .sync).step (S.prog.env t) s u c = some (r,z)) :
    Posted (S:=S) t 0 r := by
  rw [Dispatch.Bar.step] at step
  split at step
  · cases step
    intro l o a h
    obtain ⟨st,hs,hm⟩ := h.mem
    simp [Dispatch.Bar.arrival,barEvs,syncEvs] at hs
    rcases hs with rfl|rfl|rfl|rfl <;> simp [meetEv] at hm
    obtain ⟨rfl,rfl,rfl⟩ := hm
    exact ⟨rfl,fun _ => ⟨_,_,_,rfl,_,rfl⟩,fun _ _ => rfl,by intro h; cases h⟩
  cases step
  intro l o a h
  obtain ⟨st,hs,hm⟩ := h.mem
  simp [Dispatch.Bar.failed] at hs
  rcases hs with rfl|rfl <;> simp at hm
  obtain ⟨rfl,rfl,rfl⟩ := hm
  refine ⟨rfl,fun h => (h rfl).elim,fun h => (h rfl).elim,?_⟩
  intro _ k j a hit
  rcases k with _|_|k <;> cases j <;> simp [Dispatch.Bar.failed] at hit

def offerAt (env : Env Reg Location) (s : TState Reg) : Instr Reg → Option Nat
  | .bar .. | .barWarp .. => some 0
  | .shfl _ _ _ a .. | .redux _ _ _ a _ => (s.val env a).map (· % 2^32)
  | .vote _ _ a neg _ => (s.val env a).map fun v => if ((v != 0) != neg) then 1 else 0
  | _ => none

theorem posts (H : History S programs n calls) {g op}
    (ln : (S.prog.env t).code[s.pc]? = some (g,op))
    (v : Valid (S.prog.env t) s r z)
    (hit : MeetR r l o ins) :
    offerAt (S.prog.env t) s op = some o.arg ∧ Posted (S:=S) t o.arg r := by
  obtain ⟨g',op',line',facts⟩ := stepFacts v
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (line'.symm.trans ln))
  obtain ⟨mask,on_,_,_,_,_⟩ := facts.meet _ _ _ hit
  rw [Valid,line'] at v
  obtain ⟨u,c,step⟩ := v
  simp only [Lachesis.step,on_,Option.bind_eq_bind,Option.bind_some,↓reduceIte] at step
  rcases line H line' with same|ordinary|extra
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    have a := bar step
    rw [(a _ _ _ hit).1]
    exact ⟨rfl,a⟩
  · cases op' <;> try contradiction
    case shfl =>
      simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
      obtain ⟨x,hx,_,_,_,_,step⟩ := step
      have a := posted step (fun h => by rw [Option.isSome_map]; exact h _)
      rw [(a _ _ _ hit).1]
      exact ⟨by rw [offerAt,hx]; rfl,a⟩
    case vote =>
      simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
      obtain ⟨x,hx,step⟩ := step
      have a := posted step (fun _ => rfl)
      rw [(a _ _ _ hit).1]
      exact ⟨by rw [offerAt,hx]; rfl,a⟩
    case barWarp =>
      simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
      obtain ⟨_,_,_,_,step⟩ := step
      have a := posted step (fun _ => rfl)
      rw [(a _ _ _ hit).1]
      exact ⟨rfl,a⟩
  cases op' <;> cases extra
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
  obtain ⟨x,hx,step⟩ := step
  have a := posted step (fun _ => rfl)
  rw [(a _ _ _ hit).1]
  exact ⟨by rw [offerAt,hx]; rfl,a⟩

end Lachesis.SpeculativeTree.Meet
