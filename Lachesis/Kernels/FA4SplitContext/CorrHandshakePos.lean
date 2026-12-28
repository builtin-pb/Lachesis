import Kernels.FA4SplitContext.CorrHandshakeQuiet
import Kernels.FA4SplitContext.CorrNamedOrder

/-! # Compositional inversion of issued handshakes -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile
open Dispatch (Location Record)
variable {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call} {p f a : Launched}
  {B : Block c} {k : KLaunch} {e : Env Reg Location} {x : Entry Location}
  {j u i d b z tid : Nat}

namespace Block
variable {H : History c S p f a} {xs ys : List (Entry Location)} {pc : Nat}

def Marks (H : History c S p f a) (B : Block c) (t : S.Thread) (i : Nat)
    (xs : List (Entry Location)) : Prop :=
  ∀ ⦃d x m r u mode⦄, u<2 → xs[d]? = some x → x.shape m r → Handshake t r u mode →
    ∃ j < turns c B.b B.s+2, i+d = if mode then slotAt H B t j u else ackAt H B t j u

theorem Marks.quiet (h : ∀ x ∈ xs, NoHandshake x) : Marks H B t i xs := by
  intro d x m r u mode hu hd shape hit
  exact (h x (List.mem_of_getElem? hd) hu shape hit).elim

theorem Marks.append (left : Marks H B t i xs) (right : Marks H B t (i+xs.length) ys) :
    Marks H B t i (xs++ys) := by
  intro d x m r u mode hu hd shape hit
  by_cases lt : d < xs.length
  · rw [List.getElem?_append_left lt] at hd
    exact left hu hd shape hit
  rw [List.getElem?_append_right (by omega)] at hd
  rw [show i+d = i+xs.length+(d-xs.length) by omega]
  exact right hu hd shape hit

theorem Marks.skip (silent : NoHandshake x) (tail : Marks H B t (i+1) xs) :
    Marks H B t i (x::xs) := by
  exact append (xs:=[x]) (.quiet (by simpa using silent)) tail

private theorem send_id {m mode v r}
    (shape : (release pc (shared v (208+8*u) 8)).shape m r)
    (hit : Handshake t r j mode) : j = u ∧ mode=false := by
  obtain ⟨_,rfl⟩ := shape
  cases hit with
  | named => simp at *
  | sent out h =>
    simp only [List.getElem?_cons_zero,Option.some.injEq,List.cons.injEq,
      Ev.acc.injEq,Access.mk.injEq] at h
    have := shared_offset h.1.1
    exact ⟨by omega,rfl⟩

private theorem named_id {m mode r} (hu : u<2) (hj : j<2)
    (shape : (Prepare.named (S.prog.env t) pc (slot t.2.2.val u) 64 true).shape m r)
    (hit : Handshake t r j mode) : j = u ∧ mode=true := by
  obtain ⟨_,_,_,_,rfl|⟨rfl,_⟩⟩ := shape
  · cases hit with
    | sent => simp [syncEvs,meetEv] at *
    | named g out h =>
      simp only [syncEvs,meetEv,barEvs,List.getElem?_cons_succ,List.getElem?_cons_zero,
        List.cons_append,List.nil_append,Option.some.injEq,List.cons.injEq,Ev.acc.injEq,
        Access.mk.injEq,History.bar,Soft.Link.row,Prod.mk.injEq,Loc.bar.injEq] at h
      have eq : slot t.2.2.val u = Soft.Link.id j g := by grind
      have same := congrArg Fin.val eq
      change t.2.2.val/32%4+(if u=0 then 3 else 7)=g.val+(if j=0 then 3 else 7) at same
      exact ⟨by split_ifs at same <;> omega,rfl⟩
  cases hit <;> simp [StepOut.fail,meetEv] at *

theorem Marks.step (head : ∀ ⦃m r u mode⦄, u<2 → x.shape m r → Handshake t r u mode →
    ∃ j < turns c B.b B.s+2, i = if mode then slotAt H B t j u else ackAt H B t j u)
    (tail : Marks H B t (i+1) xs) : Marks H B t i (x::xs) := by
  intro d y m r u mode hu hd shape hit
  cases d with
  | zero =>
    cases Option.some.inj hd
    exact head hu shape hit
  | succ d =>
    rw [show i+d.succ=i+1+d by omega]
    exact tail hu (by exact hd : xs[d]? = some y) shape hit

theorem Marks.send (hj : j<turns c B.b B.s+2) (at_ : i = ackAt H B t j u)
    (tail : Marks H B t (i+1) xs) :
    Marks H B t i (release pc (shared t.2.1.val (208+8*u) 8) :: xs) := by
  refine .step ?_ tail
  intro _ _ _ _ _ shape hit
  obtain ⟨rfl,rfl⟩ := send_id shape hit
  exact ⟨_,hj,at_⟩

theorem Marks.sync (hu : u<2) (hj : j<turns c B.b B.s+2) (at_ : i=slotAt H B t j u)
    (tail : Marks H B t (i+1) xs) :
    Marks H B t i (Prepare.named (S.prog.env t) pc (slot t.2.2.val u) 64 true :: xs) := by
  refine .step ?_ tail
  intro _ _ _ _ bound shape hit
  obtain ⟨rfl,rfl⟩ := named_id hu bound shape hit
  exact ⟨_,hj,at_⟩

end Block
end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.Marks.sync
