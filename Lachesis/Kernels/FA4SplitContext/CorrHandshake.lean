import Kernels.FA4SplitContext.SoftLink
import Kernels.FA4SplitContext.CorrNamedSlots

/-! # Recognizing the handshakes from issued records -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile
open Dispatch (Location Record)
variable {S : Launches} {t : S.Thread} {m pc n u v w q : Nat}
  {x y z h : List Location} {e : Env Reg Location} {r : Record}

inductive Handshake (t : S.Thread) (r : Record) (u : Nat) : Bool → Prop where
  | named (g : Fin 4) (out : Val) (hit :
      r.own[2]? = some [.acc ⟨[Soft.Link.row t.2.1.val u g], Soft.Link.bar out⟩]) :
      Handshake t r u true
  | sent (out : Val) (hit :
      r.own[0]? = some [.acc ⟨Soft.Link.bell t.2.1.val u, Soft.Link.update out⟩]) :
      Handshake t r u false

def NoHandshake (a : Entry Location) : Prop :=
  ∀ ⦃S : Launches⦄ ⦃t : S.Thread⦄ ⦃m r u mode⦄,
    u<2 → a.shape m r → Handshake t r u mode → False

namespace NoHandshake
theorem load : NoHandshake (read pc x v) := by
  rintro _ _ _ _ _ _ _ ⟨_,rfl⟩ h; cases h <;> simp [Soft.Link.update] at *

theorem twin : NoHandshake (twins pc x y v w) := by
  rintro _ _ _ _ _ _ _ ⟨_,_,rfl⟩ h; cases h <;> simp [Soft.Link.update] at *

theorem quad : NoHandshake (read4 pc x y z h q n v w) := by
  rintro _ _ _ _ _ _ _ ⟨_,_,_,_,rfl⟩ g; cases g <;> simp [Soft.Link.update] at *

theorem wait {odd} : NoHandshake (observe pc x odd) := by
  rintro _ _ _ _ _ _ _ ⟨_,_,rfl⟩ h; cases h <;> simp [Soft.Link.update] at *

theorem endStep : NoHandshake leave := by
  rintro _ _ _ _ _ _ _ rfl h; cases h <;> simp at *

theorem start : NoHandshake Tile.start := by
  rintro _ _ _ _ _ _ _ rfl h; cases h <;> simp at *

theorem fence {op} : NoHandshake (fenceAt pc op) := by
  rintro _ _ _ _ _ _ _ rfl h; cases h <;> simp at *

theorem meeting {g} : NoHandshake (exchange e pc g) := by
  rintro _ _ _ _ _ _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩|⟨rfl,_⟩⟩ h <;>
    cases h <;> simp [StepOut.fail,syncEvs,meetEv,Soft.Link.bar] at *

theorem wg {l} : NoHandshake (Tile.adjust e pc l) := by
  rintro _ _ _ _ _ _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ h <;>
    cases h <;> simp [StepOut.fail,syncEvs,meetEv,Soft.Link.bar] at *

theorem bar {id halt} (small : n ≠ 64) : NoHandshake (Prepare.named e pc id n halt) := by
  rintro _ _ _ _ _ _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ h <;> cases halt <;>
    cases h <;> simp [StepOut.fail,syncEvs,barEvs,meetEv,Soft.Link.bar,small] at *

theorem barrier : NoHandshake (Prepare.barrier e pc) := by
  rintro _ _ _ _ _ _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ h <;>
    cases h <;> simp [StepOut.fail,syncEvs,barEvs,meetEv,Soft.Link.bar] at *

theorem tc {kind ops check} : NoHandshake (tensor e pc q kind ops check) := by
  rintro _ _ _ _ _ _ _ ⟨_,_,_,_,rfl|⟨rfl,_⟩⟩ h <;>
    cases h <;> simp [syncEvs,meetEv,Soft.Link.bar] at *

theorem tcDone {store} : NoHandshake (tensorWait e pc store) := by
  rintro _ _ _ _ _ _ _ ⟨_,_,_,_,rfl|⟨rfl,_⟩⟩ h <;>
    cases h <;> simp [StepOut.fail,syncEvs,meetEv,Soft.Link.bar] at *

theorem scaled {vec} : NoHandshake (rescaled e pc q x vec v) := by
  rintro _ _ _ _ _ _ lt ⟨_,_,shape⟩ h
  exact tc lt shape h

theorem pair : NoHandshake (pairOut pc x y v w) := by
  rintro _ _ _ _ _ _ _ rfl h; cases h <;> simp at *

theorem single {allow} : NoHandshake (Combine.store pc x allow) := by
  rintro _ _ _ _ _ _ _ ⟨_,_,rfl⟩ h; cases h <;> simp [Soft.Link.update] at *

theorem four {fs allow} : NoHandshake (write4 pc fs allow) := by
  rintro _ t _ _ u _ _ ⟨vs,_,rfl⟩ h
  cases h with
  | named => simp at *
  | sent out hit =>
    have mem : Ev.acc ⟨Soft.Link.bell t.2.1.val u,Soft.Link.update out⟩ ∈
        ((fs.zip vs).map fun (l,x) => Ev.acc ⟨l,.write .weak (x % 2^32)⟩) := by
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hit
      rw [hit]
      exact List.mem_cons_self
    obtain ⟨⟨_,_⟩,_,eq⟩ := List.mem_map.mp mem
    cases eq

end NoHandshake

theorem shared_offset {a b x y : Nat} (eq : shared a x 8 = shared b y 8) : x=y := by
  have h := congrArg List.head? eq
  change some (some 1,Loc.byte "__dynamic_shmem__0" (some (a,none)) x) =
         some (some 1,Loc.byte "__dynamic_shmem__0" (some (b,none)) y) at h
  cases h
  rfl

theorem NoHandshake.releaseOther {a b : Nat} (lo : b ≠ 208) (hi : b ≠ 216) :
    NoHandshake (release pc (shared a b 8)) := by
  rintro _ t _ _ u _ hu ⟨v,rfl⟩ h
  cases h with
  | named => simp at *
  | sent out hit =>
    simp only [List.getElem?_cons_zero,Option.some.injEq,List.cons.injEq,
      Ev.acc.injEq,Access.mk.injEq] at hit
    have := shared_offset hit.1.1
    omega

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.NoHandshake.releaseOther
