import Kernels.FA4SplitContext.CopyClassOrigin

import Kernels.FA4SplitContext.CorrHandshakeQuiet

/-! # Commands without a handoff credit -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress.Credit
open Front Flow Prepare Tile Loader Strip Corr.Fix
open Dispatch (Location Record)
variable {e : Env Reg Location} {pc n v j a k b t h : Nat} {x y z w : List Location}

def Wanted (r : Record) : Prop :=
  ∃ x o n tx v, 256≤o ∧ o<272 ∧
    Ev.acc ⟨shared x o 8,.rmw (.strong (.relaxed,.release) .cta) (.mb n tx) (some .ret) v⟩
      ∈ r.own.flatten

def Blank (s : Entry Location) : Prop :=
  ∀ ⦃m r⦄, s.shape m r → ¬Wanted r ∧
    (s.meets=0 → ∀ l o ins, Ev.meet l o ins ∉ r.own.flatten)

namespace Blank

@[simp] theorem load : Blank (read pc x v) := by
  rintro _ _ ⟨_,rfl⟩; simp [Wanted]

@[simp] theorem twin : Blank (twins pc x y v j) := by
  rintro _ _ ⟨_,_,rfl⟩; simp [Wanted]

@[simp] theorem quad : Blank (Prepare.read4 pc x y z w v j a k) := by
  rintro _ _ ⟨_,_,_,_,rfl⟩; simp [Wanted]

@[simp] theorem wait {odd} : Blank (observe pc x odd) := by
  rintro _ _ ⟨_,_,rfl⟩; simp [Wanted]

theorem arrive (hi : j<256 ∨ 272≤j) : Blank (release pc (shared t j 8) n) := by
  rintro _ _ ⟨_,rfl⟩
  refine ⟨?_,by simp⟩
  rintro ⟨x,o,n,tx,v,lo,lim,hit⟩
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_singleton,
    Ev.acc.injEq,Access.mk.injEq] at hit
  have same := Corr.Fix.shared_offset hit.1
  omega

@[simp] theorem endStep : Blank Tile.leave := by
  rintro _ _ rfl; simp [Wanted]

@[simp] theorem fence {op} : Blank (fenceAt pc op) := by
  rintro _ _ rfl; simp [Wanted]

@[simp] theorem meeting {g} : Blank (exchange e pc g) := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩|⟨rfl,_⟩⟩ <;>
    simp [show (exchange e pc g).meets=1 from rfl,StepOut.fail,syncEvs,meetEv,Wanted]

@[simp] theorem wg {l} : Blank (Tile.adjust e pc l) := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ <;>
    simp [show (Tile.adjust e pc l).meets=1 from rfl,StepOut.fail,syncEvs,meetEv,Wanted]

@[simp] theorem bar : Blank (Prepare.barrier e pc) := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ <;>
    simp [show (Prepare.barrier e pc).meets=1 from rfl,StepOut.fail,syncEvs,barEvs,meetEv,Wanted]

@[simp] theorem sync : Blank (warpSync e pc) := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ <;>
    simp [show (warpSync e pc).meets=1 from rfl,StepOut.fail,syncEvs,meetEv,Wanted]

@[simp] theorem waitStart : Blank Tile.start := by
  rintro _ _ rfl; simp [Wanted]

@[simp] theorem init : Blank (initFence pc) := by
  rintro _ _ rfl; simp [Wanted]

@[simp] theorem commit : Blank (Loader.mark pc (.commitGroup true)) := by
  rintro _ _ rfl; simp [Wanted]

@[simp] theorem readers : Blank (Loader.mark pc (.asyncWait (.groupRead 0))) := by
  rintro _ _ rfl; simp [Wanted]

@[simp] theorem seed {D} : Blank (Tile.seed pc D b j) := by
  rintro _ _ rfl; simp [Wanted]

@[simp] theorem edit {c kl field} : Blank (Tile.edit pc x c kl b field) := by
  rintro _ _ ⟨_,_,rfl,_⟩; simp [Wanted]


@[simp] theorem straight {X i c p} : Blank (direct pc c p t X n v j a k i) := by
  rintro _ _ ⟨_,_,rfl⟩
  simp [tileRec,Wanted]

@[simp] theorem mapped {i c p f} : Blank (indirect pc c p f t n v j a k i) := by
  rintro _ _ ⟨_,_,_,⟨tail,eq,fail⟩,_⟩
  constructor
  · rintro ⟨_,_,_,_,_,_,_,mem⟩
    rw [eq,List.flatten_cons,List.mem_append] at mem
    rcases mem with impossible|mem
    · simp at impossible
    obtain ⟨s,hs,hb⟩ := List.mem_flatten.mp mem
    simp [fail s hs] at hb
  intro _ _ _ _ mem
  rw [eq,List.flatten_cons,List.mem_append] at mem
  rcases mem with impossible|mem
  · simp at impossible
  obtain ⟨s,hs,hb⟩ := List.mem_flatten.mp mem
  simp [fail s hs] at hb

@[simp] theorem named {id halt} : Blank (Prepare.named e pc id n halt) := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ <;> cases halt <;>
    simp [show ∀ a, (Prepare.named e pc id n a).meets=1 from fun _ => rfl,StepOut.fail,syncEvs,barEvs,meetEv,Wanted]

@[simp] theorem tc {kind ops check} : Blank (tensor e pc v kind ops check) := by
  rintro _ _ ⟨_,_,_,_,rfl|⟨rfl,_⟩⟩ <;> simp [show (tensor e pc v kind ops check).meets=1 from rfl,StepOut.fail,syncEvs,meetEv,Wanted]

@[simp] theorem tcDone {store} : Blank (tensorWait e pc store) := by
  rintro _ _ ⟨_,_,_,_,rfl|⟨rfl,_⟩⟩ <;> simp [show (tensorWait e pc store).meets=1 from rfl,StepOut.fail,syncEvs,meetEv,Wanted]

@[simp] theorem scaled {vec} : Blank (rescaled e pc a x vec v) := by
  rintro _ _ ⟨_,_,shape⟩
  exact tc shape

@[simp] theorem pair : Blank (pairOut pc x y v n) := by
  rintro _ _ rfl; simp [Wanted]

@[simp] theorem single {allow} : Blank (Combine.store pc x allow) := by
  rintro _ _ ⟨_,_,rfl⟩; simp [Wanted]

@[simp] theorem four {fs allow} : Blank (write4 pc fs allow) := by
  rintro _ _ ⟨vs,_,rfl⟩
  constructor
  · rintro ⟨_,_,_,_,_,_,_,hit⟩
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at hit
    obtain ⟨⟨_,_⟩,_,eq⟩ := List.mem_map.mp hit
    cases eq
  intro _ _ _ _ hit
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at hit
  obtain ⟨⟨_,_⟩,_,eq⟩ := List.mem_map.mp hit
  cases eq

end Blank
variable {S : Launches} {c : FA4SplitContext.Call} {p f : Launched} {t : S.Thread}
  {e : Env Reg Location} {winner : Fin 32} {k fk : KLaunch}
  {pc x r h n top i j b prev tx : Nat} {ls : List Location}
  {es xs : List (Entry Location)} {y : Entry Location}

def Clears (es : List (Entry Location)) := ∀ y ∈ es, Blank y

namespace Clears

@[simp] theorem nil : Clears [] := by simp [Clears]
@[simp] theorem cons : Clears (y::xs) ↔ Blank y ∧ Clears xs := by simp [Clears]
@[simp] theorem append : Clears (es++xs) ↔ Clears es ∧ Clears xs := List.forall_mem_append

end Clears
end Lachesis.FA4SplitContext.Tile.Matrix.Progress.Credit
