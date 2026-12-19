import Proofs.FA4Clc.Write.Owner
import Proofs.Kit.Barriers.Access.Data
import Proofs.Kit.Solo

/-!
# Protection of global data

A byte read by a tensor load has no writer after initialization.
Conversely a byte of O or LSE has a single noninitial access. The
copy's value matters only after the shared source reads are justified.
-/

namespace Lachesis.FA4Clc.Proof.Out

open Front Flow Flow.Barriers Exec.Protocol
open FA4 (Thread)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {win : Nat → Nat → Fin 32} {v : Fin ℓ.nctas → Mailbox.Stream}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {name : E → Name (Thread ℓ) Loc} {g : Schedule Cut LocalWord Nat}
  {e x : E} {l : Loc} {k b : Nat}

structure Store (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (name : E → Name (Thread ℓ) Loc)
    (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)) (win : Nat → Nat → Fin 32)
    (v : Fin ℓ.nctas → Mailbox.Stream) (l : Loc) (e : E) : Prop where
  writer : Writer tape win v l (name e)
  noRead : ¬G.Reads e
  plain : G.obj e = false ∧ ¬G.IsMbarInit e

def Heap (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (name : E → Name (Thread ℓ) Loc)
    (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)) (win : Nat → Nat → Fin 32)
    (v : Fin ℓ.nctas → Mailbox.Stream) (l : Loc) (e : E) : Prop :=
  FA4.Staging.Input d G e ∨ Store G name tape win v l e

theorem Heap.heap (h : Heap G name tape win v l e) (hl : G.In e l) : ∃ k b, l = .heap k b := by
  rcases h with input|store
  · exact input.heap hl
  have writer := store.writer
  generalize name e = x at writer
  cases writer with
  | scalar _ _ _ _ byte =>
    obtain ⟨_,_,loc⟩ := byte
    exact FA4.allocLoc_heap loc
  | tensor _ _ _ byte =>
    obtain ⟨_,_,_,_,_,_,_,loc⟩ := byte
    exact FA4.allocLoc_heap loc

variable (tr : Trace G tape win v) (hc : Contract ℓ d)
include tr hc

theorem Heap.input (read : FA4.Staging.Input d G e) (hl : G.In e l)
    (h : Heap G name tape win v l x) : FA4.Staging.Input d G x :=
  h.elim id fun write => (write.writer.separate tr hc read hl).elim

theorem Heap.source (classify : ∀ {e k b}, ¬G.IsInit e → G.IsMemOp e → G.In e (.heap k b) →
    Heap G name tape win v (.heap k b) e) (read : FA4.Staging.Input d G e)
    (hl : G.In e l) (hw : G.Writes x) (hx : G.In x l) : G.IsInit x := by
  obtain ⟨_,_,rfl⟩ := read.heap hl
  by_contra hi
  exact ((classify hi (.inr hw) hx).input tr hc read hl).no_write hw

theorem Heap.protected (hd : decodeKernelText text = .ok d) (checked : Checked d g)
    (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted)
    (inj : Function.Injective name)
    (classify : ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.In e (.heap k b) →
      Heap G name tape win v (.heap k b) e)
    (ni : ¬G.IsInit e) (mem : G.IsMemOp e) (hl : G.In e (.heap k b)) :
    G.Protected (.heap k b) ((ℓ.prog d).Complete runs) := by
  have cog := checked.ready.coherent hr he
  rcases classify ni mem hl with input|store
  · exact Input.read_only hc he ha hr cog input hl fun hi hm hx =>
      (classify hi hm hx).input tr hc input hl
  have unique {x} (hi : ¬G.IsInit x) (hm : G.IsMemOp x) (hx : G.In x (.heap k b)) : x = e := by
    rcases classify hi hm hx with read|write
    · exact (store.writer.separate tr hc read hx).elim
    exact inj (write.writer.unique tr hd hc store.writer)
  obtain ⟨data,num⟩ := checked.ready.data hr he ha (single_of hd).2 ni mem (.inr store.plain)
    fun _ _ h => store.noRead (Exec.reads_of_operand h)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro a x ne hw hm hi hi' ha hx _
    exact (ne ((unique hi (.inr hw) ha).trans (unique hi' hm hx).symm)).elim
  · intro r _ read hi _ hit
    obtain rfl := unique hi (.inl read) hit
    exact (store.noRead read).elim
  · intro _ x hi hm hit op hop
    obtain rfl := unique hi hm hit
    exact data.2.2 op hop fun hr => (store.noRead hr).elim
  · intro a x co _ obj hw hi hit hx
    by_cases init : G.IsInit a
    · obtain ⟨loc,val,ev⟩ := init
      simp only [Exec.In,Exec.fp,ev,List.mem_singleton] at hit
      subst loc
      rw [Exec.wv,ev,he.initial_value ev] at obj
      exact Bool.false_ne_true ((KLaunch.init_byte_obj ℓ d (l := .heap k b) (p := none) rfl).symm.trans obj)
    have same := (unique init (.inr (ha.wf.co_wf _ _ co).1) hit).trans (unique hi (.inr hw.1) hx).symm
    subst x
    exact ha.wf.co_irrefl _ co
  · intro _ x hi hm hit strong
    obtain rfl := unique hi hm hit
    exact (data.2.1 strong).elim
  · rintro _ x ⟨_,_,space,_⟩
    rw [he.space] at space
    rcases space with h|h <;> cases h
  intro fed _ x hw hi hit _
  obtain rfl := unique hi (.inr hw) hit
  obtain ⟨_,eq⟩ := num fed hw
  rw [eq]
  rfl

#print axioms Heap.protected
end Lachesis.FA4Clc.Proof.Out
