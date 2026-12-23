import Proofs.FA4.Flow.Location
import Proofs.FA4.Allocator.Protect
import Proofs.FA4.Protocol.Protected
import Proofs.FA4.Stats.Protected
import Proofs.FA4.Warp.Protect
import Proofs.FA4.Staging.Protected

/-!
# Safety of the memory used by FA4

The event proof classifies a clipped access even when there is no location to
look up. Otherwise the location determines which proof applies to *all* of
its users. In particular, the slot in shared memory is part of the allocator
argument, and a cell in Tensor Memory can be touched by both the allocator
and the matrix instructions.
-/

namespace Lachesis.FA4.Cut

open Lachesis.Front (KDecoded KLaunch Loc)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {table : Census} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {e : E} {l : Loc}

private theorem Footprint.empty (M : Matrix.Execution d f G) (cog : ∀ e, ¬G.IsNc e)
    (h : Footprint d f G e) (hf : G.Fed) (hm : G.IsMemOp e) (hz : G.fp e = []) :
    G.Data e ∧ (G.Writes e → (G.wv e).owed = false) := by
  cases h with
  | parameter hd hw _ => exact ⟨hd,fun hw' => (hw hw').elim⟩
  | sync hn _ => exact (hn hm hz).elim
  | register h =>
    obtain ⟨_,_,_,_,_,he⟩ := h
    simp [Exec.fp,he,Ev.fp] at hz
  | alloc _ hn _ => exact (hn hz).elim
  | stage h => exact ⟨h.data,h.owed M cog hf⟩
  | heap h => exact ⟨h.data,h.owed M cog hf⟩
  | matrix h =>
    refine ⟨h.data,fun hw => ?_⟩
    obtain ⟨_,he⟩ := h.writes_num hw
    rw [he]
    rfl
  | stats h =>
    refine ⟨h.data,fun hw => ?_⟩
    obtain ⟨_,he⟩ := h.writes_num hw
    rw [he]
    rfl

private theorem Book.protected (h : Book (inspectAll table) d f)
    (P : Protocol.Context d f G) (M : Matrix.Execution d f G) (A : Allocator.Context d f G)
    (hn : ∀ t, ((ℓ.prog d).env t).NoCancel) (cog : ∀ e, ¬G.IsNc e)
    (hi : ¬G.IsInit e) (hl : G.In e l) : G.Protected l ((ℓ.prog d).Complete runs) := by
  have hd := h.input.decode
  have hc := h.input.contract
  have T := Staging.trace hd hc (h.check Labels.matrix)
  have heap : ∀ {e k b}, ¬G.IsInit e → G.IsMemOp e → G.In e (.heap k b) → Global.Touch d f G e :=
    fun hi _ hl => h.uses M.events hi hl
  have hu {x} (hx : ¬G.IsInit x) (hl : G.In x l) := h.uses M.events hx hl
  have use := hu hi hl
  cases l with
  | bar => exact P.protected M.matrix (fun h => h)
  | meet c w m => exact Warp.protect_meet h.input.run M.events M.admitted c w m
  | alloc c => exact A.protect_word hn c
  | wg c g =>
    have hs : Meetings.Scope f G := fun hi hl => h.uses M.events hi hl
    exact hs.protect (h.check Labels.meetings) M.events M.admitted M.threads hn c g
  | cell c r j => exact A.protect_cell M c r j
  | heap => exact Global.Touch.protected M T hc cog heap
  | hand | cround => exact False.elim use
  | byte name p b =>
    rcases p with _ | ⟨c,_ | tid⟩
    · simp only [Uses] at hu use
      obtain ⟨_,_,v,hv,rfl⟩ := use
      obtain ⟨x,_,hx⟩ := Warp.param_init hc.admits hv b
      refine M.events.read_only M.admitted cog ⟨x,hx⟩ ?_
        (fun hi hl => ⟨(hu hi hl).1,(hu hi hl).2.1⟩)
      have hs : (ℓ.prog d).space (.byte v.name none b) = .param := Warp.param_space hv b
      rw [M.events.space,hs]
      simp
    · simp only [Uses] at hu use
      by_cases h₀ : b < 240
      · exact P.protected M.matrix (not_le_of_gt h₀)
      rw [ite_eq_right h₀] at use
      by_cases h₁ : b < 284
      · rw [ite_eq_left h₁] at use
        exact A.protect_base use.1
      by_cases h₂ : b < 3072
      · simp only [h₀,h₁,h₂,ite_false,ite_true] at hu
        exact (Stats.synchronized M (Stats.trace hd hc (h.check Labels.stats))).protected cog (fun hi _ hl => hu hi hl)
      simp only [h₀,h₁,h₂,ite_false] at hu
      exact Staging.Touch.protected M T hc cog heap (fun hi _ hl => hu hi hl)
    · exact False.elim use

theorem Book.memory (h : Book (inspectAll table) d f)
    (P : Protocol.Context d f G) (M : Matrix.Execution d f G) (A : Allocator.Context d f G)
    (hn : ∀ t, ((ℓ.prog d).env t).NoCancel) (cog : ∀ e, ¬G.IsNc e) :
    ¬G.Race ∧ G.Fed ∧ ¬G.Invalid ∧ ((ℓ.prog d).Complete runs → ¬G.OutsideLifetime ∧ ¬G.Leak) :=
  M.events.checked M.admitted (ℓ.initial_clear d) cog (M.events.noCancelIn hn h.input.run.1)
    (fun hf {_} hi => (h.footprint M.events hi).empty M cog hf)
    (fun hi _ => h.protected P M A hn cog hi)

end Lachesis.FA4.Cut
