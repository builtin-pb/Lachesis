import Proofs.FA4.Global
import Proofs.FA4.Staging.Order
import Proofs.Kit.ByLocation
import Proofs.Kit.Solo

/-!
# Protection of heap and staging bytes

A global input read takes every byte from the launch. Thus writes into
staging are numeric before assuming any general fact about reads. In the
opposite direction, a copy out of staging is the only access writing its
heap bytes. Its value matters only to the check for outstanding resources,
after every data read has been justified.
-/

namespace Lachesis.FA4

open Lachesis.Front
open Lachesis.FA4.Matrix (Execution)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {e r : E} {l : Loc} {done : Prop}
  (H : Execution d f G) (T : Staging.Trace d f) (hc : Contract ℓ d) (cog : ∀ e, ¬G.IsNc e)

include H

private theorem initial_byte {p} (hb : l.ByteAt p) (hi : G.IsInit e) (hl : G.In e l) :
    (G.wv e).obj = false := by
  obtain ⟨l',v,he⟩ := hi
  simp only [Exec.In,Exec.fp,he,List.mem_singleton] at hl
  subst l'
  rw [Exec.wv,he,H.events.initial_value he]
  exact KLaunch.init_byte_obj ℓ d hb

include cog in
private theorem read_value (hf : G.Fed) (hd : G.Data e) (hr : G.Reads e) : ∃ n, G.rv e = .num n := by
  exact hf.value H.admitted hr hd.1 (cog e)

include cog in
theorem Staging.Touch.owed (hf : G.Fed) (h : Staging.Touch d f G e) (hw : G.Writes e) :
    (G.wv e).owed = false := by
  obtain ⟨_,hv⟩ := h.writes_num hw (fun _ hr => read_value H cog hf hr.data hr.read)
  rw [hv]
  rfl

include cog in
theorem Global.Touch.owed (hf : G.Fed) (h : Global.Touch d f G e) (hw : G.Writes e) :
    (G.wv e).owed = false := by
  obtain ⟨_,hv⟩ := h.writes_num hw (fun _ hr => read_value H cog hf hr.data)
  rw [hv]
  rfl

include T hc

private theorem input_source (h : Staging.Input d G r) (hl : G.In r l) (hw : G.Writes e) (hl' : G.In e l)
    (classify : ¬G.IsInit e → Global.Touch d f G e) : G.IsInit e := by
  by_contra hi
  obtain rfl := Global.Touch.no_race H T hc (classify hi) (.input h) hl' hl hw
  exact h.no_write hw

include cog

theorem Staging.Touch.protected
    (heap : ∀ {e k b}, ¬G.IsInit e → G.IsMemOp e → G.In e (.heap k b) → Global.Touch d f G e)
    (classify : ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.In e l → Staging.Touch d f G e) :
    G.Protected l done := by
  refine Exec.Protected.of_data H.admitted cog classify ?_ Staging.Touch.data
    (Staging.Touch.origin H) ?_ (Staging.Touch.order H T) (Staging.Touch.cover H T)
  · intro w e h hl
    obtain ⟨c,_,_,_,rfl⟩ := h.window hl
    exact initial_byte H (p := some (c,none)) rfl
  · intro e h hw
    apply h.writes_num hw
    intro r hr
    apply hr.reads_num H hc
    intro w l hw hl hrl
    apply input_source H T hc hr hrl hw hl
    obtain ⟨_,_,rfl⟩ := hr.heap hrl
    exact fun hi => heap hi (.inr hw) hl

theorem Global.Touch.protected
    (classify : ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.In e l → Global.Touch d f G e) :
    G.Protected l done := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro a b hne hw hm hi hi' hl hl' _
    exact (hne (Global.Touch.no_race H T hc (classify hi (.inr hw) hl) (classify hi' hm hl') hl hl' hw)).elim
  · intro r w hr hi _ hl hw hl'
    have h := (classify hi (.inl hr) hl).read_input hr
    have h₀ := input_source H T hc h hl hw hl' (fun hi => classify hi (.inr hw) hl')
    exact .inl (h.initial H hc hl h₀ hl')
  · intro hf e hi hm hl op hop
    have h := (classify hi hm hl).data
    exact h.2.2 op hop (read_value H cog hf h)
  · intro a b hco _ ho hw hi hl hl'
    have hb := classify hi (.inr hw.1) hl'
    by_cases hi' : G.IsInit a
    · obtain ⟨k,b,rfl⟩ := hb.heap hl'
      exact Bool.false_ne_true ((initial_byte H (l := .heap k b) (p := none) rfl hi' hl).symm.trans ho)
    have ha := classify hi' (.inr (H.admitted.wf.co_wf a b hco).1) hl
    obtain rfl := Global.Touch.no_race H T hc hb ha hl' hl hw.1
    exact H.admitted.wf.co_irrefl _ hco
  · intro _ e hi hm hl hs
    exact ((classify hi hm hl).data.2.1 hs).elim
  · intro _ e remote
    have hi := remote.not_init
    obtain ⟨hm,hl,hs,_⟩ := remote
    obtain ⟨_,_,rfl⟩ := (classify hi hm hl).heap hl
    rw [H.events.space] at hs
    rcases hs with hs | hs <;> cases hs
  · intro hf _ a hw hi hl _
    exact (classify hi (.inr hw) hl).owed H cog hf hw

end Lachesis.FA4
