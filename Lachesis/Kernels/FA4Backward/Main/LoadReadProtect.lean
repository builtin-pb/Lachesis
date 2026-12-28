import Kernels.FA4Backward.Main.LoadReadVisitOrder
import Kernels.FA4Backward.Main.LoadReadSecure

/-! # Protection of the loader pages through the epilogue

As in `Protected.of_data`, covering a read excludes admission of
the initial leftover. Since one operand can be read from the other
rank, the lifetime field uses the paired MMA proof instead of a
local-origin assumption. No other field needs a complete execution.
-/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 520000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p : Nat} {z : Feed} {b : Bool}
  {x y q f : H.E} {a : Tile.Plane} {v : Val} {r : Record}


theorem Traffic.protected (traffic : Traffic D H pos) (path : Evidence D H pos)
    (ok : H.Sound)
    (rounds : S.prog.Executes H.runs H.X ∧ S.prog.Complete H.runs → ∀ t, Active D t →
      ∀ k, Cluster.Events H (Cluster.sites D pos) t k)
    (zone : TileByte p ∨ StatsByte p) :
    H.X.Protected (some 1,sm c p) (S.prog.Executes H.runs H.X ∧ S.prog.Complete H.runs) := by
  have num {e : H.E} (hi : ¬ H.X.IsInit e) (w : H.X.Writes e)
      (l : H.X.In e (some 1,sm c p)) : ∃ n, H.X.wv e = .num n :=
    (((traffic.classify path zone hi (.inr w) l).data path ok).2 w).2
  constructor
  · intro x y ne wr mem ni nj hx hy sep
    have left := traffic.classify path zone ni (.inr wr) hx
    have right := traffic.classify path zone nj mem hy
    exact .inr ((Visit.order path left right hx hy wr ne sep).imp_right .inl)
  · intro r w hr hi _ hl hw hl'
    by_cases init : H.X.IsInit w
    · obtain ⟨x,xw,xn,xl,ne,via⟩ := (traffic.classify path zone hi (.inl hr) hl).cover path ok hl hr
      have diff : w ≠ x := by rintro rfl; exact xn init
      exact .inr (.inr ⟨x,xw,xl,H.ok.wf.co_init _ _ init xw ⟨_,hl',xl⟩ diff,ne,via⟩)
    exact .inl (num init hw hl')
  · intro hf e hi hm hl op hop
    obtain ⟨⟨ho,_,hd⟩,_⟩ := (traffic.classify path zone hi hm hl).data path ok
    exact hd op hop (fun hr => hf.value H.ok hr ho)
  · intro a b hc _ ho _ _ hl _
    by_cases ini : H.X.IsInit a
    · have z := Port.unused (c:=c) (p:=p) (mem_sharedBytes.mpr ⟨0,by decide,rfl⟩) ini hl
      exact Bool.false_ne_true (z.symm.trans ho)
    obtain ⟨_,hv⟩ := num ini (H.ok.wf.co_wf _ _ hc).1 hl
    rw [hv] at ho
    cases ho
  · intro _ e hi hm hl hs
    exact (((traffic.classify path zone hi hm hl).data path ok).1.2.1 hs).elim
  · intro done e remote
    exact (traffic.classify path zone remote.not_init remote.1 remote.2.1).lifetime path done.2
      (rounds done) remote
  · intro _ _ a hw hi hl _
    obtain ⟨_,hv⟩ := num hi hw hl
    rw [hv]
    rfl

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Traffic.protected
