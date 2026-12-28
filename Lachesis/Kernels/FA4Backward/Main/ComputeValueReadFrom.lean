import Kernels.FA4Backward.Main.ComputeValueAcks

/-! # The last multiply feeds the score and dP registers

The only remaining order is around writes other than the earlier
products of the same issuer to this same destination. -/

namespace Lachesis.Backward.Main.Compute.Logged
open Front Setup Issuer Pulse

set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {H : History S} {C : Logged D H}
  {pos : S.Thread → Nat → Nat} {P : Exec.Ring.Plan Word H.E}
  {t : S.Thread} {j d r : Nat} {b : Nat → Nat}

theorem readFrom (path : Evidence D H pos P) (p : Producer D)
    (x : Product.Issued D H j) (rank : block p.t = block x.t+j)
    (wide : x.p.x.m = 256) (dst : x.p.x.d = 256*d) (record : x.Recorded)
    (notice : Notice H P x.t x.n p.t (C.pos p (p.readSite d)) r p.i)
    (border : Border H x.t x.n x.p.x.issue p.t (C.pos p (p.readSite d))
      (some 1,.cell (block p.t) (tid p.t%128) (256*d+p.column))) :
    C.ReadFrom p x d := by
  intro o e v own read w z write
  refine Notice.load path.proto p.active x record notice border own read ?_ write
  apply List.mem_iff_getElem?.mpr
  refine ⟨128*(tid p.t%128)+p.column,?_⟩
  rw [x.ready.layout.out_get x.t j (by omega : tid p.t%128 < x.p.x.m/2) p.column_lt,
    x.active.launch,x.ready.layout.wide wide,dst,rank]

def ScoreBorder (C : Logged D H) : Prop :=
  ∀ (p : Producer D) (t : S.Thread) (b : Nat → Nat), Elected D H t b →
    ∀ j < 2, block p.t = block t+j → p.i < work D t → ∀ d < 2,
    Border H t (b (site D t (if d=0 then scoreAt p.i 7 else gvAt p.i 7)))
      (.mma (256*d) (256,128) false) p.t (C.pos p (p.readSite d))
      (some 1,.cell (block p.t) (tid p.t%128) (256*d+p.column))

theorem score_load (path : Evidence D H pos P) (all : S.prog.Executes H.runs H.X)
    (hc : S.prog.Complete H.runs) (p : Producer D) (placed : C.Placed p)
    (h : Elected D H t b) (hj : j < 2) (rank : block p.t = block t+j)
    (hi : p.i < work D t) (others : C.ScoreBorder) :
    C.ReadFrom p (h.score all hj hi (by decide : 7 < 8)) 0 ∧
    C.ReadFrom p (h.gv all hj hi (by decide : 7 < 8)) 1 := by
  have last : 7 < 8 := by decide
  constructor
  · refine readFrom (r:=64) path p _ rank rfl rfl ?_
      (s_notice path all hc p placed h hj rank hi) (others p t b h j hj rank hi 0 (by decide))
    exact h.recorded all hj (score_at h.elect hi last)
      (Product.ready_score h.active h.even (.inl rfl) (.inl rfl) (.inl rfl) last)
  refine readFrom (r:=80) path p _ rank rfl rfl ?_
    (dp_notice path all hc p placed h hj rank hi) (others p t b h j hj rank hi 1 (by decide))
  exact h.recorded all hj (gv_at h.elect hi last)
    (Product.ready_score h.active h.even (.inr rfl) (.inr rfl) (.inr rfl) last)

end Lachesis.Backward.Main.Compute.Logged
#print axioms Lachesis.Backward.Main.Compute.Logged.score_load
