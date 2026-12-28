import Kernels.FA4SplitContext.PrepareFields

/-! # One simulation from the host's actual scheduler entry

An issued prefix can only depart from this list at a load or a warp
meeting. In particular all arguments and all split counts appear as
expected replies and actual stores, never as hypotheses on the runs. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}

noncomputable def params (t : S.Thread) (p : Launched) :=
  [par t p 0 2 0 4, par t p 1 3 0 8, par t p 2 4 0 8, par t p 3 5 0 4,
   par t p 4 6 0 4, par t p 5 7 0 4, pair t p 6 8, par t p 7 8 4 4,
   pair t p 8 10, par t p 9 10 4 4, par t p 10 12 0 8,
   par t p 11 13 0 8, par t p 12 14 0 8]

noncomputable def trace (t : S.Thread) (c : FA4SplitContext.Call) (p : Launched) :=
  params t p ++ afterParams (S.prog.env t) c (tid t) (cells c p (tid t)) scratch

theorem scalar (H : History c S p f a) {i : Nat}
    (hi : i = 2 ∨ i = 5 ∨ i = 6 ∨ i = 7) :
    (p.ℓ.arg i).field 0 4 = p.ℓ.arg i := by
  have h := H.first_admits
  rw [kernel H] at h
  rcases hi with rfl | rfl | rfl | rfl
  · exact KLaunch.field_arg h (i:=2) (q:=argVar scheduler.program 2) rfl
  · exact KLaunch.field_arg h (i:=5) (q:=argVar scheduler.program 5) rfl
  · exact KLaunch.field_arg h (i:=6) (q:=argVar scheduler.program 6) rfl
  · exact KLaunch.field_arg h (i:=7) (q:=argVar scheduler.program 7) rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
theorem enter (H : History c S p f a) (ht : t.1.val = 0)
    {n : Nat} {tail : List (Entry (Option Nat × Loc))}
    (next : Walk (S.prog.env t) n 13 0 (loaded c p (tid t)) tail) :
    Walk (S.prog.env t) (n+13) 0 0 (initial (tid t)) (params t p ++ tail) := by
  refine parStep (pc:=0) (i:=2) (o:=0) H ht rfl rfl rfl (by decide) ?_
  refine parStep (pc:=1) (i:=3) (o:=0) H ht rfl rfl rfl (by decide) ?_
  refine parStep (pc:=2) (i:=4) (o:=0) H ht rfl rfl rfl (by decide) ?_
  refine parStep (pc:=3) (i:=5) (o:=0) H ht rfl rfl rfl (by decide) ?_
  refine parStep (pc:=4) (i:=6) (o:=0) H ht rfl rfl rfl (by decide) ?_
  refine parStep (pc:=5) (i:=7) (o:=0) H ht rfl rfl rfl (by decide) ?_
  refine pairStep (pc:=6) (i:=8) H ht rfl rfl (.inl rfl) ?_
  refine parStep (pc:=7) (i:=8) (o:=4) H ht rfl rfl rfl (by decide) ?_
  refine pairStep (pc:=8) (i:=10) H ht rfl rfl (.inr rfl) ?_
  refine parStep (pc:=9) (i:=10) (o:=4) H ht rfl rfl rfl (by decide) ?_
  refine parStep (pc:=10) (i:=12) (o:=0) H ht rfl rfl rfl (by decide) ?_
  refine parStep (pc:=11) (i:=13) (o:=0) H ht rfl rfl rfl (by decide) ?_
  refine parStep (pc:=12) (i:=14) (o:=0) H ht rfl rfl rfl (by decide) ?_
  obtain ⟨zero,q,k,batch,sm,splits,_,_,counter,blocks,counts⟩ := H.contract.schedulerArgs
  rw [scalar H (i:=2) (by decide),scalar H (i:=5) (by decide),scalar H (i:=6) (by decide),
    scalar H (i:=7) (by decide),zero,q,k,batch,sm,splits,counter,blocks,counts]
  exact Go.sel (b':=loaded c p (tid t))
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ next

theorem sim (H : History c S p f a) (ht : t.1.val = 0) :
    Sim (S.prog.env t) (fun _ _ => True) (script (S.prog.env t)) 118
      (S.prog.env t).start (trace t c p) :=
  enter H ht (launched H ht) _ (beginAt H ht)

end Lachesis.FA4SplitContext.Prepare

#print axioms Lachesis.FA4SplitContext.Prepare.sim
