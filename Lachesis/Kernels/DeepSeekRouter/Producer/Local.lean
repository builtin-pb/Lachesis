import Kernels.DeepSeekRouter.Producer.Cuts
import Proofs.Kit.Lines

/-! # Reading the private winner

The eight unrolled tests have at most one true guard per lane. A load
occurs precisely in the first eight lanes. Its reply is bounded by the
permitted continuation, to be discharged from prior private stores. -/

namespace Lachesis.Router.Producer
open Front Flow

variable {g : Gate} {S : Launches} {a b : Launched} {t : S.Thread}
    {T : LaneTrack (S := S) t} {i j m n pad x : Nat} {rs : Acts}

theorem private_ok (t : S.Thread) (i : Nat) :
    Follows (S:=S) t.1 (Allow (S:=S) t) (read (localWord (S:=S) t i) (.num 0)) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro j p o n v _ _ h
    simp only [argumentRead,read,StepOut.mk.injEq,List.cons.injEq,Ev.acc.injEq,
      Access.mk.injEq,Op.read.injEq,and_true,true_and] at h
    have h0 := congrArg (fun xs => xs[0]?) h.1
    cases n <;> simp [paramBytes,localWord] at h0
  · intro _ _ _ e; cases e
  · intro _ _ _ _ _ _ _ _ h; simp [read,pairRead] at h
  · intro _ _ _ _ h; cases h
  · intro k hk v h
    simp only [read,StepOut.mk.injEq,List.cons.injEq,Ev.acc.injEq,Access.mk.injEq,
      Op.read.injEq,and_true,true_and] at h
    exact ⟨0,by decide,h.2.symm⟩
  · intro _ _ _ _ _ h; cases h

def probeRegs (t : S.Thread) (x : Nat) : Regs :=
  (402,x)::(406,524288+4*lane t)::(443,0)::(407,0)::(255,8)::routeRegs t

private theorem test_ne (t : S.Thread) {k : Nat} (hk : k < 8) :
    AluOp.apply (.setp .ne 32 true) [lane t,k] = if lane t = k then 0 else 1 := by
  rw [setp_s32 (by unfold lane; omega) (by omega)]
  simp only [Cmp.test,bne_iff_ne]
  split_ifs <;> omega

private theorem probe (H : History g S a b) (ht : t.1.val = 0)
    {k pred : Nat} (hk : k < 8) (hx : x < 288)
    (p : W T g i (probeAt t j k + 1) (550+4*k) 31
      ((pred,AluOp.apply (.setp .ne 32 true) [lane t,k])::probeRegs t x)
      (rs ++ probeEvents (S:=S) t j k x))
    (branch : Site (550+4*k) fun f =>
      (some (reg f pred,true),.bra (pos f (552+4*k))))
    (load : Site (551+4*k) fun f =>
      (none,.ld .weak (.sp .local) 4 [reg f 402] (.disp (reg f 406) 64 0)))
    (clean : ∀ z, Keeps ((pred,z)::probeRegs t x) (probeRegs t x)) :
    ∃ y < 288, W T g i (probeAt t j (k+1)-1) (552+4*k) 31
      (probeRegs t y) (rs ++ probeEvents (S:=S) t j (k+1) y) := by
  have b := branch.real .fp32
  have l := load.real .fp32
  rw [show 551+4*k = 550+4*k+1 by omega] at load l
  rw [test_ne t hk] at p
  by_cases h : lane t = k
  · rw [ite_eq_left h] at p
    have p := p.branch (x:=pred) (v:=0) (k:=552+4*k) b branch (by simp)
    rw [ite_eq_left rfl] at p
    have p := p.keep _ (clean 0)
    have haddr : ofInt 64 ((524288+4*lane t : Nat) + (0 : Int)) = 524288 + 4*lane t :=
      disp_zero (by omega)
    obtain ⟨v,y,hy,ok,p⟩ := p.load (x:=402) (a:=.disp 406 64 0) l load
      (congrArg some haddr) (local_bytes H ht (p:=lane t) (by omega))
    obtain ⟨z,hz,rfl⟩ := (ok ⟨_,private_ok t (lane t)⟩).index (lane t) (by omega) v rfl
    have ey : y = z := Eq.trans hy (Nat.mod_eq_of_lt (by omega))
    rw [ey] at p
    refine ⟨z,hz,?_⟩
    rw [show probeAt t j (k+1)-1 = probeAt t j k+1+1+1 by
      unfold probeAt; split_ifs <;> omega,show 552+4*k = 550+4*k+1+1 by omega]
    rw [probeEvents,ite_eq_left (by omega : lane t < k + 1),show j+3*lane t+2 = probeAt t j k+1+1
      by unfold probeAt; split_ifs <;> omega]
    rw [probeEvents,ite_eq_right (by omega : ¬lane t < k),List.append_nil] at p
    exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · rw [ite_eq_right h] at p
    have p := p.branch (x:=pred) (v:=1) (k:=552+4*k) b branch (by simp)
    rw [ite_eq_right (by decide : ¬(1:Nat)=0)] at p
    refine ⟨x,hx,?_⟩
    rw [show probeAt t j (k+1)-1 = probeAt t j k+1+1 by unfold probeAt; split_ifs <;> omega]
    simp only [probeEvents,show lane t < k+1 ↔ lane t < k by omega] at p ⊢
    exact p.keep _ (clean 1)

set_option maxHeartbeats 1200000 in
theorem startProbes (q : Quad) (last : Nat)
    (p : W T g i j 428 31 (endRegs t 4 pad last q) rs) :
    W T g i (j+22) 549 31 (probeRegs t 0) rs := by
  producer_alu p 4
  have p := p.branch rfl site_ok rfl
  producer_alu p 1
  have p := p.branch rfl site_ok rfl
  producer_alu p 2
  have p := p.branch rfl site_ok rfl
  producer_alu p 4
  have p := p.pin (w:=524288+4*lane t) (by
    rw [a_wide (by unfold lane; omega) (by decide),a_add]
    unfold lane; omega)
  producer_alu p 2
  have p := p.branch rfl site_ok rfl
  producer_alu p 1
  have p := p.branch rfl site_ok rfl
  producer_alu p 2
  have p := p.branch rfl site_ok rfl
  exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

private theorem probe_prev (t : S.Thread) (j k : Nat) :
    probeAt t j (k+1) - 1 + 1 + 1 = probeAt t j (k+1) + 1 := by
  unfold probeAt; omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
theorem probes (H : History g S a b) (ht : t.1.val = 0)
    (p : W T g i j 549 31 (probeRegs t 0) rs) :
    ∃ y < 288, W T g i (probeAt t j 8 + 2) 613 31 ((402,y)::(255,8)::routeRegs t)
      (rs ++ probeEvents (S:=S) t j 8 y) := by
  have p : W T g i (probeAt t j 0) 549 31 (probeRegs t 0)
      (rs ++ probeEvents (S:=S) t j 0 0) := by
    simpa [probeEvents,probeAt] using p
  have hx : (0:Nat) < 288 := by decide
  let x : Nat := 0
  producer_alu p 1
  have p := p.keep ((445,AluOp.apply (.setp .ne 32 true) [lane t,0])::probeRegs t x)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨x,hx,p⟩ := probe H ht (k:=0) (by decide) hx p site_ok site_ok
    (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  producer_alu p 2
  rw [probe_prev] at p
  have p := p.keep ((447,AluOp.apply (.setp .ne 32 true) [lane t,1])::probeRegs t x)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨x,hx,p⟩ := probe H ht (k:=1) (by decide) hx p site_ok site_ok
    (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  producer_alu p 2
  rw [probe_prev] at p
  have p := p.keep ((449,AluOp.apply (.setp .ne 32 true) [lane t,2])::probeRegs t x)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨x,hx,p⟩ := probe H ht (k:=2) (by decide) hx p site_ok site_ok
    (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  producer_alu p 2
  rw [probe_prev] at p
  have p := p.keep ((451,AluOp.apply (.setp .ne 32 true) [lane t,3])::probeRegs t x)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨x,hx,p⟩ := probe H ht (k:=3) (by decide) hx p site_ok site_ok
    (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  producer_alu p 2
  rw [probe_prev] at p
  have p := p.keep ((453,AluOp.apply (.setp .ne 32 true) [lane t,4])::probeRegs t x)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨x,hx,p⟩ := probe H ht (k:=4) (by decide) hx p site_ok site_ok
    (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  producer_alu p 2
  rw [probe_prev] at p
  have p := p.keep ((455,AluOp.apply (.setp .ne 32 true) [lane t,5])::probeRegs t x)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨x,hx,p⟩ := probe H ht (k:=5) (by decide) hx p site_ok site_ok
    (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  producer_alu p 2
  rw [probe_prev] at p
  have p := p.keep ((457,AluOp.apply (.setp .ne 32 true) [lane t,6])::probeRegs t x)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨x,hx,p⟩ := probe H ht (k:=6) (by decide) hx p site_ok site_ok
    (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  producer_alu p 2
  rw [probe_prev] at p
  have p := p.keep ((459,AluOp.apply (.setp .ne 32 true) [lane t,7])::probeRegs t x)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨x,hx,p⟩ := probe H ht (k:=7) (by decide) hx p site_ok site_ok
    (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  producer_alu p 2
  have p := p.branch rfl site_ok rfl
  rw [probe_prev] at p
  refine ⟨x,hx,?_⟩
  exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.Router.Producer
