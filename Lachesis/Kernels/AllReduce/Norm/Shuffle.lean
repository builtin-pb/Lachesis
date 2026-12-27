import Kernels.AllReduce.Norm.Warp
import Kernels.AllReduce.Poll.Read

/-! # One butterfly exchange

When a prefix omits the source lane, the waiting stage still precedes the failure. The path can be followed with the two arbitrary destination values that a failed line leaves. A later use in an admitted history will imply the meeting was complete. -/

namespace Lachesis.AllReduce.Norm
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {t : S.Thread}
    {T : Track (S.prog.env t) (Follows (S := S) t.1)}
    {i j pc m x d p a k : Nat} {b : Regs} {rs : Actions}

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

def bfly (d p a k : Nat) : Instr Reg :=
  .shfl .bfly d p (.reg a) (.imm k) (.imm 31) (.imm full)

private def flag (tid k : Nat) : Nat := if (shflSrc .bfly (tid%32) k 31).2 then 1 else 0

theorem butterfly (H : History S C) (hn : 8 ≤ t.1.val%16)
    (q : T.Walk i j pc m b rs)
    (hp : Nat.blt pc Site.normEnd = true) (hc : normText.line pc = (none,bfly d p a k))
    (pos : pc = Meet.site (t.2.2.val/32) m) (hx : b.lookup a = some x) :
    ∃ u y z, Operand t.2.2.val k y u ∧
      T.Walk i (j+1) (pc+1) (m+1) ((p,z)::(d,y)::b) (rs ++ [(j,exchange (S := S) t m k x u)]) := by
  have h := H.norm_text t hn
  let s := T.state j
  let tid := t.2.2.val
  let env := S.prog.env t
  have pc' := q.here.pc.trans pos
  have mask : (bfly d p a k).mask = some (.imm full) := rfl
  have lane : env.lane.val = tid%32 := congrArg (·%32) (History.env_tid t)
  have steps (u : Told) (c : Pick) :
      Instr.step env s u c (bfly d p a k) =
        meetStep env s (bfly d p a k) (x%2^32) false u c []
          ((u.ins (source tid k)).map fun o => (s.set d o.arg).set p (flag tid k)) := by
    have val : s.val env (.reg a) = some x := q.here.kn hx
    rw [bfly,Instr.step,val]
    simp only [Option.bind_eq_bind,Option.bind_some,TState.val,lane]
    rfl
  let v := offer s (x%2^32)
  have ready : Instr.step env s v .all (bfly d p a k) =
      some (⟨rendezvous (S := S) t m (x%2^32) v ++ [],[]⟩,
        {(s.set d (x%2^32)).set p (flag tid k) with meets := s.meets+1}.adv) := by
    rw [steps,show v.ins (source tid k) = some ⟨s.pc,x%2^32⟩ from rfl,Option.map_some,
      meetStep_some (by rw [mask]; rfl) (names_full mask) (by rw [meet_offer]; rfl),
      maskAt_full mask,sync H hn q.here.mt pc']
  obtain ⟨u,c,hs,good⟩ := picked T (q.here.fetch h hp hc) ready (follows _ _ _ _ _)
  rw [steps] at hs
  obtain ⟨-,hr,hz⟩ := meetStep_read hs
  have ok : (MeetOk s u.ins && true) = true := by
    by_contra no
    simp only [ite_eq_right no] at hr
    exact good.2 _ _ _ hr.symm
  simp only [ite_eq_left ok,maskAt_full mask,List.append_nil] at hr hz
  rw [sync H hn q.here.mt pc'] at hr
  cases reply : u.ins (source tid k) with
  | some o =>
    rw [reply] at hr hz
    refine ⟨u,o.arg,flag tid k,?_,q.path.act (q.live h hp) ?_,?_⟩
    · intro o' ho
      exact congrArg Offer.arg (Option.some.inj (reply.symm.trans ho))
    · unfold exchange
      rw [reply]
      exact hr.symm
    · rw [← hz]
      exact ⟨q.here.next.pc,congrArg (·+1) q.here.mt,((q.here.set _ _).set _ _).kn,trivial⟩
  | none =>
    rw [reply] at hr hz
    refine ⟨u,c.num ([d,p].idxOf d),c.num ([d,p].idxOf p),?_,q.path.act (q.live h hp) ?_,?_⟩
    · intro o ho
      rw [reply] at ho
      contradiction
    · unfold exchange
      rw [reply]
      exact hr.symm
    · rw [← hz]
      refine ⟨q.here.next.pc,congrArg (·+1) q.here.mt,?_,trivial⟩
      intro key w hw
      change (if key ∈ [d,p] then some (c.num ([d,p].idxOf key)) else s.regs key) = some w
      by_cases eq : key = p
      · subst key
        rw [ite_eq_left (by simp)]
        simpa only [List.lookup_cons_self] using hw
      rw [Poll.lookup_ne eq] at hw
      by_cases ed : key = d
      · subst key
        rw [ite_eq_left (by simp)]
        simpa only [List.lookup_cons_self] using hw
      rw [Poll.lookup_ne ed] at hw
      rw [ite_eq_right (by simp [ed,eq])]
      exact q.here.kn hw

end Lachesis.AllReduce.Norm
