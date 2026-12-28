import Kernels.DeepSeekRouter.Cluster.Rules
import Kernels.MoeDispatch.Meeting
import Kernels.AllReduce.Poll.Read

/-! # Full-mask meetings

A shuffle contributes its own input and uses one peer's argument. If no
argument arrives, the issued path can still be followed past the failed
line with the two arbitrary numbers it leaves behind. -/

namespace Lachesis.Router.Cluster
open Front Flow

variable {S : Launches} {t : S.Thread} {allow : Record → Prop}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i j pc m c W : Nat} {b : Regs} {rs : Events}

def source (md : ShflMode) (u k n : Nat) : Fin 32 :=
  ⟨(shflSrc md (u%32) k n).1 % 32,Nat.mod_lt _ (by decide)⟩

def flag (md : ShflMode) (u k n : Nat) : Nat :=
  if (shflSrc md (u%32) k n).2 then 1 else 0

def exchange (t : S.Thread) (m pc x : Nat) (src : Fin 32) (u : Told) : Record :=
  let r := Dispatch.ballot (S := S) t m pc x u
  if (u.ins src).isSome then r else r.fail

/-- A valid alternative at the instruction. Issued answers may differ. -/
def offers (pc y : Nat) : Told :=
  { Told.all with ins := fun _ => some ⟨pc,y⟩ }

theorem meets (s : State) (y : Nat) : MeetOk s (offers s.pc y).ins = true :=
  Dispatch.all_offers (by intro i x h; cases h; simp)

theorem readyMeet {r : Record} {x : Nat} {u : Told} {rest : List (List (Ev Location))}
    (eq : r = ⟨Dispatch.rendezvous (S := S) t m pc x u ++ rest,[]⟩)
    (ok : allow r) : Follows (S := S) t.1 allow r := by
  subst r
  refine ⟨?_,?_,ok⟩
  · intro _ _ _ _ _ _ _ h
    simp [argumentRead,Dispatch.rendezvous] at h
  · intro _ _ _ h
    simp [refused,Dispatch.rendezvous] at h

namespace Segment

variable (q : Segment T i j pc m c b rs)
    (h : OfText (S.prog.env t) cluster.line 2254 W) (hp : Nat.blt pc 2254 = true)

include q h hp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
theorem shuffle {md : ShflMode} {d p x k n y : Nat} {a r z mm : Src Reg}
    (hc : cluster.line pc = (none,.shfl md d p a r z mm))
    (ha : opd W b a = some x) (hr : opd W b r = some k) (hz : opd W b z = some n)
    (hm : opd W b mm = some full)
    (ok : allow (Dispatch.ballot (S := S) t m pc (x%2^32) (offers pc y))) :
    ∃ u v w, allow (exchange (S := S) t m pc (x%2^32) (source md (tid t) k n) u) ∧
      (∀ o, u.ins (source md (tid t) k n) = some o → v = o.arg ∧ w = flag md (tid t) k n) ∧
      Segment T i (j+1) (pc+1) (m+1) c ((p,w)::(d,v)::b)
        (rs ++ [(j,exchange (S := S) t m pc (x%2^32) (source md (tid t) k n) u)]) := by
  let s := T.state j
  let env := S.prog.env t
  let op : Instr Reg := .shfl md d p a r z mm
  let src := source md (tid t) k n
  let bit := flag md (tid t) k n
  have mask : op.mask.bind (s.val env) = some full := q.here.kn.opd h hm
  have mask' : op.maskAt env s = full := by rw [Instr.maskAt,mask]; rfl
  have lane : env.lane.val = tid t%32 := congrArg (·%32) (Dispatch.History.env_tid t)
  have steps (u : Told) (f : Pick) :
      Instr.step env s u f op =
        meetStep env s op (x%2^32) false u f []
          ((u.ins src).map fun o => (s.set d o.arg).set p bit) := by
    have va : s.val env a = some x := q.here.kn.opd h ha
    have vr : s.val env r = some k := q.here.kn.opd h hr
    have vz : s.val env z = some n := q.here.kn.opd h hz
    rw [show op = .shfl md d p a r z mm from rfl,Instr.step,va,vr,vz]
    simp only [Option.bind_eq_bind,Option.bind_some,lane]
    rfl
  let v := offers pc y
  have ready : Instr.step env s v .all op =
      some (Dispatch.ballot (S := S) t m pc (x%2^32) v,
        {(s.set d y).set p bit with meets := s.meets+1}.adv) := by
    have yes : MeetOk s v.ins = true := by
      unfold v; rw [← q.here.pc]; exact meets s y
    rw [steps,show v.ins src = some ⟨pc,y⟩ from rfl,Option.map_some,
      meetStep_some (by rw [mask]; rfl) (by rw [mask']; exact full_names _) (by rw [yes]; rfl),
      mask',List.append_nil]
    unfold s env
    rw [Dispatch.sync q.here.mt q.here.pc]
    rfl
  have l := q.here.fetch h hp hc
  obtain ⟨u,f,hs⟩ := T.took l ⟨_,_,_,_,ready⟩
  have good : Follows (S := S) t.1 allow (T.recd j) := by
    apply T.prefer
    exact ⟨_,_,valid_of l ready,readyMeet (rest := []) (x := x%2^32)
      (m := m) (pc := pc) (u := v) (by rw [List.append_nil]; rfl) ok⟩
  rw [steps] at hs
  obtain ⟨-,he,hl⟩ := meetStep_read hs
  have yes : (MeetOk s u.ins && true) = true := by
    by_contra no
    simp only [ite_eq_right no] at he
    exact good.2.1 _ _ _ he.symm
  simp only [ite_eq_left yes,mask',List.append_nil] at he hl
  have sync : syncEvs env s full (x % 2^32) false u =
      Dispatch.rendezvous (S := S) t m pc (x % 2^32) u := Dispatch.sync q.here.mt q.here.pc _ _ _
  rw [sync] at he
  have recd : T.recd j = exchange (S := S) t m pc (x%2^32) src u := by
    cases eq : u.ins src <;> rw [eq] at he <;> unfold exchange <;> rw [eq] <;> exact he.symm
  have hGood := recd ▸ good.2.2
  cases reply : u.ins src with
  | some o =>
    rw [reply] at hl
    refine ⟨u,o.arg,bit,hGood,?_,⟨q.path.act (q.toWalk.active h hp) recd,?_⟩,?_⟩
    · intro o' ho; cases Option.some.inj (reply.symm.trans ho); exact ⟨rfl,rfl⟩
    · rw [← hl]
      exact ⟨q.here.next.pc,congrArg (·+1) q.here.mt,((q.here.set _ _).set _ _).kn,trivial⟩
    · rw [← hl]; exact q.phase
  | none =>
    rw [reply] at hl
    refine ⟨u,f.num ([d,p].idxOf d),f.num ([d,p].idxOf p),hGood,?_,
      ⟨q.path.act (q.toWalk.active h hp) recd,?_⟩,?_⟩
    · intro o ho; exact nomatch reply.symm.trans ho
    · rw [← hl]
      refine ⟨q.here.next.pc,congrArg (·+1) q.here.mt,?_,trivial⟩
      intro key w hw
      change (if key ∈ [d,p] then some (f.num ([d,p].idxOf key)) else s.regs key) = some w
      by_cases eq : key = p
      · subst key
        rw [ite_eq_left (by simp)]
        simpa only [List.lookup_cons_self] using hw
      rw [AllReduce.Poll.lookup_ne eq] at hw
      by_cases ed : key = d
      · subst key
        rw [ite_eq_left (by simp)]
        simpa only [List.lookup_cons_self] using hw
      rw [ite_eq_right (by simp [ed,eq])]
      rw [AllReduce.Poll.lookup_ne ed] at hw
      exact q.here.kn hw
    · rw [← hl]; exact q.phase

theorem barSync (hc : cluster.line pc = (none,.bar (.imm 0) (.imm 0) .sync))
    (ha : allow (Dispatch.barrier (S := S) t m pc (offers pc 0))) :
    ∃ u, Segment T i (j+1) (pc+1) (m+1) c b (rs ++ [(j,Dispatch.barrier (S := S) t m pc u)]) := by
  let env := S.prog.env t
  let op : Instr Reg := .bar (.imm 0) (.imm 0) .sync
  have hm : op.mask = some (.imm full) := rfl
  let rest (u : Told) := barEvs (env.bar 0) (0,none) 0 env.ctaSize (weight env) true (u.own 2) (u.own 3)
  have step (u f) : Instr.step env (T.state j) u f op =
      meetStep env (T.state j) op 0 false u f (rest u) (some (T.state j)) (ArgOk 0 u.ins) := rfl
  let v := Dispatch.offer (T.state j) 0
  have ready : Instr.step env (T.state j) v .all op =
      some (Dispatch.barrier (S := S) t m pc v, {T.state j with meets := (T.state j).meets + 1}.adv) := by
    rw [step,meetStep_some (by rw [hm]; rfl) (names_full hm)
      (by unfold v; rw [Dispatch.meet_offer,Dispatch.arg_offer]; rfl),maskAt_full hm]
    unfold env
    rw [Dispatch.sync q.here.mt q.here.pc]
    rfl
  have eq : v = offers pc 0 := by
    unfold v Dispatch.offer offers
    rw [q.here.pc]
  obtain ⟨u,f,hstep,good⟩ := Dispatch.picked T (q.here.fetch h hp hc) ready
    (readyMeet (rest := rest v) (u := v) (x := 0) (m := m) (pc := pc) rfl (by rw [eq]; exact ha))
  rw [step] at hstep
  rcases meetStep_cases hstep with ⟨_,eq,hz⟩|⟨_,eq,_⟩
  · rw [maskAt_full hm,Dispatch.sync q.here.mt q.here.pc] at eq
    refine ⟨u,⟨q.path.act (q.toWalk.active h hp) eq,?_⟩,?_⟩
    · rw [hz]
      exact ⟨q.here.next.pc,congrArg (·+1) q.here.mt,q.here.kn,trivial⟩
    · rw [hz]; exact q.phase
  · exact (good.2.1 _ _ _ eq).elim

end Segment
end Lachesis.Router.Cluster
