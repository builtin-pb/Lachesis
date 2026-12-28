import Kernels.FA4Backward.Steps
import Kernels.FA4Backward.Replies

/-! # CTA barriers in the converters

Q has the counted barrier 8 at PC 340 and barrier 0 at 341. K and V
have barrier 0 at 300. All count 128 threads. Preserve the count operand
itself as well as the number counted, since the barrier state checks
both. As in Kit.Phased, disagreement leaves only the offer and failure.
Agreement checks the offers present. Completion of the waits is separate. -/

namespace Lachesis.Backward.Script
open Front Lachesis.Flow Setup

variable {S : Launches} {t : S.Thread} {m pc k : Nat} {bid : BarId} {u : Told}

def barRecord (t : S.Thread) (m pc : Nat) (bid : BarId) (k : Nat) (u : Told) : Record :=
  let e := S.prog.env t
  let s : State := { pc := pc, meets := m }
  if MeetOk s u.ins && ArgOk bid.val u.ins then
    ⟨syncEvs e s full bid.val false u ++ barEvs (e.bar bid) (k,none) 0
      (if k = 0 then e.ctaSize else k) (Lachesis.weight e) true (u.own 2) (u.own 3),[]⟩
  else ⟨[[meetEv e s full bid.val u.ins],[.fail]],[]⟩

theorem bar_head :
    ((barRecord (S:=S) t m pc bid k u).own[0]?).bind (·[0]?) =
      some (.meet ((S.prog.env t).meet full m) ⟨pc,bid.val⟩ u.ins) := by
  unfold barRecord
  dsimp only
  split <;> rfl

theorem bar_offer {l o ins} (h : Warp.MeetR (barRecord (S:=S) t m pc bid k u) l o ins) :
    l = (S.prog.env t).meet full m ∧ o = ⟨pc,bid.val⟩ ∧ ins = u.ins := by
  obtain ⟨st,hs,he⟩ := h.mem
  unfold barRecord at hs
  dsimp only at hs
  split at hs
  · simp [syncEvs,meetEv,barEvs] at hs
    rcases hs with rfl|rfl|rfl|rfl <;> simp at he
    exact he
  · simp [meetEv] at hs
    rcases hs with rfl|rfl <;> simp [eq_comm] at he
    exact he

def BarReply (r : Record) : Prop :=
  ∀ l o ins, (r.own[0]?).bind (·[0]?) = some (.meet l o ins) →
    ∀ j v, ins j = some v → v = o

theorem bar_reply :
    BarReply (barRecord (S:=S) t m pc bid k u) ↔
      ∀ j v, u.ins j = some v → v = ⟨pc,bid.val⟩ := by
  constructor
  · intro h
    exact h _ _ _ bar_head
  intro h l o ins he
  rw [bar_head] at he
  obtain ⟨rfl,rfl,rfl⟩ := Ev.meet.inj (Option.some.inj he)
  exact h

private theorem bar_checks (m pc : Nat) (bid : BarId) (u : Told) :
    (MeetOk ({pc := pc, meets := m} : State) u.ins && ArgOk bid.val u.ins) = true ↔
      ∀ j v, u.ins j = some v → v = ⟨pc,bid.val⟩ := by
  simp only [Bool.and_eq_true,MeetOk,ArgOk,Offers.all,List.all_eq_true,
    List.mem_finRange,true_implies]
  constructor
  · rintro ⟨site,arg⟩ j ⟨a,b⟩ he
    have ha := site j
    have hb := arg j
    simp [he] at ha hb
    rw [ha,hb]
  intro h
  constructor <;> intro j <;> cases he : u.ins j with
  | none => rfl
  | some v => simp [h j v he]

theorem bar_pass :
    (barRecord (S:=S) t m pc bid k u).fails = false ↔
      BarReply (barRecord (S:=S) t m pc bid k u) := by
  rw [bar_reply,← bar_checks m pc bid u]
  unfold barRecord
  dsimp only
  cases h : (MeetOk ({pc := pc, meets := m} : State) u.ins && ArgOk bid.val u.ins) <;>
    simp [StepOut.fails,syncEvs,meetEv,barEvs]

theorem bar_events (h : BarReply (barRecord (S:=S) t m pc bid k u)) :
    let e := S.prog.env t
    barRecord t m pc bid k u =
      ⟨syncEvs e {pc := pc, meets := m} full bid.val false u ++
        barEvs (e.bar bid) (k,none) 0 (if k = 0 then e.ctaSize else k)
          (Lachesis.weight e) true (u.own 2) (u.own 3),[]⟩ := by
  have test := (bar_checks m pc bid u).mpr (bar_reply.mp h)
  simp only [barRecord,test,↓reduceIte]

theorem bar_slot (t : S.Thread) (bid : BarId) :
    (S.prog.env t).bar bid = (some t.1.val,.bar (block t) bid) := by
  obtain ⟨κ,c,i⟩ := t
  simp only [Launches.prog]
  split <;> rfl

theorem post_counts (h : (job t).ℓ.block = (128,1,1)) :
    (S.prog.env t).ctaSize = 128 ∧ (S.prog.env t).peers full = 32 ∧
      Lachesis.weight (S.prog.env t) = 1 := by
  have size : (job t).ℓ.nthreads = 128 := by rw [KLaunch.nthreads,h]; rfl
  have peers := History.full_peers (t:=t) (by rw [size])
  refine ⟨?_,peers,?_⟩
  · suffices eq : (S.prog.env t).ctaSize = 32 * (((job t).ℓ.nthreads+31)/32) by
      rw [eq,size]
    obtain ⟨κ,c,i⟩ := t
    simp only [Launches.prog]
    split <;> rfl
  rw [Lachesis.weight,peers]
  split <;> rfl

/-- In a full execution compare the other actual offers. In a covered
prefix a refusal would put a failure event in the admitted restriction.
Neither argument needs the CTA wait to have been answered. -/
theorem bar_covered {H : History S} {i : Nat} (ok : H.Sound)
    (hr : (H.runs t)[i]? = some (barRecord t m pc bid k u)) (cov : H.Covered t i)
    (agree : ∀ ⦃v : S.Thread⦄ ⦃j : Nat⦄ ⦃r : Record⦄ ⦃o ins⦄,
      (H.runs v)[j]? = some r → H.Present v j →
      Warp.MeetR r ((S.prog.env t).meet full m) o ins → o = ⟨pc,bid.val⟩) :
    BarReply (barRecord (S:=S) t m pc bid k u) := by
  rcases ok with all | good
  · apply bar_reply.mpr
    intro j v hv
    have sent : ownAt H.runs t i 0 0 =
        some (.meet ((S.prog.env t).meet full m) ⟨pc,bid.val⟩ u.ins) := by
      rw [ownAt,hr,Option.bind_some]
      exact bar_head
    obtain ⟨t',i',a,b,ins,ho,-⟩ := (H.issued.2.1 _ _ _ _ _ _ _ sent j v).mp hv
    obtain ⟨e,he⟩ := all.own_event ho
    obtain ⟨r,hv',hk⟩ := Option.bind_eq_some_iff.mp ho
    exact agree hv' ⟨e,_,_,he⟩ ⟨a,b,hk⟩
  apply bar_pass.mp
  cases hf : (barRecord (S:=S) t m pc bid k u).fails with
  | false => rfl
  | true =>
    obtain ⟨st,hs,he⟩ := StepOut.fails_iff.mp hf
    obtain ⟨a,ha⟩ := List.mem_iff_getElem?.mp hs
    obtain ⟨b,hb⟩ := List.mem_iff_getElem?.mp he
    have no : ownAt H.runs t i a b = some .fail := by
      rw [ownAt,hr,Option.bind_some,ha,Option.bind_some,hb]
    obtain ⟨e,h⟩ := cov no
    exact (good ⟨e,_,_,_,h⟩).elim

variable {A : Type} {p : Script A} {a : A} {f : List A} {log : List Record}
    {line : Nat → Flow.Line} {N W n : Nat} {K : State → Prop} {b : Regs}

/-- Use `bar tx 0 0` at the uncounted sites and `bar tx 8 128` at the
counted site. Both leave registers untouched and advance one warp slot. -/
theorem bar (tx : OfText (S.prog.env t) line N W) (bid : BarId) (k : Nat)
    (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.bar (.imm bid.val) (.imm k) .sync))
    (meet : p.meetings a = 1)
    (shape : ∀ u, p.shape a m (barRecord (S:=S) t m pc bid k u))
    (reply : ∀ u, p.reply a m (barRecord (S:=S) t m pc bid k u) →
      BarReply (barRecord (S:=S) t m pc bid k u))
    (cont : ∀ u, p.reply a m (barRecord (S:=S) t m pc bid k u) →
      p.Walk t (fun s => K {s with meets := m}) n (pc+1) (m+1) b f
        (barRecord t m pc bid k u :: log))
    (hk : k < 2^32 ∧ k % 32 = 0 := by decide) :
    p.Walk t K (n+1) pc m b (a::f) log := by
  let e := S.prog.env t
  let i : Instr Reg := .bar (.imm bid.val) (.imm k) .sync
  have mask : i.mask = some (.imm full) := rfl
  have count : e.barCount k true = some (if k = 0 then e.ctaSize else k) := by
    by_cases z : k = 0 <;> simp [Env.barCount,z,hk.2]
  have step (s : State) (u : Told) (c : Pick) :
      Instr.step e s u c i = meetStep e s i bid.val false u c
        (barEvs (e.bar bid) (k,none) 0 (if k = 0 then e.ctaSize else k)
          (Lachesis.weight e) true (u.own 2) (u.own 3)) (some s) (ArgOk bid.val u.ins) := by
    have hid : s.barId e (.imm bid.val) = some bid := by
      have hm : bid.val % 4294967296 = bid.val :=
        Nat.mod_eq_of_lt (by have := bid.isLt; omega)
      simp [TState.barId,TState.val,hm,bid.isLt]
    simp only [i,Instr.step,hid,TState.val,Nat.mod_eq_of_lt hk.1,
      BarForm.sync_waits,count,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  refine record tx hp hc ?_ ?_
  · intro s _
    change Can e s i
    refine ⟨.all,.all,?_⟩
    rw [step]
    have named : (full % 2^32).testBit e.lane = true := full_names _
    simp only [meetStep,mask,show s.val e (.imm full) = some full from rfl,
      Option.bind_eq_bind,Option.bind_some,guard,named,↓reduceIte,Option.pure_def]
    exact ⟨_,_,rfl⟩
  rintro s r z hs ⟨u,c,h⟩
  change Instr.step e s u c i = some (r,z) at h
  rw [step] at h
  obtain ⟨-,hr,hz⟩ := meetStep_read h
  let base : State := { pc := pc, meets := m }
  have test : MeetOk s u.ins = MeetOk base u.ins := by simp only [MeetOk,base,hs.pc]
  have sync : syncEvs e s full bid.val false u = syncEvs e base full bid.val false u := by
    simp only [syncEvs,meetEv,base,hs.pc,hs.mt]
  have offer : meetEv e s full bid.val u.ins = meetEv e base full bid.val u.ins := by
    simp only [meetEv,base,hs.pc,hs.mt]
  have rec_eq : r = barRecord (S:=S) t m pc bid k u := by
    rw [← hr]
    simp only [maskAt_full mask,test,sync,offer,barRecord,base]
    cases ht : (MeetOk ({pc := pc, meets := m} : State) u.ins && ArgOk bid.val u.ins) <;> rfl
  rw [rec_eq,meet]
  refine ⟨shape u,fun yes => ?_⟩
  have ok := reply u yes
  have good := (bar_checks m pc bid u).mpr (bar_reply.mp ok)
  refine ⟨bar_pass.mpr ok,_,_,?_,cont u yes⟩
  simp only [test,base,good,↓reduceIte] at hz
  rw [← hz]
  refine ⟨hs.next.pc,congrArg (·+1) hs.mt,hs.kn,?_⟩
  change K {s with pc := 0, regs := fun _ => none, meets := m}
  rw [← hs.mt]
  exact hs.rest

end Lachesis.Backward.Script

#print axioms Lachesis.Backward.Script.bar
#print axioms Lachesis.Backward.Script.bar_covered
#print axioms Lachesis.Backward.Script.post_counts
