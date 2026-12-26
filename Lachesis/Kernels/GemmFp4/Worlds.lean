import Kernels.GemmFp4.Propose
import Proofs.Kit.Warp.Later

/-! # Shared addresses after the allocation barrier

A table of symbolic registers at each PC is closed even for records that
follow a failure. Only known operands are evaluated. A step on unknown
operands forgets its destinations and admits every possible successor. -/
namespace Lachesis.Static
open Flow Warp
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

abbrev World := Fields

/-- The size of the code, the thread's window, and what `mapa` answers it. -/
structure Setting where
  size : Nat
  window : Nat
  mapa : Nat → Nat → Option Nat

/-- The one step of a line that emits nothing and whose operands are known. -/
def certain (R : Setting) (p : Nat) (b : Bank) : Instr Nat → Option (Nat × Bank)
  | .mapa d x y => match read id R.window b x, read id R.window b y with
    | some (some (.lit m)), some (some (.lit n)) => (R.mapa m n).map fun v => (p+1,b.insert d (some (.lit v)))
    | _, _ => none
  | i => silent id R.window p b i

/-- Where any step goes. -/
def anywhere (R : Setting) (p : Nat) (l : Line) : List Nat :=
  R.size :: (p+1) :: succs p l.1 l.2

def branch (b : Bank) : Guard Nat → Option Bool
  | none => some true
  | some (d, pos) => do
    let some (.lit n) ← b[d]? | none
    return (n != 0) == pos

/-- Where a step from a world goes, and what is known there. -/
def after (R : Setting) (p : Nat) (w : World) (l : Line) : List Nat × Bank :=
  let lost := (anywhere R p l,initial (w.filter fun x => !(Instr.dsts l.2).contains x.1))
  if l.2.mask.isSome then lost else match branch (initial w) l.1 with
    | some false => ([p+1],initial w)
    | some true => match certain R p (initial w) l.2 with
      | some (q,b) => ([q],b)
      | none => lost
    | none => lost

def covers (b : Bank) (w : World) : Bool := w.all fun x => b[x.1]? == some x.2

/-- A test of every line with its number, in one pass. -/
def lines (f : Nat → Line → Bool) : Nat → List Line → Bool
  | _, [] => true
  | p, l :: ls => f p l && lines f (p+1) ls

theorem lines.get {f : Nat → Line → Bool} {code : List Line} {p k : Nat} {l : Line} (h : lines f k code = true) (site : code[p]? = some l) :
    f (k+p) l = true := by
  induction code generalizing k p with
  | nil => simp at site
  | cons a code ih =>
    simp only [lines,Bool.and_eq_true] at h
    cases p with
    | zero => cases site; exact h.1
    | succ p => rw [show k+(p+1) = k+1+p by omega]; exact ih h.2 (by simpa using site)

/-- Every step from a world of the table leads to another. -/
def closed (R : Setting) (code : List Line) (T : Nat → List World) : Bool :=
  lines (fun p l => (T p).all fun w => match after R p w l with | (qs,b) => qs.all fun q => (T q).any (covers b)) 0 code

variable {L : Type} {e : Env Nat L} {s z : State} {r : StepOut L} {ρ : Valuation} {R : Setting}
  {b b' : Bank} {i : Instr Nat} {l : Line} {w : World} {T : Nat → List World} {q : Nat}

/-- What the table says of a state. -/
def Within (T : Nat → List World) (ρ : Valuation) (s : State) : Prop := ∃ w ∈ T s.pc, FitsFields ρ w s

theorem covers.fits (h : covers b w) (hb : Holds ρ b s) : FitsFields ρ w s := fun d v m =>
  hb (by simpa using List.all_eq_true.mp h (d,v) m)

theorem certain_ok (hw : R.window = e.window) (hm : R.mapa = e.mapa) (hb : Holds ρ b s) (h : certain R s.pc b i = some (q,b')) :
    Can e s i ∧ ∀ r z, Took e s i r z → z.pc = q ∧ Holds ρ b' z := by
  have hs : Sound ρ id := fun _ => rfl
  unfold certain at h
  split at h
  · rename_i d x y
    split at h <;> try cases h
    rename_i m n hx hy
    obtain ⟨v,hv,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    rw [hw] at hx hy
    obtain ⟨_,vx,fx⟩ := hb.read (e := e) hs hx
    obtain ⟨_,vy,fy⟩ := hb.read (e := e) hs hy
    obtain rfl := fits_term.mp fx
    obtain rfl := fits_term.mp fy
    rw [hm] at hv
    simp only [Term.eval] at vx vy
    refine ⟨⟨.all,.all 0,⟨[],[]⟩,(s.set d v).adv,by simp [Instr.step,vx,vy,hv]⟩,?_⟩
    rintro r z ⟨_,_,step⟩
    simp only [Instr.step,vx,vy,hv,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,rfl⟩ := step
    exact ⟨rfl,(hb.set (fits_term.mpr rfl) d).adv⟩
  · rw [hw] at h
    obtain ⟨can,all⟩ := silent_ok hs hb h
    exact ⟨can,fun r z t => (all r z t).2⟩


theorem Holds.branch (h : Holds ρ b s) (e : Env Nat L) {g : Guard Nat} {a : Bool}
    (hg : branch b g = some a) : g.eval e s = some a := by
  rcases g with _ | ⟨d, pos⟩
  · exact hg
  simp only [Static.branch, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
  obtain ⟨_ | t, hd, ha⟩ := hg
  · contradiction
  cases t <;> try contradiction
  obtain ⟨n, hn, hf⟩ := h hd
  rw [fits_term, Term.eval] at hf
  subst n
  simpa only [Guard.eval, TState.val, hn, Option.map_some, Option.pure_def] using ha

/-- Nonquiet instructions of this text. The other instructions satisfy
`Valid.quiet`, so their PC is already covered by `StepFacts`. -/
def supported : Instr Nat → Bool
  | .cpBulk .. | .bar _ _ .sync | .cluArrive .. | .cluWait | .shfl .. | .elect .. | .tcWait ..
  | .alloc .. | .dealloc .. | .relinquish | .tcLd .. => true
  | i => i.quiet

private theorem meet_pc {x : Nat} {ord ok : Bool} {told : Told} {pick : Pick}
    {rest : List (List (Ev L))} {a : Option State}
    (h : meetStep e s i x ord told pick rest a ok = some (r,z))
    (keep : ∀ u, a = some u → u.pc = s.pc) :
    z.pc = s.pc+1 ∨ z.pc = e.code.length := by
  rw [← (meetStep_read h).2.2]
  cases yes : (MeetOk s told.ins && ok) <;> cases ha : a <;> cases holds : i.holds <;>
    simp [TState.adv,TState.past,holds] <;> exact .inl (keep _ ha)

private theorem failed_pc {g : Guard Nat} (site : e.code[s.pc]? = some (g,i))
    (ok : supported i) (v : Valid e s r z) (fail : r.fails = true) :
    z.pc = s.pc+1 ∨ z.pc = e.code.length := by
  by_cases quiet : i.quiet = true
  · cases (v.quiet site quiet).symm.trans fail
  rw [Valid,site] at v
  rcases post_of_step v with ⟨_,told,pick,step⟩|⟨_,rfl,rfl⟩
  swap; · contradiction
  cases i <;> try exact (quiet ok).elim
  case cpBulk => rw [(cpBulk_own step).2]; exact .inl rfl
  case' bar f => cases f <;> try contradiction
  all_goals
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at step
    try cases_type* And Exists
    try subst_vars
  all_goals first
    | (apply meet_pc ‹_›; intro u hu; cases hu; rfl)
    | (apply meet_pc ‹_›; intro u hu; obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hu; rfl)
    | (obtain ⟨_,_,⟨_,_,rfl⟩|⟨_,_,rfl⟩⟩ := tcStep_cases ‹_› <;> exact .inl rfl)
    | (rcases tcIssue_cases ‹_› with ⟨_,rfl,_⟩|⟨_,_,rfl⟩
       · simp [StepOut.fails,syncEvs,meetEv] at fail
       · exact .inl rfl)

variable [DecidableEq L]

private theorem frame {g : Guard Nat} (hn : R.size = e.code.length)
    (site : e.code[s.pc]? = some (g,i)) (ok : supported i) (v : Next e s r z) :
    z.pc ∈ anywhere R s.pc (g,i) ∧ ∀ d ∉ i.dsts, z.regs d = s.regs d := by
  have good {s z : State} {r : StepOut L} (site : e.code[s.pc]? = some (g,i)) (v : Valid e s r z) :
      z.pc ∈ anywhere R s.pc (g,i) ∧ ∀ d ∉ i.dsts, z.regs d = s.regs d := by
    obtain ⟨g',i',line,facts⟩ := stepFacts v
    cases line.symm.trans site
    refine ⟨?_,facts.regs⟩
    simp only [anywhere,List.mem_cons,hn]
    cases f : r.fails with
    | true => exact (failed_pc line ok v f).elim (fun h => .inr (.inl h)) Or.inl
    | false =>
      have pc := facts.pc f
      unfold nextPc at pc
      split at pc <;> try contradiction
      · have := Option.some.inj pc; simp [succs,this]; split <;> simp
      · exact .inl (Option.some.inj pc).symm
      · exact .inr (.inl (Option.some.inj pc).symm)
  rcases v with v|f
  · exact good site v
  cases f with
  | error _ line _ =>
    cases line.symm.trans site
    simp only [anywhere,List.mem_cons,TState.past,hn]
    constructor
    · split <;> simp
    · intro d hd; exact ite_eq_right hd
  | @unset _ _ _ b full _ line _ _ does left =>
    cases line.symm.trans site
    exact ⟨(good (s := {s with regs := full}) line does).1,left⟩


theorem after_ok (hw : R.window = e.window) (hm : R.mapa = e.mapa) (hn : R.size = e.code.length)
    (site : e.code[s.pc]? = some l) (ok : supported l.2)
    (hb : FitsFields ρ w s) (st : Next e s r z) :
    z.pc ∈ (after R s.pc w l).1 ∧ Holds ρ (after R s.pc w l).2 z := by
  obtain ⟨g,i⟩ := l
  have lost : z.pc ∈ anywhere R s.pc (g,i) ∧ Holds ρ (initial (w.filter fun x => !(Instr.dsts i).contains x.1)) z := by
    obtain ⟨go,regs⟩ := frame hn site ok st
    refine ⟨go,FitsFields.holds fun d v m => ?_⟩
    obtain ⟨m,out⟩ := List.mem_filter.mp m
    rw [regs d (by simpa using out)]
    exact hb d v m
  unfold after
  dsimp only
  split
  · exact lost
  have hb' := hb.holds
  have valid (can : ∃ r z, Valid e s r z) : Valid e s r z := by
    obtain ⟨u,y,take⟩ := can
    exact st.resolve_right fun fail => fail.noStep.2 u y take
  split
  · rename_i hg
    obtain ⟨v,all⟩ := skip site (hb'.branch e hg)
    obtain ⟨_,rfl⟩ := all r z (valid ⟨_,_,v⟩)
    exact ⟨by simp [TState.adv],hb'.adv⟩
  · rename_i hg
    split
    · rename_i q b' hc
      obtain ⟨can,all⟩ := certain_ok hw hm hb' hc
      have on := hb'.branch e hg
      obtain ⟨pc,h⟩ := all r z (took site on (valid (can.valid site on)))
      exact ⟨by simp [pc],h⟩
    · exact lost
  · exact lost

theorem Within.step (hw : R.window = e.window) (hm : R.mapa = e.mapa) (hn : R.size = e.code.length)
    (ok : closed R e.code T) (kinds : e.code.all (fun x => supported x.2))
    (h : Within T ρ s) (st : Next e s r z) : Within T ρ z := by
  have line : ∃ l, e.code[s.pc]? = some l := by
    rcases st with v|f
    · obtain ⟨_,_,site,_⟩ := stepFacts v
      exact ⟨_,site⟩
    · exact Option.isSome_iff_exists.mp (by
        cases a : e.code[s.pc]? with
        | none => exact (f.noStep.1 a).elim
        | some => rfl)
  obtain ⟨l,site⟩ := line
  obtain ⟨w,hw',hb⟩ := h
  have here := lines.get ok site
  rw [Nat.zero_add] at here
  have here := List.all_eq_true.mp here w hw'
  obtain ⟨go,h⟩ := after_ok hw hm hn site (List.all_eq_true.mp kinds _ (List.mem_of_getElem? site)) hb st
  obtain ⟨w',mem,cov⟩ := List.any_eq_true.mp (List.all_eq_true.mp here _ go)
  exact ⟨w',mem,covers.fits cov h⟩

/-! ## Proposing a table -/

/-- Follow every step from a world, as a compiled program: at each line the worlds met there, with those of the registers
`keep` that may still be read. -/
def explore (R : Setting) (code : Array Line) (keep : List Nat) (alive : Array (List Nat)) (p : Nat) (w : World) : Array (List World) := Id.run do
  let trim (q : Nat) (b : Bank) : World := keep.filterMap fun d =>
    if (alive.getD q []).contains d then b[d]?.map (d,·) else none
  let mut out : Array (List World) := .replicate (code.size+1) []
  let mut todo := [(p,w)]
  for _ in [0:100000] do
    match todo with
    | [] => return out
    | (p,w) :: rest =>
      todo := rest
      if (out.getD p []).contains w then continue
      out := out.set! p (w :: out.getD p [])
      if let some l := code[p]? then
        let (qs,b) := after R p w l
        todo := qs.eraseDups.map (fun q => (q,trim q b)) ++ todo
  return out

end Lachesis.Static
#print axioms Lachesis.Static.Within.step
