import Proofs.Snapshot.Fp4Gemm.Static.Quote
import Proofs.Snapshot.Shared.Project.Interval
import Proofs.Kit.Warp.Idle

/-! # What a thread keeps whatever goes wrong

Past a load that returned an unknown word, or past a line that failed, a tape says nothing more. Some registers are still
known: those that no failing line writes, and those computed from them. A `World` is a list of such registers with their terms,
under one valuation; a table gives every line the worlds a thread may be in there. `closed` checks that any step an issued
record can take from a world of the table lands in another. The step of an unguarded computation on known words is the one it
computes; any other step may stay, go on or branch either way, and may leave anything in the registers its line writes. -/
namespace Lachesis.Static
open Flow Warp Project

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
  p :: (p+1) :: ((if l.2 matches .exit then [R.size] else []) ++ succs p l.1 l.2)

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

variable {L : Type} [DecidableEq L] {e : Env Nat L} {s z : State} {r : StepOut L} {ρ : Valuation} {R : Setting}
  {b b' : Bank} {i : Instr Nat} {l : Line} {w : World} {T : Nat → List World} {q : Nat}

/-- What the table says of a state. -/
def Within (T : Nat → List World) (ρ : Valuation) (s : State) : Prop := ∃ w ∈ T s.pc, FitsFields ρ w s

theorem covers.fits (h : covers b w) (hb : Holds ρ b s) : FitsFields ρ w s := fun d v m =>
  hb (by simpa using List.all_eq_true.mp h (d,v) m)

omit [DecidableEq L] in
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
    refine ⟨⟨(),⟨[],[]⟩,(s.set d v).adv,by simp [Instr.step,vx,vy,hv]⟩,?_⟩
    rintro r z ⟨⟨⟩,step⟩
    simp only [Instr.step,vx,vy,hv,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,rfl⟩ := step
    exact ⟨rfl,(hb.set (fits_term.mpr rfl) d).adv⟩
  · rw [hw] at h
    obtain ⟨can,all⟩ := silent_ok hs hb h
    exact ⟨can,fun r z t => (all r z t).2.imp id And.right⟩

/-- An issued step from a world goes where `after` says. -/
theorem after_ok (hw : R.window = e.window) (hm : R.mapa = e.mapa) (hn : R.size = e.code.length) (site : e.code[s.pc]? = some l)
    (clean : s.fault = true → l.2.mask.isSome) (hb : FitsFields ρ w s) (st : Issued e s r z) :
    z.pc ∈ (after R s.pc w l).1 ∧ Holds ρ (after R s.pc w l).2 z := by
  obtain ⟨g,i⟩ := l
  have lost : z.pc ∈ anywhere R s.pc (g,i) ∧ Holds ρ (initial (w.filter fun x => !(Instr.dsts i).contains x.1)) z := by
    obtain ⟨g',i',site',go,frame⟩ := Issued.frame st
    cases site.symm.trans site'
    constructor
    · rcases go with h | h | ⟨h,rfl⟩ | h
      · simp [anywhere,h]
      · simp [anywhere,h]
      · simp [anywhere,h,hn]
      · simp [anywhere,h]
    refine FitsFields.holds fun d v m => ?_
    obtain ⟨m,out⟩ := List.mem_filter.mp m
    rw [frame d (by simpa using out)]
    exact hb d v m
  unfold after
  dsimp only at clean ⊢
  split
  · exact lost
  rename_i mask
  have hf : s.fault = false := by
    cases h : s.fault with
    | false => rfl
    | true => exact (mask (clean h)).elim
  have hb' := hb.holds
  have valid (can : ∃ r z, Valid e s r z) : Valid e s r z := Ready.valid can st
  split
  · rename_i hg
    obtain ⟨v,all⟩ := skip site (hb'.branch e hg) hf
    obtain ⟨_,rfl⟩ := all r z (valid ⟨_,_,v⟩)
    exact ⟨by simp [TState.adv],hb'.adv⟩
  · rename_i hg
    split
    · rename_i q b' hc
      obtain ⟨can,all⟩ := certain_ok hw hm hb' hc
      have on := hb'.branch e hg
      obtain ⟨pc,h⟩ := all r z (took site on hf (valid (can.valid site on hf)))
      exact ⟨by simp [pc],h⟩
    · exact lost
  · exact lost

variable {rs : List (StepOut L)} (x : Trace e rs)

/-- **From a world of a closed table a thread never leaves the table**, whatever its records return and wherever they fail. -/
theorem Within.stays {k j : Nat} (hw : R.window = e.window) (hm : R.mapa = e.mapa) (hn : R.size = e.code.length)
    (ok : closed R e.code T = true) (start : Within T ρ (x.st k)) (clean : (x.st k).fault = false) (le : k ≤ j) (hj : j ≤ rs.length) :
    Within T ρ (x.st j) := by
  suffices Within T ρ (x.st j) ∧ ((x.st j).fault = true → ∀ l, e.code[(x.st j).pc]? = some l → l.2.mask.isSome) from this.1
  induction j, le using Nat.le_induction with
  | base => exact ⟨start,by simp [clean]⟩
  | succ j _ ih =>
    obtain ⟨⟨w,hw',hb⟩,fault⟩ := ih (by omega)
    have st := x.step (List.getElem?_eq_getElem (show j < rs.length by omega))
    obtain ⟨g,i,site,_⟩ := Issued.frame st
    constructor
    · have here := lines.get ok site
      rw [Nat.zero_add] at here
      have here := List.all_eq_true.mp here w hw'
      obtain ⟨go,h⟩ := after_ok hw hm hn site (fun f => fault f _ site) hb st
      obtain ⟨w',mem,cov⟩ := List.any_eq_true.mp (List.all_eq_true.mp here _ go)
      exact ⟨w',mem,covers.fits cov h⟩
    intro bad l at'
    rcases st with v | ⟨_,_,past⟩
    · obtain ⟨g',o,_,_,site',mask,_⟩ := step_fault v bad
      rw [fault_state v bad] at at'
      cases at'.symm.trans site'
      exact mask
    rw [past.1] at bad; cases bad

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
