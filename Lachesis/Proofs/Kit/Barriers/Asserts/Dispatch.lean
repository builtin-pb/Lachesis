import Proofs.Kit.Barriers.Asserts.Transfer
import Proofs.Kit.Barriers.Dispatch.Counting

/-!
# Serial responses as inputs to interval assertions

An interval starts at a read. The ordinal is the number of the
observed phase. Additional acquires between two reads are allowed.
The expressions supplied for the pair can depend on its position
but must denote the two halves of the actual response.
-/

namespace Lachesis.Flow.Barriers.Walk.Intervals

open Front Exec.Protocol Mailbox

variable {E Q K : Type} {ℓ : KLaunch} {d : KDecoded} {stride : Nat}
  {runs issued : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {s : Description Q} {name : String} {last : Q} {p : Program}
  {win : Nat → Nat → Fin 32} {box : Mailbox}
  {w : Intervals K} {g : Schedule Q LocalWord Nat} {frame : Frame}

/-- Intervals use only the pair loaded at each read in this lane.
Agreement with a serial history is one way to supply these values. -/
theorem responding [DecidableEq Q] (h : Blocks s d ℓ name last) (ready : s.Evidence d g)
    (ha : ℓ.Admits d) (slots : Warp.slots stride d)
    (names : (d.V.vars.map (·.name)).Nodup) (clean : d.body.all (fun gi => !Warp.writesParam gi.2))
    (pairs : ∀ {pc : Nat} {g : Guard Nat} {l h : Nat} {src},
      d.body[pc]? = some (g,Instr.ld .weak (.sp .shared) 8 [l,h] src) → g = none)
    (sync : broadcasts d p) (code : p.code = d.body.toArray) (tested : w.ready p d.body)
    (hr : (ℓ.prog d).Runs runs) (sub : runs t <+: issued t)
    (he : (ℓ.prog d).Executes issued G)
    (hl : ∀ u, Prog.Later ((ℓ.prog d).env u) ((ℓ.prog d).env u).start (issued u)) (adm : G.Admitted)
    (el : Warp.Elections ℓ d runs (fun t => t.2.val%32 == (win t.1 (t.2.val/32)).val))
    (pay : Nat → Nat)
    (vector : ∀ {n}, n < (runs t).length →
      ReplyAt (tape t) (s.crew.memberAt (ℓ := ℓ) win t).inp (.mb box.full) pay n)
    (scan : box.Scanned (s.crew.memberAt (ℓ := ℓ) win t).inp.base (tape t))
    (seg : ∃ zs, Segment (tape t) (s.crew.memberAt (ℓ := ℓ) win t).inp 0 (runs t).length zs)
    (ctx : Nat → Valuation) (tag : Nat → K)
    (start : tag 0 = w.first) (next : ∀ m, tag (m+1) ∈ w.labels)
    (guard : ∀ line : Flow.Line, w.split line.2 = reader line)
    (entry : frame.HoldsAt (valuation ℓ stride (ctx 0)) ((ℓ.prog d).env t).start)
    (stable : ∀ i j x, w.stable x → valuation ℓ stride (ctx i) x = valuation ℓ stride (ctx j) x)
    (correct : ∀ i, Rules.Correct (valuation ℓ stride (ctx i)) (w.external (tag i)).rules)
    (args : ∀ i, (w.external (tag i)).parameters = parameter)
    (returns : ∀ i {x y}, (w.external (tag (i+1))).pair 0 = some (x,y) →
      x.eval (valuation ℓ stride (ctx (i+1))) = bits (pay i) 0 64 ∧
      y.eval (valuation ℓ stride (ctx (i+1))) = bits (pay i) 64 64) :
    let l := s.crew.memberAt (ℓ := ℓ) win t
    w.Facts p l.inp frame (tape t)
      ⟨current (tape t) l.inp (.mb box.full),tag,fun i => valuation ℓ stride (ctx i)⟩ := by
  intro l
  refine ⟨code,tested,fun mem => ready.supports mem,(h.entry win t).2.2.1,start,entry,?_,
    fun _ _ => correct _,?_⟩
  · intro j g i lt site
    dsimp only
    rw [guard (g,i)]
    split
    · rename_i read
      obtain ⟨more,eq⟩ := Mailbox.advance scan seg lt site read
      refine ⟨?_,more,by rw [eq]; exact next _,stable _ _⟩
      simp only [reader] at read
      split at read <;> first | contradiction | exact pairs site
    rename_i no
    rw [current]
    simp [site,no]
  intro j g i z lt live line site active onGuard
  refine ⟨reply sync h.aligned hr.2.1 el (h.entry win t).1 (h.addressed win t).rank
    lt live line site active onGuard,?_,?_⟩
  · rintro x ds k rfl
    dsimp only
    rw [args]
    exact parameter_prefix (tape := tape) (t := t) ha slots names clean sub hl he.upTo adm
      lt (fun _ _ ev => he.own_event ev) line onGuard _
  rintro lo hi src x y rfl found
  obtain rfl := pairs line
  have pair := vector lt line
  obtain ⟨_,eq⟩ := Mailbox.advance scan seg lt line rfl
  dsimp only at pair found ⊢
  rw [eq] at found ⊢
  obtain ⟨a,b⟩ := returns _ found
  rw [pair,a,b]
  rfl

end Lachesis.Flow.Barriers.Walk.Intervals

namespace Lachesis.Flow.Barriers.Mailbox
open Front Exec.Protocol

theorem Responses.inside {E : Type} {ℓ : KLaunch} {d : KDecoded}
    {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
    {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
    {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
    {input w index} {v : Fin ℓ.nctas → Stream}
    (R : Responses G tape input w index) (he : (ℓ.prog d).Executes runs G)
    (hs : (ℓ.prog d).Scheduled runs) (hv : ∀ j, History G index j (v j))
    (j : Fin ℓ.nctas) (m : Nat) (h : m ≤ (v j).extra) :
    Inside ℓ.grid ((v j).tile (ℓ := ℓ) j m) := by
  cases m with
  | zero => exact (inside_pos (g := ℓ.grid) j.isLt).1
  | succ m =>
    obtain ⟨a,t,q,k,r,ev,atJ,_⟩ := (hv j).2.1 h
    obtain ⟨_,_,_,_,_,ct,cl,_⟩ := he.upTo
    rw [ct,cl] at atJ
    have live := he.started ev
    rw [atJ] at live
    exact (R.assigned he.upTo hs hv live h).1

end Lachesis.Flow.Barriers.Mailbox
