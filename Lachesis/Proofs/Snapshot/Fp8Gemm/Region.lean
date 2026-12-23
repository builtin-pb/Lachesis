import Proofs.Snapshot.Fp8Gemm.Chart

/-! # A register across a region of sites

A region is a set of sites entered only from given lines, in which given registers are never written. At a record inside,
the registers hold what they held just after the thread last entered. Sites the thread is known never to reach do not
count, so a branch the launch decides can remove a write. -/
namespace Lachesis.Project
open Flow Warp

structure Region where
  inside : Nat → Bool
  entry : Nat → Bool
  keep : List Nat

/-- The sites from `a` to `b`, entered from the lines of a list. -/
def Region.span (a b : Nat) (entry keep : List Nat) : Region :=
  ⟨fun p => a ≤ p && p ≤ b,entry.contains,keep⟩

def Region.check (g : Region) (c : Chart) (code : List Line) : Bool :=
  !g.inside 0 && code.zipIdx.all fun (l,p) => !c.live p ||
    if g.inside p then g.keep.all fun d => !(Instr.dsts l.2).contains d
    else g.entry p || (after (c.choice p) code.length p l.1 l.2).all fun q => !g.inside q

variable {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)} {j : Nat}

/-- What the caller knows of a thread's branches is right, and it stays on the live sites. -/
structure Trace.Follows (x : Trace e rs) (c : Chart) : Prop where
  known : ∀ k < rs.length, ∀ g q b, e.code[(x.st k).pc]? = some (g,.bra q) → c.choice (x.st k).pc = some b →
    c.live (x.st k).pc → g.eval e (x.st k) = some b
  live : ∀ k < rs.length, c.live (x.st k).pc = true

theorem Trace.follows {x : Trace e rs} {c : Chart} (start : (x.st 0).pc = 0) (real : x.Sound) (ok : c.check e.code)
    (known : ∀ k < rs.length, ∀ g q b, e.code[(x.st k).pc]? = some (g,.bra q) → c.choice (x.st k).pc = some b →
      c.live (x.st k).pc → g.eval e (x.st k) = some b) : x.Follows c :=
  ⟨known,fun _ lt => (x.charted start real c ok known lt).1⟩

variable {x : Trace e rs} {c : Chart}

/-- The last entry of a region, and the registers since. -/
theorem Trace.Follows.entered (f : x.Follows c) (start : (x.st 0).pc = 0) (real : x.Sound) {g : Region}
    (ok : g.check c e.code = true) (lt : j < rs.length) (here : g.inside (x.st j).pc = true) :
    ∃ k < j, g.entry (x.st k).pc = true ∧ g.inside (x.st k).pc = false ∧ (∀ m, k < m → m ≤ j → g.inside (x.st m).pc = true) ∧
      ∀ d ∈ g.keep, (x.st j).regs d = (x.st (k+1)).regs d := by
  simp only [Region.check,Bool.and_eq_true,Bool.not_eq_true'] at ok
  induction j with
  | zero => rw [start,ok.1] at here; contradiction
  | succ j ih =>
    have before : j < rs.length := by omega
    obtain ⟨gd,i,site⟩ := real.line x before
    have valid := real (List.getElem?_eq_getElem before)
    have line := List.all_eq_true.mp ok.2 ((gd,i),(x.st j).pc) (List.mk_mem_zipIdx_iff_getElem?.2 site)
    simp only [f.live j before,Bool.not_true,Bool.false_or] at line
    have clean := real.clean x lt
    split at line
    · rename_i inside
      obtain ⟨k,hk,en,out,all,same⟩ := ih before inside
      refine ⟨k,by omega,en,out,fun m lo hi => ?_,fun d hd => ?_⟩
      · rcases Nat.lt_or_eq_of_le hi with l|rfl
        · exact all m lo (by omega)
        exact here
      obtain ⟨_,_,_,site',facts⟩ := stepFacts valid
      cases site.symm.trans site'
      rw [facts.regs clean d (by simpa using List.all_eq_true.mp line d hd)]
      exact same d hd
    rename_i outside
    refine ⟨j,by omega,?_,by simpa using outside,fun m lo hi => by obtain rfl : m = j+1 := by omega
                                                                   exact here,fun _ _ => rfl⟩
    rcases Bool.or_eq_true_iff.mp line with en|no
    · exact en
    have go := Valid.after valid site clean (choice := c.choice (x.st j).pc)
      (fun b hb q hq => f.known j before gd q b (hq ▸ site) hb (f.live j before))
    have := List.all_eq_true.mp no _ go
    rw [here] at this
    contradiction

end Lachesis.Project
