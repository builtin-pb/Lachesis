import Model.Prog

/-!
# A launch's participants

What a program's environments say of its threads. No judgment of the model reads it; one of a program built by hand assumes
it (`Exec.HangAt`), and every kernel launch meets it (`KLaunch.prog_launch`).
-/

namespace Lachesis.Prog

variable {Th Cta Clu L R : Type} (P : Prog Th Cta Clu L R)

/-- **The launch's participants** (`Env.ctaSize`, `Env.cluSize`, `Env.wgLanes`). Each thread's
`ctaSize` is 32 for each warp of its CTA that holds a program thread; its `cluSize` is the number of program threads in
its cluster; and its `wgLanes` holds the program threads of its warpgroup by index modulo `wgThreads`. Its warpgroup is
its CTA's `⌊tid / wgThreads⌋`th, `tid` being its index in its CTA (`Env.tid`). So its `lanes` are the lanes of the
program's threads in its warp, a warp's threads being numbered in sequence (S:1656–1658). A litmus program's threads
are the ones it lists. A pair consists of two different CTAs (S:41076–41095), each with its own allocator
(S:38618–38619). The front end's launches meet it (`KLaunch.prog_launch`);
a judgment of a program built by hand assumes it where it reads the widths or takes the two allocator updates together
(`Exec.HangAt`). -/
def Launch [Fintype Th] [DecidableEq Cta] [DecidableEq Clu] : Prop :=
  ∀ t, (P.env t).ctaSize = 32 * ((Finset.univ.filter fun t' => P.cta t' = P.cta t).image fun t' => (P.env t').tid / 32).card ∧
    (P.env t).cluSize = (Finset.univ.filter fun t' => P.clu (P.cta t') = P.clu (P.cta t)).card ∧
    ((P.env t).pair.elim True fun p => (P.env t).alloc.elim True fun a => p.peer a ≠ some a) ∧
    ∀ k : Fin wgThreads, (P.env t).wgLanes.testBit k.val ↔
      ∃ t', P.cta t' = P.cta t ∧ (P.env t').tid / wgThreads = (P.env t).tid / wgThreads ∧ (P.env t').tid % wgThreads = k.val

end Lachesis.Prog
