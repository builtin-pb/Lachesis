import Kernels.FA4Backward.Main.ComputeValueOwner
import Kernels.FA4Backward.Main.ComputeValueRows

/-! # One table over the whole training call

The two saved statistics come from preprocessing. A different
choice of EX2 bits is allowed at each pair. The unique producer
fixes both stored factors for that pair, including all used
padding. The unconstrained positions of the table have no reader. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup
open FA4Causal (Eight)
open FA4Causal.V (halfOf)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {H : History S}

/-- Inputs at the boundary between a transfer's register trace and
the proof identifying which writes its reads see. -/
def Producer.Sources (p : Producer D) (H : History S) (r : Transfer) : Prop :=
  let e := element D p.t p.i p.g p.j
  let b := Load.batch D p.t
  r.Valid D p.t p.i ∧
  Eight (input D.c D.A.ℓ .k b (e.h/8) e.j) (input D.c D.A.ℓ .q b e.h e.i) 0 (r.score p.g p.j) ∧
  Eight (input D.c D.A.ℓ .v b (e.h/8) e.j) (input D.c D.A.ℓ .g b e.h e.i) 0 (r.gv p.g p.j) ∧
  Backward.Final D.A.ℓ H.X (statistic D.c .log₂ b e.h e.i) 4 (r.lse p.g p.j) ∧
  Backward.Final D.A.ℓ H.X (statistic D.c .dot b e.h e.i) 4 (r.dot p.g p.j)

private theorem unique {a : KLaunch} {x v w : Nat}
    (hv : Backward.Final a H.X x 4 v) (hw : Backward.Final a H.X x 4 w) : v = w := by
  obtain ⟨ls,bytes,xs⟩ := hv
  obtain ⟨ys,read,eq⟩ := hw
  obtain rfl := Option.some.inj (bytes.symm.trans read)
  exact (eq v).mp ((xs v).mpr rfl)

/-- Values recorded in the actual store registers. -/
def Producer.products (p : Producer D) (r : Transfer) :=
  (halfOf (r.pWords p.g) p.j, halfOf (r.dWords p.g) p.j)

private theorem factors (R : Producer D → Transfer) :
    ∃ prob ds : Nat → Nat → Nat → Nat → Nat, ∀ p : Producer D,
      let b := Load.batch D p.t
      let e := element D p.t p.i p.g p.j
      p.products (R p) = (prob b e.h e.i e.j,ds b e.h e.i e.j) := by
  have each (b h q k : Nat) : ∃ z, ∀ p : Producer D, Load.batch D p.t = b →
      element D p.t p.i p.g p.j = ⟨h,q,k⟩ → p.products (R p) = z := by
    by_cases ok : b < D.c.batch ∧ h < D.c.channels .q ∧ q < D.c.queries ∧
        k < D.c.padded .k ∧ firstQuery D.c k ≤ q
    · obtain ⟨hb,hh,hq,hk,lo⟩ := ok
      obtain ⟨p,_,only⟩ := producer D hb hh hq hk lo
      refine ⟨p.products (R p),fun u bu eu => ?_⟩
      rw [only u ⟨bu,eu⟩]
    refine ⟨(0,0),fun p bp ep => ?_⟩
    have all := p.bounds
    dsimp only at all
    rw [bp,ep] at all
    exact (ok all).elim
  choose z hz using each
  refine ⟨fun b h q k => (z b h q k).1,fun b h q k => (z b h q k).2,?_⟩
  intro p b e
  exact hz b e.h e.i e.j p rfl rfl

theorem assemble (D : Setup S) (all : S.prog.Executes H.runs H.X)
    (hc : S.prog.Complete H.runs) (cf : Confined D.c D.A.ℓ H.X) (origin : StatOrigin D H)
    (R : Producer D → Transfer) (src : ∀ p : Producer D, p.Sources H (R p)) :
    ∃ T, Statistics D.c D.A.ℓ H.X T ∧ ∀ p : Producer D,
      let b := Load.batch D p.t
      let e := element D p.t p.i p.g p.j
      p.products (R p) = (T.prob b e.h e.i e.j,T.ds b e.h e.i e.j) := by
  have each (b h q : Nat) : ∃ dot log, b < D.c.batch → h < D.c.channels .q →
      q < D.c.queries →
      (∀ T : Table, T.dot b h q = dot → T.log₂ b h q = log → Prepared D.c D.A.ℓ T b h q) ∧
      Backward.Final D.A.ℓ H.X (statistic D.c .dot b h q) 4 dot ∧
      Backward.Final D.A.ℓ H.X (statistic D.c .log₂ b h q) 4 log := by
    by_cases ok : b < D.c.batch ∧ h < D.c.channels .q ∧ q < D.c.queries
    · obtain ⟨d,l,cert⟩ := row D all hc cf origin ok.1 ok.2.1 ok.2.2
      exact ⟨d,l,fun _ _ _ => cert⟩
    exact ⟨0,0,fun hb hh hq => (ok ⟨hb,hh,hq⟩).elim⟩
  choose dot log ready using each
  obtain ⟨prob,ds,stored⟩ := factors R
  let T : Table := ⟨dot,log,prob,ds⟩
  have done (p : Producer D) :
      let b := Load.batch D p.t
      let e := element D p.t p.i p.g p.j
      Backward.Pair D.c D.A.ℓ T b e.h e.i e.j := by
    obtain ⟨hb,hh,hq,_,_⟩ := p.bounds
    obtain ⟨_,fd,fl⟩ := ready _ _ _ hb hh hq
    obtain ⟨valid,kq,vg,logRead,dotRead⟩ := src p
    obtain ⟨pp,dd⟩ := Prod.mk.inj (stored p)
    exact valid.pair p.half p.col (T:=T) kq vg
      (unique logRead fl) (unique dotRead fd) pp dd
  refine ⟨T,?_,stored⟩
  intro b hb h hh q hq
  obtain ⟨pre,fd,fl⟩ := ready b h q hb hh hq
  refine ⟨pre T rfl rfl,fd,fl,?_⟩
  intro k hk lo
  obtain ⟨p,⟨bp,ep⟩,_⟩ := producer D hb hh hq hk lo
  have hit := done p
  dsimp only at hit
  rw [bp,ep] at hit
  exact hit

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.assemble
