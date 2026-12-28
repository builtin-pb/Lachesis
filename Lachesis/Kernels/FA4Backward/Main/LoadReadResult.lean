import Kernels.FA4Backward.Main.LoadReadPublishStats
import Kernels.FA4Backward.Main.ComputeValueDelivery
import Kernels.FA4Backward.Main.ComputeValueFeed
import Proofs.Kit.LemLast

/-! # From a copy and its acquire to a saved statistic

One step handles both a four-byte log and an eight-byte pair of dots.
The local order obligation concerns only writes overlapping that
particular scalar or pair, independent of the width of the TMA read.
-/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open Compute (Producer StatOrigin element)
open Reduction (shared_map)

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {H : History S}
    {t u : S.Thread} {o q r w e : H.E} {n p a b k d l j : Nat}
    {z y : Val} {x : Buffer} {v : Told} {value : Nat}
    {W : Type} {P : Ring.Plan W H.E} {mode : W → Nat → Ring.Mode}

theorem stat_rf
    (copy : H.X.ev w = .unit o ⟨sharedBytes (block t) p 512,.copy e⟩)
    (read : H.X.ev r = .own t (t,d) 0 (.acc ⟨sharedBytes (block t) a l,
      .read .weak .ret y⟩))
    (lo : p ≤ a) (hi : a+l ≤ p+512) (prior : H.X.Cause w r)
    (other : ∀ s, H.X.Writes s → ¬H.X.IsInit s → H.X.Overlap s r → s ≠ w →
      H.X.Cause s w ∨ H.X.Cause r s) :
    ∀ loc ∈ sharedBytes (block t) a l, H.X.rf w loc r := by
  have wr : H.X.Writes w := by rw [Writes,acc?,copy]; rfl
  have rd : H.X.Reads r := by rw [Reads,acc?,read]; rfl
  have ne : w ≠ r := by rintro rfl; rw [copy] at read; cases read
  have nx : ¬H.X.IsInit w := by simp [IsInit,copy]
  have fr : H.X.fp r = sharedBytes (block t) a l := by
    rw [fp_own read]; exact shared_map S _ _ _
  have fw : H.X.fp w = sharedBytes (block t) p 512 := by
    rw [fp_unit copy]; exact shared_map S _ _ _
  intro loc hl
  have hr : H.X.In r loc := by rwa [In,fr]
  have hw : H.X.In w loc := by
    obtain ⟨b,hb,rfl⟩ := mem_sharedBytes.mp hl
    rw [In,fw]
    exact mem_sharedBytes.mpr ⟨a-p+b,by omega,by rw [show p+(a-p+b) = a+b by omega]⟩
  obtain ⟨s,rf⟩ := H.ok.wf.rf_total r loc rd hr
  have eq := LemLast.reads_last H.ok rf rd.not_init wr hw nx ne prior
    (fun z hz hit non diff _ => other z hz non ⟨loc,hit,hr⟩ diff)
  rwa [← eq]

theorem stat_result (p₀ : Producer D)
    (all : S.prog.Executes H.runs H.X) (hc : S.prog.Complete H.runs)
    (cf : Confined D.c D.A.ℓ H.X) (origin : StatOrigin D H)
    (hu : Active D u) (cta : block u = block p₀.t)
    (hx : x = .dot ∨ x = .log₂)
    (site : (H.runs u)[n]? = some (record D u x (firstTile D p₀.t+p₀.i) p b v))
    (wait : H.X.ev q = .own p₀.t (p₀.t,k) 1 (.acc ⟨sharedBytes (block p₀.t) b 8,
      .read (.strong .acquire .cta) (.wait (.parity (Phase.odd .parity (p₀.i%2)))) z⟩))
    (read : H.X.ev r = .own p₀.t (p₀.t,d) 0 (.acc ⟨sharedBytes (block p₀.t) a l,
      .read .weak .ret y⟩))
    (kd : k < d) (pos : 0 < l) (lo : p ≤ a) (hi : a+l ≤ p+512)
    (take : ∀ w o e z, H.X.ev w = .unit o ⟨sharedBytes (block p₀.t) p 512,.copy e⟩ →
        (∀ l' ∈ sharedBytes (block p₀.t) a l, H.X.rf w l' r) →
        (H.X.wv w).part 32 p₀.column = some z → value = z)
    (proto : P.Protocol mode H.X)
    (link : ∀ o s w e, H.X.ev o = .own u (u,n) 0 (.issue .bulkMb) →
      H.X.ev s = .unit o (.signal (sharedBytes (block u) b 8) (.mb 0 (-512)) (v.unit 0 2)) →
      H.X.ev w = .unit o ⟨sharedBytes (block u) p 512,.copy e⟩ →
      (∃ word slot, P.arr word p₀.i slot s ∧ P.wait word (p₀.i+1) q) ∧
      ∀ g, H.X.Writes g → ¬H.X.IsInit g → H.X.Overlap g r → g ≠ w →
        H.X.Cause g w ∨ H.X.Cause r g) :
    let arg := element D p₀.t p₀.i p₀.g p₀.j
    Backward.Final D.A.ℓ H.X (statistic D.c x (batch D p₀.t) arg.h arg.i) 4 value := by
  unfold record at site
  obtain ⟨o,rd,w,s,_,own,globalRead,copy,sig,_⟩ := tile_events all site
  obtain ⟨val,part,fin⟩ := p₀.delivered all hc cf origin hu cta hx own globalRead copy
  obtain ⟨⟨word,slot,pay,ask⟩,other⟩ := link o s w rd own sig copy
  have before := stat_publish p₀.active cta own copy sig wait read pos kd
    proto pay ask (Nat.lt_succ_self _)
  rw [cta] at copy
  have rf := stat_rf copy read lo hi before other
  rw [take _ _ _ _ copy rf part]
  exact fin

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.stat_result
