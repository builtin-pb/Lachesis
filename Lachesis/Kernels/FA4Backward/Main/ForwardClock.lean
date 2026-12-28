import Kernels.FA4Backward.Main.ForwardClear
import Kernels.FA4Backward.Main.ForwardLeap
import Kernels.FA4Backward.Main.ForwardSkip

/-! # A topological order for the backward loop

At turn i the loader publishes the local words and the odd issuer
votes on the even copies. The even issuer runs through dP and the
compute warps through probabilities. Then the issuer uses the preceding
dS and the compute warps can publish another. The relay returns this
tile's exchange and the reducers retire the previous tile's dQ. At
the upper endpoint there is only a Qᵗ fill and a final interval of
products and reductions. The levels are proof indices, not elapsed
time or an assumption about the order of execution. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named

set_option maxRecDepth 16384
set_option maxHeartbeats 1300000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j k n p q c m r s : Nat}
  {z : Load.Feed} {b : Bool} {a : Act}

def due (p i : Nat) (c : Nat := 1) :=
  match p with
  | 0 | 16 | 320 => 8*i + (if c%2 = 0 then 1 else 0)
  | 304 => 8*(i+1) + (if c%2 = 0 then 1 else 0)
  | 32 | 48 => 8*i
  | 64 | 80 => 8*i+2
  | 40 | 72 => 8*i+3
  | 96 => 8*(i+1)+3
  | 8 | 24 => 8*i+4
  | 336 | 144 | 312 => 8*(i+1)+4
  | 104 => 8*(i+1)+5
  | 56 | 88 | 344 => 8*i+6
  | 352 => 8*i+7
  | _ => 8*(i+1)+7

inductive Need (D : Setup S) (t : S.Thread) : Nat → Nat → Prop where
  | load {z : Load.Feed} {b : Bool} {i j : Nat}
      (role : z.roleOf b t) (ok : z.Valid b (work D t) i)
      (label : j+1 = Load.Feed.phase b i) : Need D t (z.offset (!b)) j
  | pulse {m p q c i k j : Nat} (path : Circuit t p m q c i k)
      (hi : m ≤ work D t) (last : p = 104 → m < work D t) (label : j+1 = m) :
      Need D t p j
  | probe {z : Load.Feed} {i j : Nat}
      (ok : z.Probe (work D t) i) (label : j+1 = i) : Need D t z.ready j

def Published (σ : Stall S) (D : Setup S) (pos : S.Thread → Nat → Nat) (r : Nat) :=
  ∀ ⦃t p i⦄, Active D t → Need D t p i → due p i (block t) < r →
    (plan D σ.H pos).Full Word.mode (.mb (block t) p) i

structure Clock (σ : Stall S) (D : Setup S) (pos : S.Thread → Nat → Nat) (r : Nat) : Prop where
  before : σ.Earlier 1
  emb : ∀ t, Active D t →
    (schedule (actions D) (finish D) t).Embedding σ.H t (actions D t) (pos t)
  ready : Published σ D pos r

namespace Clock

theorem lower (ctx : Clock σ D pos r) (le : s ≤ r) : Clock σ D pos s :=
  ⟨ctx.before,ctx.emb,fun ⦃_ _ _⦄ h need lt => ctx.ready h need (lt.trans_le le)⟩

theorem load (ctx : Clock σ D pos r) (h : Active D t) (role : z.roleOf b t)
    (ok : z.Valid b (work D t) i)
    (time : ∀ j, j+1 = Load.Feed.phase b i → due (z.offset (!b)) j (block t) < r)
    (atI : n = z.pollAt b D t i) : Charge σ D pos t n a := by
  apply Charge.shift _ atI
  intro stop
  obtain ⟨j,eq,missing⟩ := feed_debt ctx.emb ctx.before h role ok stop
  exact missing (ctx.ready h (.load role ok eq) (time j eq))

theorem probe (ctx : Clock σ D pos r) (h : Active D t) (hw : warp t = 13)
    (ok : z.Probe (work D t) i)
    (time : ∀ j, j+1 = i → due z.ready j (block t) < r)
    (atI : n = z.probeAt D t i) : Charge σ D pos t n a := by
  apply Charge.shift _ atI
  intro stop
  obtain ⟨j,eq,missing⟩ := probe_debt ctx.emb ctx.before h hw ok stop
  exact missing (ctx.ready h (.probe ok eq) (time j eq))

theorem pulse (ctx : Clock σ D pos r) (h : Active D t)
    (path : Circuit t p m q c i k) (hi : m ≤ work D t)
    (last : p = 104 → m < work D t)
    (hit : (actions D t)[checkAt D t p m]? = some (Pulse.poll t p m))
    (time : ∀ j, j+1 = m → due p j (block t) < r)
    (atI : n = checkAt D t p m) : Charge σ D pos t n a := by
  apply Charge.shift _ atI
  intro stop
  obtain ⟨j,eq,missing⟩ := pulse_debt ctx.emb ctx.before h path hit stop
  exact missing (ctx.ready h (.pulse path hi last eq) (time j eq))

theorem opened (ctx : Clock σ D pos r) (t : S.Thread) (h : Active D t) :
    Passed σ D pos t (Load.lead D t).length := by
  have eq : (Load.lead D t).length = atTake D t := List.length_append
  rw [eq]
  exact fun _ lt stop => prior_common h ctx.before _ lt stop.pending

end Clock
end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.Clock.pulse
