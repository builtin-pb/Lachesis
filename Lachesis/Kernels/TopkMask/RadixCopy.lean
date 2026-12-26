import Kernels.TopkMask.RadixScanGo
import Kernels.TopkMask.Reset

/-! # Seeding the suffix scan from the global histogram, K578–583 -/

namespace Lachesis.TopkMask.Radix.Scan
open Front Flow
set_option Elab.async false

variable {S : Launches} (t : S.Thread)

/-- The same slot and byte offset as the clearing stores on reset. -/
def offset (j : Nat) := 4 * t.2.2.val + 1024*j

def copy (j : Nat) (tail : Route) : Route :=
  let e := S.prog.env t
  let after := Bar.sync e Site.scanReady tail
  Bar.sync e Site.readBins <|
    if t.2.2.val < 256 then
      Script.ask 466 fun m x p =>
        let v := (x.own 0).loaded 4 (p.num 0)
        (Action.reads [stateWord t (offset t j)] x, m,
         Script.put 467 (Action.writes .weak [word t t.2.2.val] [v]) after)
    else after

variable {t} {j state n m : Nat} {b : Regs} {bad : Record → Prop} {tail : Route}

local notation "Walk" => Go (S.prog.env t) (fun _ _ => True)
  (Script.plan (A := Nat) (S.prog.env t) bad) (fun _ => True)

theorem global_at (H : History S) (hc : Call state t.1.val S.launches[t.1])
    (hj : j < 3) (hu : t.2.2.val < 256)
    (base : b.lookup 362 = some (groupBase t state + offset t j)) :
    opd 0 b (.disp 362 64 0) = some (groupBase t state + offset t j) ∧
    (S.prog.env t).bytes (.sp .global) 4 4 (groupBase t state + offset t j) =
      some (stateWord t (offset t j)) := by
  obtain ⟨bound, mem⟩ := H.state_at hc (o := offset t j) (by unfold offset; omega)
    (by unfold offset; omega)
  refine ⟨?_, mem⟩
  rw [opd, base]
  change some (ofInt 64 (((groupBase t state + offset t j : Nat) : Int) + 0)) = _
  rw [Int.add_zero, ofInt_nat (by omega)]

theorem copy_go (H : History S) (hc : Call state t.1.val S.launches[t.1])
    (hb : Inputs t b) (hj : j < 3)
    (base : b.lookup 362 = some (groupBase t state + offset t j))
    (blank : b.lookup 380 = none)
    (more : Walk (n+1) 469 (m+2) b tail) :
    Walk (n+6) Site.readBins m b (copy t j tail) := by
  have h := H.ofText t
  have next := Bar.go (pc := Site.scanReady) (m := m+1) (n := n) H rfl rfl more
  dsimp only [copy]
  refine Bar.go (pc := Site.readBins) H rfl rfl ?_
  split
  · rename_i hu
    obtain ⟨addr, mem⟩ := global_at H hc hj hu base
    have bytes : (S.prog.env t).elems (.sp .global) 4 1 (groupBase t state + offset t j) =
        some [stateWord t (offset t j)] := by rw [Env.elems_one, mem]; rfl
    refine Go.past (pc := 465) h rfl rfl hb.pred (ind_zero (by omega)) ?_
    refine Action.load (pc := 466) h rfl rfl addr bytes ?_
    intro x p
    refine ⟨some 466, _, Script.asked x p rfl, ?_⟩
    let v := (x.own 0).loaded 4 (p.num 0)
    have loc : ((380,v)::b).lookup 43 = some (1040 + 4 * t.2.2.val) :=
      hb.base
    refine Action.store (pc := 467) (vs := [v]) h rfl rfl (address (i := 0) loc hu)
      rfl (elems t H hu) Script.puts ?_
    intro s hs
    refine next s ⟨hs.pc, hs.mt, ?_, hs.rest⟩
    intro r w hw
    have ne : 380 ≠ r := by rintro rfl; rw [blank] at hw; contradiction
    exact hs.kn ((away (v := v) ne).trans hw)
  · rename_i idle
    exact Go.taken (pc := 465) h rfl rfl hb.pred (ind_ne.mpr (by omega)) (next.mono (by omega))

end Lachesis.TopkMask.Radix.Scan
#print axioms Lachesis.TopkMask.Radix.Scan.copy_go
