import Proofs.FA4.Matrix.Records
import Proofs.FA4.Profile
import Proofs.FA4.Protocol.Role

/-!
# Matrix sites along a profile

The barriers are the common role projection. Here the intervening Tensor Memory instructions are labelled with the completion waits, fences and warp barriers which order their accesses. A taken rescaling interval requires its own endpoints.
-/

namespace Lachesis.FA4.Matrix

open Lachesis.Front

inductive Marker where
  | before
  | after
  | wait (store : Bool)
  | sync
  deriving DecidableEq, Repr

/-- The warp barrier after the late P pack in the first and subsequent key blocks. -/
@[match_pattern] def warpPC (z : Nat) : Nat := if z = 0 then 2389 else 3303

def marker (pc : Nat) : Option Marker :=
  match pc with
  | 665 | 726 | 777 | 797 | 863 | 889 | 909 | 1021 | 1041 | 1063 | 1083
  | 1177 | 2532 | 3571 | 3800 | 4041 | 4401 => some .after
  | 2375 | 2388 | 3289 | 3302 | 3783 | 4012 | 4388 | 4748 => some .before
  | 1230 | 2585 | 3782 | 4011 | 4344 | 4704 => some (.wait false)
  | 2374 | 2387 | 3288 | 3301 | 3781 | 4010 => some (.wait true)
  | warpPC 0 | warpPC 1 => some .sync
  | _ => none

def Marker.record (ℓ : KLaunch) (d : KDecoded) (t : Thread ℓ) (p : Point) (r : StepOut Loc) : Marker → Prop
  | .before => r = ⟨[[.fence .tcBefore]],[]⟩
  | .after => r = ⟨[[.fence .tcAfter]],[]⟩
  | .wait b => ∃ s mt, r = ⟨syncEvs (ℓ.env d t.1 t.2) s 0 false mt ++
      [[.asyncWait (.tc b)]],[]⟩
  | .sync => ∃ s mt, s.pc = p.pc ∧ r = ⟨syncEvs (ℓ.env d t.1 t.2) s 0 true mt,[]⟩

/-- Mandatory fences and waits within a tile, excluding the conditional intervals. -/
def mandatory (ℓ : KLaunch) (t : Thread ℓ) (p : Point) : Prop :=
  0 < p.outer ∧ p.outer ≤ passes ℓ t.1 ∧ (marker p.pc).isSome ∧
    (if p.pc < 1177 then t.2.val/32 = 12 ∧ Site.stage (keys ℓ) p.inner p.pc 753 989
     else if p.pc < 3571 then t.2.val < 256 ∧ Site.stage (keys ℓ) p.inner p.pc 2531 3449
     else 4041 ≤ p.pc ∧ t.2.val/128 = 2 ∧ p.inner = keys ℓ)

/-- Count the rescaling intervals from the two after-fences. -/
def rescale (pc u : Nat) : Prop :=
  (3572 ≤ pc ∧ pc ≤ 3780 ∧ (u = 3571 ∨ u = 3781 ∨ u = 3782 ∨ u = 3783)) ∨
  (3801 ≤ pc ∧ pc ≤ 4009 ∧ (u = 3800 ∨ u = 4010 ∨ u = 4011 ∨ u = 4012))

structure Trace {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} (d : KDecoded) (f : Profile ℓ runs) : Prop where
  required : ∀ {t p}, Matrix.required ℓ t (f.wins t) p → f.Prior d t p
  record : ∀ {t i r}, (runs t)[i]? = some r →
    (multiplyAt ℓ t (f.wins t) (f.pos t i) ∨ transferAt ℓ t (f.pos t i)) →
    Records ℓ t (f.wins t) (f.pos t i) r
  mandatory : ∀ {t p}, Matrix.mandatory ℓ t p → f.Prior d t p
  conditional : ∀ {t p u}, f.reached t p → transferAt ℓ t p → rescale p.pc u →
    f.Prior d t {p with pc := u}
  warp : ∀ {t p}, f.reached t p → marker p.pc = some .sync → Matrix.mandatory ℓ t p
  mark : ∀ {t i r m}, (runs t)[i]? = some r → marker (f.pos t i).pc = some m →
    m.record ℓ d t (f.pos t i) r

namespace Trace

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {d : KDecoded} {f : Profile ℓ runs}

theorem warp_prior (H : Trace d f) {t u : Thread ℓ} {p} (hr : f.reached t p)
    (hp : marker p.pc = some .sync) (hc : u.1 = t.1) (hw : u.2.val/32 = t.2.val/32) : f.Prior d u p := by
  apply H.mandatory
  obtain ⟨ho,he,hm,h⟩ := H.warp hr hp
  refine ⟨ho, by rwa [hc], hm, ?_⟩
  have hg : u.2.val/128 = t.2.val/128 := by omega
  have hs : u.2.val < 256 ↔ t.2.val < 256 := by omega
  simpa only [hw,hg,hs] using h

end Trace

end Lachesis.FA4.Matrix
