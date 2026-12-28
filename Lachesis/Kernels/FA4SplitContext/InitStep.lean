import Kernels.FA4SplitContext.TileArgs
import Kernels.FA4SplitContext.TileMeet

/-! # Warp zero prefetch and mbarrier.init -/
namespace Lachesis.FA4SplitContext.Tile
open Front Lachesis.Flow Prepare

variable {L : Type} {e : Env Reg L} {pc m n : Nat} {rs : Regs}
  {tail : List (Entry L)} (text : OfText e forward.line 5309 0)

structure SetupArea (e : Env Reg L) (B : Nat → Nat → List L) : Prop where
  word : ∀ x, x%8 = 0 → x ≤ 2376 → e.mbar (.sp .shared) (1024+x) = some (B x 8)
  maps : ∀ j < 3, (e.tmap (paramGeneric + 2^18*(j+10))).isSome

theorem setupArea {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
    (H : History c S p f a) (ht : t.1.val = 1) :
    SetupArea (S.prog.env t) (shared t.2.1.val) := by
  constructor
  · intro x al upper
    exact array H ht (k:=8) (n:=8) rfl al (by decide) (by omega)
  · intro j hj
    have maps : (S.prog.env t).tmap = fun i => S.launches[t.1].ℓ.maps.lookup i := by
      rw [Launches.env_own,Launches.late]
      split <;> rfl
    rw [maps,second H ht,H.contract.maps]
    interval_cases j <;> rfl

variable {B : Nat → Nat → List L} (area : SetupArea e B)
include text area
theorem prefetch {j : Nat} {a : Src Reg} (hj : j < 3)
    (hp : Nat.blt pc 5309 = true) (line : forward.line pc = (none,.prefetchMap a))
    (ha : opd 0 rs a = some (paramGeneric + 2^18*(j+10)))
    (next : Walk e n (pc+1) m rs tail) : Walk e (n+1) pc m rs tail := by
  have doIt (s : State) (hs : At (fun _ => True) s pc m rs) (u : Told) (d : Pick) :
      Instr.step e s u d (.prefetchMap a) = some (⟨[],[]⟩,s.adv) := by
    simp only [Instr.step,hs.kn.opd text ha,Option.bind_eq_bind,Option.bind_some,
      guard,area.maps _ hj,true_or,↓reduceIte]
    rfl
  refine Go.silent (pc':=pc+1) text hp line (fun _ _ => rfl)
    (fun s hs => ⟨.all,.all,_,_,doIt s hs _ _⟩) ?_
  rintro s out z hs ⟨u,d,h⟩
  rw [doIt _ hs] at h
  cases h
  exact ⟨rfl,_,hs.next,next⟩

def fresh (pc : Nat) (bytes : List L) (cap : MbCount) : Entry L :=
  {pc, shape := fun _ out => out = ⟨[[.acc ⟨bytes,.fresh cap⟩]],[]⟩}

theorem init_word {x k : Nat} {a b : Src Reg} {cap : MbCount}
    (hp : Nat.blt pc 5309 = true) (line : forward.line pc = (none,.mbInit a b))
    (al : x%8 = 0) (fit : x ≤ 2376)
    (ha : opd 0 rs a = some (1024+x)) (hb : opd 0 rs b = some k)
    (hc : mbCount (k%2^32) = some cap)
    (next : Walk e n (pc+1) m rs tail) :
    Walk e (n+1) pc m rs (fresh pc (B x 8) cap :: tail) := by
  have doIt (s : State) (hs : At (fun _ => True) s pc m rs) (u : Told) (d : Pick) :
      Instr.step e s u d (.mbInit a b) =
        some (⟨[[.acc ⟨B x 8,.fresh cap⟩]],[]⟩,s.adv) := by
    simp only [Instr.step,hs.kn.opd text ha,hs.kn.opd text hb,area.word _ al fit,
      hc,Option.bind_eq_bind,Option.bind_some]
    rfl
  refine act text hp line (fun s hs => ⟨.all,.all,_,_,doIt s hs _ _⟩) ?_
  rintro s out z hs ⟨u,d,h⟩
  rw [doIt _ hs] at h
  cases h
  exact ⟨rfl,fun _ => ⟨_,_,hs.next,next⟩⟩

#print axioms setupArea
end Lachesis.FA4SplitContext.Tile
