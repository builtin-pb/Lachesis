import Kernels.FA4Backward.Main.ExchangeRoles
import Kernels.FA4Backward.Main.ExchangeEvents

/-! # All users of an exchange byte, labeled by work tile -/

namespace Lachesis.Backward.Main.Exchange
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {e y o v w a q z : H.E} {i j k n m c d p r : Nat}
  {x : Ev Place} {l : Place}

variable {r' : Record} {st : List (Lachesis.Access Place Nat .unit)}
  {b : Lachesis.Access Place Nat .unit} {z' : Loc}
local notation "I" => ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host

open FA4Causal (spot)
open Load
variable {g s h : Nat} {act : Act} {v' : Val} {rec : Record}

inductive Writer (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat) :
    Nat → H.E → Prop where
  | put {t : S.Thread} {i g k : Nat} {e : H.E} (x : Put D H pos t i g k e) : Writer D H pos i e
  | peer {t : S.Thread} {i : Nat} {o r w a : H.E} (x : Move D H pos t i o r w a) : Writer D H pos i w

inductive Reader (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat) :
    Nat → H.E → Prop where
  | copy {t : S.Thread} {i : Nat} {o r w a : H.E} (x : Move D H pos t i o r w a) : Reader D H pos i r
  | mma {t : S.Thread} {i q n j : Nat} {e : H.E} (x : DerivativeRead D H pos t i q n j e) : Reader D H pos i e

theorem classify (path : Evidence D H pos) (hp : range p) (ni : ¬ H.X.IsInit e)
    (hi : H.X.In e (some 1,sm c p)) :
    ∃ i, Writer D H pos i e ∨ Reader D H pos i e := by
  have one : (I).Lone (some 1,sm c p) := Launches.lone (by simp [sm_eq])
  obtain ⟨t,j,a,m,r,h,site,hr,hs,atI⟩ := Main.Traffic.payload (D:=D) (pos:=pos) (fun _ h => path.emb h) ni hi hp.1
  cases site with
  | load s =>
    obtain ⟨i,q,n,j,read⟩ := operand path.runs h s hr hs atI hi hp
    exact ⟨i,.inr (.mma read)⟩
  | query hw op =>
    have := Main.Traffic.visit hi atI hr (op.area hw hs)
    simp only [sm_eq,Main.Traffic.withinSm,Main.Traffic.AreaQ] at this
    unfold range Main.Traffic.AreaDS at hp
    omega
  | @turn i j a hw ht entry _ =>
    have section_ := SegmentAt.turn entry
    rw [zero_add] at section_
    rcases section_.fits hs with low|access
    · have := Main.Traffic.visit hi atI hr low
      simp only [sm_eq,Main.Traffic.skip] at this
      exact (Nat.not_lt_of_le hp.1 this).elim
    cases access with
    | stat =>
      have := statistic hs hr atI hi
      unfold range Main.Traffic.AreaDS at hp
      omega
    | spill hg hk =>
      exact ⟨_,.inl (.put (posted (pos:=pos) h hw ht hg hk hs hr atI))⟩
    | bulk tx =>
      obtain ⟨o,r,w,b,v⟩ := moved (pos:=pos) path.runs h hw ht tx hs hr
      rcases v.hit hp.1 hr hs atI hi with rfl|rfl
      · exact ⟨_,.inr (.copy v)⟩
      exact ⟨_,.inl (.peer v)⟩

end Lachesis.Backward.Main.Exchange
#print axioms Lachesis.Backward.Main.Exchange.classify
