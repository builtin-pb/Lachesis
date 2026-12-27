import Kernels.GatedDelta.Meet

/-! # Data-dependent shuffles

A numerical source need not be known before the exchange. The meeting
records the offered register and the continuation consumes exactly the
selected lane's reply. In a prefix sum a lane below the shift reads its
own value and clears the success predicate.
-/

namespace Lachesis.GatedDelta
open Front Flow

variable {k : KLaunch} {d : KDecoded}

def Tree.exchange (t : Thread k) (pc arg : Nat) (j : Fin 32) : Action :=
  meeting t pc arg false (fun _ => true) (fun _ _ => []) (fun u _ => (u.ins j).isSome)
    (fun _ _ => True)

def upLane (t : Thread k) (delta : Nat) : Fin 32 :=
  ⟨if delta ≤ ln t then ln t - delta else ln t, by
    have : ln t < 32 := Nat.mod_lt _ (by decide)
    split <;> omega⟩

theorem up_source (t : Thread k) {delta : Nat} (h : delta < 32) :
    shflSrc .up (ln t) delta 0 = ((upLane t delta).val,decide (delta ≤ ln t)) := by
  simp only [shflSrc,upLane,Nat.mod_eq_of_lt h]
  by_cases hd : delta ≤ ln t <;> simp [hd]

namespace Walk
variable {t : Thread k} {pc m n : Nat} {b : Regs} {next : Told → Pick → Tree}

theorem exchange (h : Setup k d) {x p v j sh bound : Nat} {good : Bool}
    {a : Src Nat} {md : ShflMode}
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none,.shfl md x p a (.imm sh) (.imm bound) (.imm full)))
    (ha : opd 0 b a = some v) (src : shflSrc md (ln t) sh bound = (j,good))
    (cont : ∀ (u : Told) pick (o : Offer), u.ins (Fin.ofNat 32 j) = some o →
      Walk (env k d t) n (pc+1) (m+1) ((p,if good then 1 else 0)::(x,o.arg)::b) (next u pick)) :
    Walk (env k d t) (n+1) pc m b
      (.ask (Tree.exchange t pc (v % 2^32) (Fin.ofNat 32 j)) next) := by
  refine meet h (after := fun s u _ => (u.ins (Fin.ofNat 32 j)).map fun o =>
    (s.set x o.arg).set p (if good then 1 else 0)) hp hc rfl ?_
      (fun _ _ _ => Option.isSome_map) ?_
  · intro s hs u pick
    simp only [Instr.step,hs.kn.opd (h.ofText t) ha,
      show s.val (env k d t) (.imm sh) = some sh from rfl,
      show s.val (env k d t) (.imm bound) = some bound from rfl,
      show (env k d t).lane.val = ln t from rfl,src,Option.bind_eq_bind,Option.bind_some]
    rfl
  · intro s u pick z hs step _
    obtain ⟨o,ho,rfl⟩ := Option.map_eq_some_iff.mp step
    exact ⟨_,(hs.set x o.arg).set p _,cont u pick o ho⟩

theorem up (h : Setup k d) {x p v delta : Nat} {a : Src Nat}
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none,.shfl .up x p a (.imm delta) (.imm 0) (.imm full)))
    (ha : opd 0 b a = some v) (hd : delta < 32)
    (cont : ∀ (u : Told) pick (o : Offer), u.ins (upLane t delta) = some o →
      Walk (env k d t) n (pc+1) (m+1) ((p,if delta ≤ ln t then 1 else 0)::(x,o.arg)::b)
        (next u pick)) :
    Walk (env k d t) (n+1) pc m b
      (.ask (Tree.exchange t pc (v % 2^32) (upLane t delta)) next) := by
  have eq : Fin.ofNat 32 (upLane t delta).val = upLane t delta :=
    Fin.ext (Nat.mod_eq_of_lt (upLane t delta).isLt)
  have run := exchange h (m := m) (n := n) hp hc ha (up_source t hd) (next := next)
  rw [eq] at run
  apply run
  simpa only [decide_eq_true_eq] using cont

end Walk
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Walk.up
