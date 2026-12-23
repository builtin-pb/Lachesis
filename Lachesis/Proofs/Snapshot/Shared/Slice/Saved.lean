import Proofs.Snapshot.Shared.Slice.Predict

/-!
# Loop-invariant tuples from a dominating slice

Prove the result once on the slice. A checked entrance and frame lift
the whole tuple to every visit in a region, including a visit at which
the thread stops.
-/
namespace Lachesis.Slice.Fragment
open Project Flow
variable {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)}
    {x : Trace e rs} {a z c i j : Nat} {b : Fragment} {ρ cap : Valuation}
    {vs ws : Values}

theorem saved (start : x.st 0 = e.start) (initial : e.entry = 0)
    (fix : Fixed e cap ρ) (cfg : Layout e cap) (cert : b.check cap e.code)
    (lo : b.first = a) (hi : b.last = z+1)
    (empty : b.supplied = []) (az : a < z)
    (entered : Interval.check ⟨a+1,z,[]⟩ e.code)
    (once : Interval.check ⟨0,z,[]⟩ e.code)
    (stay : intact a (z+1) [] e.code)
    (keep : Interval.check ⟨z+1,c,ws.map Prod.fst⟩ e.code)
    (inputs : b.regs b.first ρ = vs) (result : b.regs b.last ρ = ws)
    (live : j ≤ rs.length) (low : z < (x.st j).pc) (high : (x.st j).pc ≤ c)
    (seed : ∀ k < j, (x.st k).pc = a → Has (x.st k) vs) :
    Has (x.st j) ws := by
  have base : (x.st 0).pc = 0 := by rw [start]; exact initial
  obtain ⟨k,before,atZ,after,frame⟩ := Interval.source x keep base live low high
  have le : k+1 ≤ rs.length := before.trans_le live
  obtain ⟨u,lt,atA,_⟩ := Interval.source x entered base (Nat.le_of_succ_le le)
    (az.trans_eq atZ.symm) atZ.le
  obtain ⟨w,block,_⟩ := x.cross (i:=u) stay (fun _ => ⟨atA.ge,atA.le.trans (by omega)⟩)
  have same : w = k+1 := by
    rcases lt_trichotomy w (k+1) with h|eq|h
    · have done : z < (x.st w).pc := by rw [block.endAt (h.le.trans le)]; omega
      exact ((x.past_head once done (Nat.le_of_lt_succ h) (by omega)).ne atZ.symm).elim
    · exact eq
    exact ((block.inside (by omega) h le).2.not_ge after.1).elim
  subst w
  have entry : x.reach u b.first vs :=
    fun _ => ⟨atA.trans lo.symm,seed u (lt.trans before) atA⟩
  have im := project start fix cfg cert (beginAt entry inputs)
    (show x.Passage u (k+1) b.first b.last from by rwa [lo,hi])
    (by simp [Supplied,empty])
  exact ((im.finish result le).2).transport frame

end Lachesis.Slice.Fragment
