import Kernels.FA4SplitContext.FNumeric

/-! # From ordinary sources to bounded returned words -/
namespace Lachesis.FA4SplitContext
open Front Exec
open Dispatch (Location)
namespace Numeric
variable {c : Call} {S : Launches} {p f a : Launched} {H : History c S p f a}

def Cells (H : History c S p f a) : Prop :=
  ∀ ⦃x row col y w v⦄, H.X.ev y = .unit w
    ⟨[(some 1,Loc.cell x row col)],.read .weak (.feed .tmem) v⟩ →
    AgreedLoad H w → ∀ ⦃e l⦄, H.X.rf e l y → (H.X.wv e).obj = false

def Shared (H : History c S p f a) : Prop :=
  ∀ ⦃t : S.Thread⦄ ⦃q k off n r v⦄, t.1.val=1 → 316 ≤ off →
    H.X.ev r = .own t q k (.acc ⟨Tile.shared t.2.1.val off n,.read .weak .ret v⟩) →
    ∀ ⦃e l⦄, H.X.rf e l r → (H.X.wv e).obj = false

theorem bounded {r : H.E} {n : Nat} (read : H.X.Reads r)
    (sources : ∀ ⦃e l⦄, H.X.rf e l r → (H.X.wv e).obj = false)
    (len : ((H.X.fp r).map fun l => (H.X.space l).bits).sum = n) :
    ∃ x < 2^n, H.X.rv r = .num x := by
  obtain ⟨obj,e,l,rf,eq⟩|⟨⟨x,eq,lt⟩,_⟩ := H.ok.wf.rv_wf r read
  · rw [eq,sources rf] at obj
    contradiction
  exact ⟨x,len ▸ lt,eq⟩

theorem words (B : Shared H) (C : Cells H) : Numeric H where
  shared ht lo ev := by
    rename_i t q k off n r v
    have len : ((H.X.fp r).map fun l => (H.X.space l).bits).sum = 8*n := by
      rw [W15.shared_fp ev]
      have eq : (Tile.shared t.2.1.val off n).map (fun l => (H.X.space l).bits) =
          (Tile.shared t.2.1.val off n).map (fun _ => 8) :=
        List.map_congr_left (W15.shared_bits H)
      rw [eq]
      rw [List.map_const',List.sum_replicate_nat]
      simp [Tile.shared,Nat.mul_comm]
    have got := bounded (by rw [Reads,acc?,ev]; rfl) (B ht lo ev) len
    rw [rv,acc?,ev] at got
    exact got
  cell ev load := by
    rename_i x row col y w v
    have len : ((H.X.fp y).map fun l => (H.X.space l).bits).sum = 32 := by
      rw [fp_unit ev]
      change (H.X.space (some 1,Loc.cell x row col)).bits + 0 = 32
      simp only [H.graph.space,Launches.prog,Option.bind_some,H.launches]
      rfl
    have got := bounded (by rw [Reads,acc?,ev]; rfl) (C ev load) len
    rw [rv,acc?,ev] at got
    exact got

end Numeric
end Lachesis.FA4SplitContext
#print axioms Lachesis.FA4SplitContext.Numeric.words
