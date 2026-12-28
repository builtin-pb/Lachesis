import Kernels.FA4SplitContext.MapPrior
import Kernels.FA4SplitContext.MapPublish
import Kernels.FA4SplitContext.Units

/-! # Release and acquire carry the final field update to the copy engine -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {b x i j k n h q m : Nat}
  {z : State} {w r e : H.E} {l : Location}
  {P : Combine.Path H t (active c p f t b) z 89547}

theorem fence_prior (pos : Combine.Point P k q) {y}
    (ev : H.X.ev e = .own t (t,k) 0 y) {pc : Nat} {fence : Fence}
    (prior : h < q) (at_ : (active c p f t b)[h]? = some (fenceAt pc fence)) :
    ∃ w, H.X.ev w = .own t (t,P.along.pos h) 0 (.fence fence) ∧
      Combine.Point P (P.along.pos h) h := by
  obtain ⟨lt,_,hr,rfl,_⟩ := pos.prior prior at_
  obtain ⟨w,hw⟩ := H.earlier ev (j:=0) (n:=0) (z:=.fence fence) (.inl lt)
    (by rw [ownAt,hr];rfl)
  exact ⟨w,hw,.inl ⟨by unfold Combine.Point at pos;omega,rfl⟩⟩

def Acquired (c : FA4SplitContext.Call) (p f : Launched) (t : S.Thread) (b j q : Nat) :=
  ∃ a, j+11 < a ∧ a < q ∧ (active c p f t b)[a]? =
    some (fenceAt 1177 (.tmapAcquire (c.base .maps + 128*t.2.1.val)))

theorem last_edit (bands : Bands c p f t b i j) (pos : Combine.Point P k q)
    (acq : Acquired c p f t b j q)
    (ev : H.X.ev e = .own t (t,k) 0 (.issue .bulkMb)) {v}
    (rd : H.X.ev r = .unit e ⟨workspace c p.ℓ t.2.1.val 0 128,
      .read .weak (.feed (.map (c.base .maps+128*t.2.1.val))) v⟩) :
    ∃ w, EditAt P j 9 w ∧ w ≠ r ∧ H.X.Cause w r := by
  obtain ⟨g,lt,earlier,acquire⟩ := acq
  obtain ⟨a,ha,pa⟩ := fence_prior pos ev earlier acquire
  obtain ⟨d,hd,pd⟩ := fence_prior pos ev (lt.trans earlier) bands.publish
  obtain ⟨w,nine⟩ := edit_prior (n:=9) bands pos ev (by decide) (by omega)
  obtain ⟨_,_,_,pw,hw,_⟩ := id nine
  refine ⟨w,nine,edit_before (by rw [proxy,hw];rfl) hd ha ev rfl rd ?_
    ((pd.order pa).mpr lt) ((pa.order pos).mpr earlier) ?_⟩
  · rw [address,hw,address,rd]; rfl
  exact ordinary hw hd ((pw.order pd).mpr (by omega)) (by rw [tcgen05,hw];rfl)
    (by rw [tcgen05,hd])

theorem edited (L : Lane H t b) (ok : Combine.Checked P (active c p f t b).length)
    (bands : Bands c p f t b i j) (pos : Combine.Point P k q)
    (acq : Acquired c p f t b j q)
    (ev : H.X.ev e = .own t (t,k) 0 (.issue .bulkMb)) {v}
    (rd : H.X.ev r = .unit e ⟨workspace c p.ℓ t.2.1.val 0 128,
      .read .weak (.feed (.map (c.base .maps+128*t.2.1.val))) v⟩) :
    ∃ bits < 2^1024, v = .num bits ∧ f.ℓ.mapOf bits = some (c.view .v (c.k (b+1))) := by
  obtain ⟨w,here,prior⟩ := last_edit bands pos acq ev rd
  have early := EditAt.chain L ok bands (by decide) here
  have final := EditAt.latest L ok bands here prior (fun _ _ _ _ lt _ => Nat.le_of_lt_succ lt)
  have all := EditAt.step bands (by decide) here early final
  have fp : H.X.fp r = slot c p.ℓ t.2.1.val 0 128 := by
    rw [fp_unit rd]; exact on_slot H L.small (by decide)
  have read := chain_read L.small all (by rw [Exec.Reads,acc?,rd];rfl) fp
  rw [show H.X.rv r = v by rw [rv,acc?,rd]; rfl] at read
  exact read

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.edited
