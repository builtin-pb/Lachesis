import Kernels.SparseAttention.GeometryTransfer
import Kernels.SparseAttention.RotaryCover

/-! # Rotary bytes from the current tile
The cp.async instruction writes sixteen bytes. A zero-count copy
has no global read and writes the same sixteen shared bytes. -/

namespace Lachesis.SparseAttention.Rotary
open Front Box

variable {k : KLaunch} {d : KDecoded} {E : Type} {X : Exec (ids (Thread k) Nat Nat Loc) E}
    {runs : Thread k → List Rec} {th : Thread k} {rd unit : E} {v : Val}
    {off m r t s j e y : Nat} {xs : List Tree.Item} {pos : Nat → Nat} {fp : List Loc}

def input (k : KLaunch) (a l : Nat) :=
  (List.range 16).map fun j => hostAt k (source k a l + j)

theorem supplied (H : Setup k d) (exe : (k.prog d).Executes runs X) (ha : X.Admitted)
    (hj : j < 64) (he : 512 ≤ e) (he' : e < 576) (hy : y < 2)
    (hw : slot k r (64*t+j) < pool k → k.Written (Arr.kv.addr k + 1152*slot k r (64*t+j)) 1152)
    (site : Soft.Site xs off m (Tree.rotaryCopy k th.1 (8*(j%8)+(e-512)/8) (j/8) (slot k r (64*t+j)) .done))
    (atRun : Tree.Positions (runs th) xs pos)
    (orig : slot k r (64*t+j) < pool k → Original X (input k (slot k r (64*t+j)) (8*(j%8)+(e-512)/8)))
    (read : X.ev rd = .unit unit ⟨fp,.read .weak (.feed .src) v⟩)
    (hit : sm th.1 (Layout.kv s j e y) ∈ fp)
    (order : TransferOrder X rd th (pos off) .cpAsync (sm th.1 (Layout.kv s j e y))) :
    cache k d (slot k r (64*t+j)) e < 2^16 ∧
      Layout.ByteOf X rd (sm th.1 (Layout.kv s j e y)) (cache k d (slot k r (64*t+j)) e) y := by
  let l := 8*(j%8)+(e-512)/8
  let a := slot k r (64*t+j)
  let g := j/8
  obtain ⟨x,_,hr,obs,_⟩ := site.record atRun
  have eq := obs.effect
  dsimp only at eq
  rw [eq] at hr
  obtain ⟨_,_,hz,_,whereAt,sourceAt⟩ := cover k r t s hj he he' hy
  obtain ⟨atSrc,atDst⟩ := paired k th.1 (slot k r (64*t+j)) (8*(j%8)+(e-512)/8) (j/8) hz
  rw [whereAt] at atDst
  rw [sourceAt] at atSrc
  unfold cache
  split
  · rename_i alive
    rw [ite_eq_left alive] at hr
    obtain ⟨issue,ix,head,_,ev,_⟩ := exe.unit_events hr
    have load : X.ev (ix 0) = .unit issue ⟨input k a l,.read .weak (.feed .src) (x.told.unit 0 0)⟩ :=
      ev 0 ⟨input k a l,.read .weak (.feed .src) (x.told.unit 0 0)⟩ rfl
    have write : X.ev (ix 1) = .unit issue ⟨smBytesAt th.1 (offset l g) 16,.copy (ix 0)⟩ :=
      ev 1 ⟨smBytesAt th.1 (offset l g) 16,.copy 0⟩ rfl
    obtain ⟨N,word,bytes⟩ := copied exe ha.wf load write (by
      intro p hp
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
      exact ⟨_,rfl⟩) (orig alive)
    have w := hw alive
    have h := written_half H w (a := Arr.kv.addr k + 2*(576*slot k r (64*t+j)+e)) (by omega)
    have b := written_byte H w (a := Arr.kv.addr k + 2*(576*slot k r (64*t+j)+e)+y) (by omega)
    exact ⟨h.1,transfer ha read hit head write rfl word atDst
      ((bytes _ _ _ atSrc b.1 b.2).trans (h.2 y hy).symm) order⟩
  · rename_i bad
    rw [ite_eq_right bad] at hr
    obtain ⟨issue,ix,head,_,ev,_⟩ := exe.unit_events hr
    have write : X.ev (ix 0) = .unit issue ⟨smBytesAt th.1 (offset l g) 16,.write .weak 0⟩ :=
      ev 0 ⟨smBytesAt th.1 (offset l g) 16,.write .weak 0⟩ rfl
    exact ⟨by decide,transfer ha read hit head write rfl (N := 0) (by rw [Exec.wv,Exec.acc?,write]) atDst
      (by simp [Val.part,bits]) order⟩

end Lachesis.SparseAttention.Rotary
