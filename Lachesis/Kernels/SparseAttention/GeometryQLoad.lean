import Kernels.SparseAttention.GeometryTransfer
import Kernels.SparseAttention.BoxSpan

/-! # Query bytes loaded by TMA

Even for an unwritten head the paired bytes are some BF16 pattern.
For the requested head the written buffer identifies that pattern. -/

namespace Lachesis.SparseAttention.Box
open Front

variable {k : KLaunch} {d : KDecoded} {E : Type} {X : Exec (ids (Thread k) Nat Nat Loc) E}
    {runs : Thread k → List Rec} {t : Thread k} {rd unit : E} {v : Val}
    {off m r s i h e y p target : Nat} {xs : List Tree.Item} {pos : Nat → Nat}
    {fp : List Loc} {rot : Bool}

def rotary (e : Nat) := decide (512 ≤ e)
def stripe (e : Nat) := if e < 512 then e/64 else (e-512)/32

theorem query_address (k : KLaunch) (r c s : Nat) (hh : h < 64) (he : e < 576) (hy : y < 2) :
    let a := Head.q (rotary e)
    let i := stripe e
    i < a.strips ∧ ∃ z : Nat, (a.host k r i)[z]? =
      some (hostAt k (Arr.q.addr k + 2*(576*(64*r+h)+e)+y)) ∧
      (a.bank c s i)[z]? = some (sm c (Layout.kv s h e y)) := by
  dsimp only
  have valid : stripe e < (Head.q (rotary e)).strips ∧ e%(Head.q (rotary e)).width < (Head.q (rotary e)).width ∧
      (Head.q (rotary e)).col (stripe e)+e%(Head.q (rotary e)).width = e := by
    by_cases big : 512 ≤ e
    · simp only [rotary,decide_eq_true big,stripe,ite_eq_right (by omega : ¬e < 512),
        Head.width,Head.strips,Head.col]; omega
    · simp only [rotary,decide_eq_false big,stripe,ite_eq_left (by omega : e < 512),
        Head.width,Head.strips,Head.col]; omega
  let a := Head.q (rotary e)
  obtain ⟨z,A,B⟩ := Head.paired (a := a) (q := (h,e%a.width,y)) k r c s (stripe e)
    (mem_indices.mpr ⟨hh,valid.2.1,hy⟩)
  dsimp only [Head.atGlobal,Head.atShared,a,Head.arr,Head.stride] at A B
  rw [valid.2.2,show Arr.q.addr k + 1152*(64*r+h)+2*e+y =
    Arr.q.addr k + 2*(576*(64*r+h)+e)+y by omega] at A
  rw [valid.2.2] at B
  exact ⟨valid.1,z,A,B⟩

theorem queried (H : Setup k d) (exe : (k.prog d).Executes runs X) (ha : X.Admitted)
    (hh : h < 64) (he : e < 576)
    (hw : h = target → k.Written (Arr.q.addr k + 1152*(64*r+h)) 1152)
    (site : Soft.Site xs off m (Tree.qLoad k t.1 r s (rotary e) (stripe e) p .done))
    (atRun : Tree.Positions (runs t) xs pos)
    (orig : Original X ((Head.q (rotary e)).host k r (stripe e)))
    (read : X.ev rd = .unit unit ⟨fp,.read .weak (.feed .src) v⟩)
    (hit : ∀ y < 2, sm t.1 (Layout.kv s h e y) ∈ fp)
    (order : ∀ y < 2, TransferOrder X rd t (pos off) .bulkMb (sm t.1 (Layout.kv s h e y))) :
    ∃ x < 2^16, (h = target → x = query k d r h e) ∧
      ∀ y < 2, Layout.ByteOf X rd (sm t.1 (Layout.kv s h e y)) x y := by
  obtain ⟨issue,load,copy,_,val,head,loadEv,copyEv,_⟩ := tile_events exe site atRun
  obtain ⟨N,word,bytes⟩ := copied exe ha.wf loadEv copyEv (by
    intro l hl
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hl
    exact ⟨_,rfl⟩) orig
  choose! z atSrc atDst using fun y hy => (query_address k r t.1 s hh he (y := y) hy).2
  let b := fun y => bits N (8*z y) 8
  let x := b 0 + 256*b 1
  have small (y : Nat) : b y < 256 := Nat.mod_lt _ (by decide)
  have lo := small 0
  have hi := small 1
  have halve (y : Nat) (hy : y < 2) : (Val.num N).part 8 (z y) = (Val.num x).part 8 y := by
    change some (b y) = some (x / 2^(8*y) % 2^8)
    unfold x
    rcases (by omega : y = 0 ∨ y = 1) with rfl|rfl <;> congr 1 <;> omega
  refine ⟨x,by unfold x; omega,?_,fun y hy => transfer ha read (hit y hy) head copyEv rfl word
    (atDst y hy) (halve y hy) (order y hy)⟩
  intro yes
  have given (y : Nat) (hy : y < 2) :
      b y = byte k d (Arr.q.addr k + 2*(576*(64*r+h)+e)+y) := by
    have hb := written_byte H (hw yes) (a := Arr.q.addr k + 2*(576*(64*r+h)+e)+y) (by omega)
    exact Option.some.inj (bytes _ _ _ (atSrc y hy) hb.1 hb.2)
  unfold x
  rw [given 0 (by decide),given 1 (by decide)]
  rfl

end Lachesis.SparseAttention.Box
