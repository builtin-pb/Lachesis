import Kernels.SparseAttention.SafetyInputsResident
import Kernels.SparseAttention.SafetyInputsRope
import Kernels.SparseAttention.SafetyInputsBoxes

/-! # Last-writer order for the selected input transfers -/

namespace Lachesis.SparseAttention.Memory.Input
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i j r p I b m n z c g : Nat} {e x : H.E} {S : Cursor} {op : AsyncOp}
open Layout

variable {a : Fin k.nctas} {l u y : Nat} {ls : List Loc} {v : Val}
    (ranked : ∀ c z, z < 204800 → Mma.Ranked H.X (sm c z))
    (uses : ∀ c z hz e b, (ranked c z hz).uses e b ↔ Use H c z e b)
include uses

private theorem ordered (hz : z < 204800)
    (read : H.X.ev e = .unit x ⟨ls,.read .weak (.feed .src) v⟩)
    (rd : Use H c z e j)
    (source : ∀ w f, H.X.ev w = .own t (t,n) 0 (.issue op) → H.X.issueOf f = some w →
      H.X.Writes f → H.X.In f (sm c z) → Use H c z f i)
    (before : i < j)
    (clear : ∀ f b, Use H c z f b → H.X.Writes f → i < b → b < j → False) :
    Box.TransferOrder H.X e t n op (sm c z) := by
  intro w f head iss wr hit
  have first := (uses c z hz _ _).mpr (source w f head iss wr hit)
  have last := (uses c z hz _ _).mpr rd
  refine (ranked c z hz).transfer first last before wr ?_ ?_ ?_
  · simp [Exec.Writes,Exec.acc?,read,Op.writes]
  · rw [Exec.operand?,Exec.acc?,read]
    rfl
  · exact fun y b use => clear y b ((uses c z hz y b).mp use)

variable (clock : Bank.Clock H) (exe : (k.prog d).Executes H.runs H.X)
include clock exe

theorem queried (w : Mma.Profile t (H.runs t) r p I)
    (vis : Visit k t.1 0 0 (tasks k H.runs t.1) r p I)
    (st : Tree.Stamped (H.AtTick t) w.items w.pos) (hw : Issuer t)
    (hl : l < 64) (hu : u < 576) (hy : y < 2)
    (read : H.X.ev e = .unit x ⟨ls,.read .weak (.feed .src) v⟩)
    (rd : Use H t.1 (kv ((I+1)%3) l u y) e (8*I+1)) :
    Box.TransferOrder H.X e t (w.pos (Mma.queryAt (Box.rotary u) (Box.stripe u)))
      .bulkMb (sm t.1 (kv ((I+1)%3) l u y)) := by
  have hz := low (s := (I+1)%3) (by omega) hl hu hy
  have strip := (Box.query_address k r t.1 ((I+1)%3) hl hu hy).1
  refine ordered ranked uses (i := 8*I) hz read rd ?_ (by omega) ?_
  · intro _ _ head iss _ hit
    exact qfill clock exe w vis st hw strip hz head iss hit
  · intros;omega

theorem cached (A : Mma.Providers k H.runs a r p I)
    (vis : Visit k a 0 0 (tasks k H.runs a) r p I)
    (st : A.Stamped H.AtTick) (hj : j < tiles k r)
    (hl : l < 64) (hu : u < 576) (hy : y < 2)
    (read : H.X.ev e = .unit x ⟨ls,.read .weak (.feed .src) v⟩)
    (rd : Use H a (kv ((I+j)%3) l u y) e (8*(I+j)+3)) :
    Mma.CacheOrder A H.X e j l u y := by
  have hz := low (s := (I+j)%3) (by omega) hl hu hy
  dsimp only [Mma.CacheOrder]
  by_cases main : u < 512
  · rw [ite_eq_left main]
    obtain ⟨le,_,active,_⟩ := Box.last_fill k r j l
    refine ordered ranked uses (i := 8*(I+resident k r j l)+2) hz read rd ?_
      (by omega) (fun _ _ => retained vis hj hl main hy)
    intro _ _ head iss _ hit
    let q := l/4%4
    have group := A.idG q (by unfold q;omega)
    exact gfill clock exe (A.gather q) (by rw [A.blockG]; exact vis)
      (st.gather q) (show resident k r j l < tiles k r by omega)
      (by omega : l/16 < 4) (by omega : u/64 < 8) (by rw [group];exact active)
      hz (by rw [congrArg (fun a => Gather.atCopy k r a (resident k r j l) (l/16) (u/64)) group];exact head) iss hit
  · rw [ite_eq_right main]
    let lane := 8*(l%8)+(u-512)/8
    refine ordered ranked uses (i := 8*(I+j)+2) hz read rd ?_ (by omega) ?_
    · intro _ _ head iss _ hit
      exact rfill (A.rotary lane) (st.rotary lane) hj clock exe
        (by rw [A.blockR]; exact vis) (by omega : l/8 < 8) hz head iss hit
    · intros;omega

end Lachesis.SparseAttention.Memory.Input
#print axioms Lachesis.SparseAttention.Memory.Input.cached
