import Kernels.DeepSeekRouter.Cluster.PadBounds
import Kernels.DeepSeekRouter.Cluster.Token

/-! # Scalar and vector padding stores at a known cursor -/

namespace Lachesis.Router.Cluster
open Front Flow

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i j m c pc : Nat} {b : Regs} {rs : Events}

def cursor (k : KLaunch) (p : Nat) := Arr.tokenAt.addr k + 4*p

theorem cursor_lt (H : History g S A B) (t : S.Thread) {p : Nat}
    (hp : p ≤ capacity A.ℓ * tile A.ℓ) : cursor A.ℓ p < 2^64 :=
  word_addr t H .tokenAt rfl (Nat.lt_succ_of_le hp)

theorem pad_one (H : History g S A B) (t : S.Thread) {p : Nat}
    (hp : p < capacity A.ℓ * tile A.ℓ) :
    (S.prog.env t).elems (.sp .global) 4 1 (cursor A.ℓ p) = some [arrayBytes (S := S) A.ℓ t .tokenAt (4*p) 4] := by
  have hd : 4 ∣ Arr.tokenAt.addr A.ℓ := (H.contract.arrays .tokenAt).2.1
  obtain ⟨mem,_⟩ := H.array_bytes .tokenAt t (off := 4*p) (n := 4) (.inr rfl)
    (by decide) (by omega) (by change 4*p+4 ≤ 4*(capacity A.ℓ * tile A.ℓ + 1); omega)
  rw [cursor,Env.elems_one,mem]
  rfl

theorem pad_four (H : History g S A B) (t : S.Thread) {p : Nat}
    (hp : p+4 ≤ capacity A.ℓ * tile A.ℓ) (ha : cursor A.ℓ p % 16 = 0) :
    (S.prog.env t).elems (.sp .global) 4 4 (cursor A.ℓ p) =
      some ((List.range 4).map fun l => arrayBytes (S := S) A.ℓ t .tokenAt (4*(p+l)) 4) := by
  obtain ⟨mem,_⟩ := H.array_bytes .tokenAt t (off := 4*p) (n := 4*4) (.inr rfl)
    (by decide) ha (by change 4*p+4*4 ≤ 4*(capacity A.ℓ * tile A.ℓ + 1); omega)
  unfold arrayBytes at mem
  rw [cursor,elems_of_bytes mem]
  apply congrArg some
  apply List.map_congr_left
  intro l _
  unfold arrayBytes
  apply List.map_congr_left
  intro u _
  rw [show 4*p+(l*4+u) = 4*(p+l)+u by omega]

theorem Segment.padOne {addr val : Nat}
    (q : Segment T i j pc m c b rs) (H : History g S A B) (ht : t.1.val = 1)
    (p o : Nat) (hp : Nat.blt pc 2228 = true)
    (hc : cluster.line pc = (none,.st .weak (.sp .global) 4 (.disp addr 64 (↑(4*o))) [.reg val]))
    (ha : b.lookup addr = some (cursor A.ℓ p)) (hv : b.lookup val = some 0xffffffff)
    (bound : p+o < capacity A.ℓ * tile A.ℓ) :
    Segment T i (j+1) (pc+1) m c b (rs ++ [(j,pad t A.ℓ (p+o) 1)]) := by
  have mem := pad_one H t bound
  have lt := cursor_lt H t bound.le
  have hv' : opd (window t) b (.disp addr 64 (↑(4*o))) = some (cursor A.ℓ (p+o)) := by
    simp only [opd,ha]
    exact congrArg some (ofInt_add (by unfold cursor; omega) lt)
  exact q.put (ns := [0xffffffff]) (text H ht) hp hc hv' (by simp [vals,opd,hv]) mem

theorem Segment.padFour {addr val : Nat}
    (q : Segment T i j pc m c b rs) (H : History g S A B) (ht : t.1.val = 1)
    (p : Nat) (hp : Nat.blt pc 2228 = true)
    (hc : cluster.line pc = (none,.st .weak (.sp .global) 4 (.disp addr 64 0)
      [.reg val,.reg val,.reg val,.reg val]))
    (ha : b.lookup addr = some (cursor A.ℓ p)) (hv : b.lookup val = some 0xffffffff)
    (bound : p+4 ≤ capacity A.ℓ * tile A.ℓ) (aligned : cursor A.ℓ p % 16 = 0) :
    Segment T i (j+1) (pc+1) m c b (rs ++ [(j,pad t A.ℓ p 4)]) := by
  have mem := pad_four H t bound aligned
  have lt := cursor_lt H t (p := p) (by omega)
  have hv' : opd (window t) b (.disp addr 64 0) = some (cursor A.ℓ p) := by
    simp only [opd,ha]
    exact congrArg some (ofInt_add (by omega) lt)
  exact q.put (ns := [0xffffffff,0xffffffff,0xffffffff,0xffffffff])
    (text H ht) hp hc hv' (by simp [vals,opd,hv]) mem

end Lachesis.Router.Cluster
