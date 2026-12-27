import Kernels.DeepSeekRouter.Cluster.Rules
import Kernels.DeepSeekRouter.Buffer

/-! # One 32-bit global store from an array base and word index -/

namespace Lachesis.Router.Cluster
open Front Flow

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i j m c pc : Nat} {b : Regs} {rs : Events}

def writeAt (t : S.Thread) (k : KLaunch) (x : Arr) (idx w : Nat) : Record :=
  writeVec [arrayBytes (S := S) k t x (4*idx) 4] .weak 4 [w]

theorem word_addr (t : S.Thread) (H : History g S A B) (x : Arr) {idx : Nat}
    (hw : x.width g = 4) (hi : idx < x.length A.ℓ) :
    x.addr A.ℓ + 4*idx < 2^64 := by
  have hd := (H.contract.arrays x).2.1
  rw [hw] at hd
  exact (H.array_bytes x t (off := 4*idx) (n := 4) (.inl rfl) (by decide) (by omega)
    (by rw [Arr.bytes,hw]; omega)).2

theorem Segment.array (q : Segment T i j pc m c b rs)
    (H : History g S A B) (ht : t.1.val = 1)
    (x : Arr) (idx w : Nat) {sp : Win} {src addr : Nat}
    (hp : Nat.blt pc 2228 = true)
    (hc : cluster.line pc = (none,.st .weak sp 4 (.disp addr 64 0) [.reg src]))
    (hsp : sp = .generic ∨ sp = .sp .global)
    (hw : x.width g = 4) (hi : idx < x.length A.ℓ)
    (ha : b.lookup addr = some (x.addr A.ℓ + 4*idx)) (hv : b.lookup src = some w) :
    Segment T i (j+1) (pc+1) m c b (rs ++ [(j,writeAt t A.ℓ x idx w)]) := by
  have hd := (H.contract.arrays x).2.1
  rw [hw] at hd
  obtain ⟨mem,lt⟩ := H.array_bytes x t (off := 4*idx) (n := 4) hsp (by decide) (by omega)
    (by rw [Arr.bytes,hw]; omega)
  apply q.put (ns := [w]) (ls := [arrayBytes (S := S) A.ℓ t x (4*idx) 4])
    (v := x.addr A.ℓ + 4*idx) (text H ht) hp hc
  · simp only [opd,ha]
    exact congrArg some (ofInt_add (by omega) lt)
  · simp [vals,opd,hv]
  · rw [List.length_singleton,Env.elems_one,mem]; rfl

end Lachesis.Router.Cluster
