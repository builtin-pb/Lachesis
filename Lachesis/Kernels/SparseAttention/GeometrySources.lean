import Kernels.SparseAttention.GeometryTrace
import Kernels.SparseAttention.GeometryContinue
import Kernels.SparseAttention.GeometryScale
import Kernels.SparseAttention.GeometryProbability

/-! # Reading the softmax handoff

Each confirmed store is at its exact trace position. The order arguments
compare that event to the consumer and every competing writer. -/

namespace Lachesis.SparseAttention
open Front Layout

variable {k : KLaunch} {d : KDecoded} {E : Type} {X : Exec (ids (Thread k) Nat Nat Loc) E}
    {runs : Thread k → List Rec} {t : Thread k} {off m i j u e a l old : Nat}
    {xs : List Tree.Item} {pos x p : Nat → Nat} {moves : Bool} {rd : E}

theorem Soft.Handoff.pair (h : Soft.Handoff t i j a moves p m xs)
    (exe : (k.prog d).Executes runs X) (atRun : Tree.Positions (runs t) xs pos)
    (bank : wp t/2 = l/32)
    (order : ∀ wr, X.ev wr = .own t (t,pos (Soft.oldPV j+1+(l%32)/8)) 0
      (.acc ⟨smBytesAt t.1 (Soft.prob t ((l%32)/8)+((l%32)%8/2)*4) 4,
        .write .weak (p ((l%32)/2)%2^32)⟩) → X.Cause wr rd ∧ Between X wr rd) :
    Published X rd t.1 (t.2.val%64) l p := by
  obtain ⟨wr,ev⟩ := Soft.published (e := l%32) (p := p) (t := t) exe (by omega)
    (h.publish ((l%32)/8) (by omega)) atRun
  exact ⟨t,_,wr,rfl,rfl,bank,ev,order wr ev⟩

theorem Scale.Strip.input (h : Scale.Strip t a u m off xs x p)
    (exe : (k.prog d).Executes runs X) (ha : X.Admitted)
    (owner : e/128%2 = t.2.val/64) (strip : (128*(e/256)+e%128)/32 = u)
    (supply : ∀ y, xs[off]? = some y →
      Feed X runs t y (e%32) (.cell t.1 t.2 (128*(e/256)+e%128))
        (Layout.dst t.1 (128*(e/256)) 256) (256*(t.2.val%64)+e%256) old) :
    x (e%32) = old := by
  obtain ⟨y,hy,obs,eq⟩ := h.read
  rw [eq]
  exact Scale.origin exe ha obs owner strip (supply y hy)

theorem Scale.Strip.seed (h : Scale.Strip t a u m off xs x p)
    (exe : (k.prog d).Executes runs X) (atRun : Tree.Positions (runs t) xs pos)
    (strip : (128*(e/256)+e%128)/32 = u)
    (order : ∀ wr issue, X.ev issue = .own t (t,pos (off+3)) 0 (.issue .tcSt) →
      X.ev wr = .unit issue ⟨[.cell t.1 t.2 (128*(e/256)+e%128)],.write .weak (Scale.word p (e%32))⟩ →
      X.Cause wr rd ∧ Between X wr rd) :
    let l := Loc.cell t.1 t.2 (128*(e/256)+e%128)
    Supplied X rd l [l] 0 (Scale.word p (e%32)) := by
  obtain ⟨wr,issue,ev,write⟩ := Scale.written exe h.store atRun strip
  obtain ⟨cause,last⟩ := order wr issue ev write
  refine ⟨wr,issue,_,write,?_,cause,?_⟩
  · simp only [bits,Scale.word,Nat.mul_zero,pow_zero,Nat.div_one,Nat.mod_mod]
  · intro y hw hit hn ne
    exact last y hw hn ⟨_,hit,by rw [Exec.In,Exec.fp,write]; exact .head _⟩ ne

end Lachesis.SparseAttention
