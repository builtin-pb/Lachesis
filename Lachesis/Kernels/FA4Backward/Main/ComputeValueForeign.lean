import Kernels.FA4Backward.Main.ComputeValueInterval
import Kernels.FA4Backward.Main.ComputeValueGaps

/-! # The local ordering premise for carries

Only writes outside the same accumulator stream remain to order
by synchronization. This includes the grant and free, a store of
packed factors, and dQ's reuse of the upper half of S. -/

namespace Lachesis.Backward.Main.Issuer
open Front Setup Product

set_option maxHeartbeats 1600000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {t : S.Thread} {H : History S}
  {pos : Nat → Nat} {d i k j : Nat} {a : Act} {sz : Nat × Nat} {ws : Bool}

def Stream (H : History S) (t : S.Thread) (op : AsyncOp) (f : H.E) : Prop :=
  ∃ n, ∃ p : Product t, ∃ u v, (H.runs t)[n]? = some (p.record u v) ∧
    p.x.issue = op ∧ Work H t n p.x.issue f

def Foreign (D : Setup S) (H : History S) (t : S.Thread) (pos : Nat → Nat) : Prop :=
  ∀ d i k, Adjacent D t d i k →
  ∀ sz ws w e, Work H t (pos (site D t i)) (.mma d sz ws) w →
    Work H t (pos (site D t k)) (.mma d sz ws) e → H.X.Writes w → H.X.Reads e →
  ∀ l, H.X.In w l → H.X.In e l →
  ∀ f, H.X.Writes f → H.X.In f l → ¬H.X.IsInit f →
    ¬Stream H t (.mma d sz ws) f → H.X.Cause f w ∨ H.X.Cause e f

theorem Elected.window (h : Elected D H t pos) (outside : Foreign D H t pos)
    (pair : Adjacent D t d i k) (last : (products D t)[k]? = some a) :
    Product.Window H t (.mma d sz ws) (pos (site D t i)) (pos (site D t k)) := by
  intro w e x y wr rd l hw he f fr hit ni
  by_cases same : Stream H t (.mma d sz ws) f
  · obtain ⟨n,p,u,v,record,shape,step⟩ := same
    obtain ⟨touch,op,_⟩ := step.write h.active record fr hit
    rw [shape] at step
    refine .inr (.inr ⟨n,step,?_,touch,op⟩)
    by_contra! bad
    obtain ⟨j,lo,up,mark⟩ := h.between last bad.1 bad.2 step
    exact pair.gap j lo up mark
  exact (outside d i k pair sz ws w e x y wr rd l hw he f fr hit ni same).imp_right .inl

theorem Elected.feeds (h : Elected D H t pos) (all : S.prog.Executes H.runs H.X)
    (outside : Foreign D H t pos) (hj : j < 2)
    {p q : Product t} (left : (products D t)[i]? = some (.mma p))
    (right : (products D t)[k]? = some (.mma q)) (hp : p.Ready) (hq : q.Ready)
    (clean : q.Clean) (rows : p.x.m = q.x.m) (col : p.x.d = q.x.d)
    (pair : Adjacent D t p.x.d i k) :
    (h.chunk all hj left hp).Feeds (h.chunk all hj right hq) :=
  Product.Issued.feeds (h.recorded all hj left hp) (h.recorded all hj right hq)
    clean rfl rows col (h.ordered pair.lt)
    (h.window (sz:=(p.x.m,p.x.n)) (ws:=p.x.kind == .wsF16) outside pair right)

end Lachesis.Backward.Main.Issuer
#print axioms Lachesis.Backward.Main.Issuer.Elected.feeds
