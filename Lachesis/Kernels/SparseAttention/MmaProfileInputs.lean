import Kernels.SparseAttention.MmaProfileCache
import Kernels.SparseAttention.MmaProfileProducts

/-! # From ordering of the distributed copies to both product operands

A copy, K read or V read needs order only at its own locations.
The issue and destination of every such copy follow from the visit. -/

namespace Lachesis.SparseAttention.Mma
open Front Layout

variable {k : KLaunch} {d : KDecoded} {E : Type} {X : Exec (ids (Thread k) Nat Nat Loc) E}
    {runs : Thread k → List Rec} {t : Thread k} {r p I j g : Nat}
    {w : Profile t (runs t) r p I} {M : Events X w} {A : Providers k runs t.1 r p I}

structure Ordered (M : Events X w) (A : Providers k runs t.1 r p I) : Prop where
  query : ∀ i < 18, ∀ l < 128, ∀ z < 16, ∀ y < 2,
    let e := feature (l/64) (16*i+z)
    Box.TransferOrder X ((M.copies i).event 0) t (w.pos (queryAt (Box.rotary e) (Box.stripe e)))
      .bulkMb (sm t.1 (kv ((I+1)%3) (l%64) e y))
  keys : ∀ j < tiles k r, ∀ i < 18, ∀ l < 128, ∀ z < 16, ∀ y < 2,
    CacheOrder A X ((M.scores j i).event 1) j (l%64) (feature (l/64) (16*i+z)) y
  values : ∀ j < tiles k r, ∀ u < 2, ∀ i < 4, ∀ e < 256, ∀ z < 16, ∀ y < 2,
    CacheOrder A X ((M.values j u i).event 1) j (16*i+z) (256*u+e) y

private theorem head_written (given : Written k r g) {h : Nat} (hh : h < 32) :
    k.Written (Arr.q.addr k + 1152*(64*r+(32*g+h))) 1152 := by
  obtain ⟨a,ha,lo,hi,init⟩ := given.1
  refine ⟨a,ha,by omega,by omega,fun j hj => ?_⟩
  rw [show Arr.q.addr k + 1152*(64*r+(32*g+h))-a.base+j =
    Arr.q.addr k + 1152*(64*r+32*g)-a.base+(1152*h+j) by omega]
  exact init _ (by omega)

set_option maxHeartbeats 1000000
set_option pp.maxSteps 200

theorem Ordered.inputs (ord : Ordered M A) (H : Setup k d)
    (exe : (k.prog d).Executes runs X) (ha : X.Admitted) (ro : ReadOnly X)
    (hr : r < rows k) (given : Written k r g) :
    Inputs M d g := by
  constructor
  · intro i hi h hh l hl z hz
    let e := feature (l/64) (16*i+z)
    have he : e < 576 := feature_lt (by omega) hi hz
    have strip := (Box.query_address k r t.1 ((I+1)%3) (h := l%64) (by omega) he
      (y := 0) (by decide)).1
    have span : Box.stripe e < (if Box.rotary e then 2 else 8) := by
      change Box.stripe e < (Box.Head.q (Box.rotary e)).strips at strip
      cases rot : Box.rotary e <;> rw [rot] at strip <;> exact strip
    have load := w.query (Box.rotary e) span
    have read := (M.cp i hi).read
    have ans := Box.queried (e := e) (h := l%64) (target := 32*g+h) H exe ha
      (by omega) he (fun eq => by rw [eq]; exact head_written given hh)
      load w.placed (ro.query hr strip) read
      (fun y hy => List.mem_of_getElem? (rows16_at (c := t.1)
        (f := fun l z => kv ((I+1)%3) (l%64) (feature (l/64) (16*i+z))) hl hz hy))
      (ord.query i hi l hl z hz)
    obtain ⟨x,hx,known,bytes⟩ := ans
    exact ⟨x,hx,fun eq => (known eq).trans (by rw [eq]),bytes⟩
  · intro j hj i hi l hl z hz
    have he := feature_lt (b := l/64) (by omega) hi hz
    have ans (y : Nat) (hy : y < 2) := (ord.keys j hj i hi l hl z hz y hy).byte H exe ha
      ro given hj (by omega) he hy (M.qk j hj i hi).b
      (List.mem_of_getElem? (rows16_at (c := t.1)
        (f := fun l z => kv ((I+j)%3) (l%64) (feature (l/64) (16*i+z))) hl hz hy))
    exact ⟨(ans 0 (by decide)).1,fun y hy => (ans y hy).2⟩
  · intro j hj u hu i hi e he z hz
    have ans (y : Nat) (hy : y < 2) := (ord.values j hj u hu i hi e he z hz y hy).byte H exe ha
      ro given hj (by omega) (by omega) hy (M.pv j hj u hu i hi).b
      (List.mem_of_getElem? (rows16_at (c := t.1) (f := fun e z => kv ((I+j)%3) (16*i+z) (256*u+e)) he hz hy))
    exact ⟨(ans 0 (by decide)).1,fun y hy => (ans y hy).2⟩

end Lachesis.SparseAttention.Mma
#print axioms Lachesis.SparseAttention.Mma.Ordered.inputs
