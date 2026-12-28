import Kernels.FA4SplitContext.CombineWriter
import Kernels.FA4SplitContext.CombineWait

/-! # The event at the destination of a plain asynchronous copy -/

namespace Lachesis.FA4SplitContext.Combine
open Front Exec
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j k u : Nat} {src dst : List Location} {v : Val}

theorem single_own {e w : H.E} {x y z} {us}
    (hr : (H.runs t)[i]? = some ⟨[[x]],us⟩)
    (first : H.X.ev e = .own t (t,i) k y)
    (second : H.X.ev w = .own t (t,i) j z) : e = w := by
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  have one {w h s} (ev : H.X.ev w = .own t (t,i) h s) : name w = .own t i 0 0 := by
    obtain ⟨q,b,eq,tag,ho⟩ := Prog.own_name hn ev
    obtain rfl : i = q := (Prod.mk.inj eq).2
    cases h <;> cases b <;> simp [ownAt,hr] at ho
    exact tag
  exact inj ((one first).trans (one second).symm)

structure Filled (H : History c S p f a) (t : S.Thread) (i : Nat)
    (src dst : List Location) (v : Val) (e y w : H.E) : Prop where
  issue : H.X.ev e = .own t (t,i) 0 (.issue .cpAsync)
  read : H.X.ev y = .unit e ⟨src,.read .weak (.feed .src) v⟩
  write : H.X.ev w = .unit e ⟨dst,.copy y⟩
  covers : ∀ q b, H.X.ev q = .unit e b → q = y ∨ q = w

theorem filled (U : H.Units) (hr : (H.runs t)[i]? = some (copiedBytes src dst v))
    (vis : H.Visible t i (copiedBytes src dst v)) :
    ∃ e y w, Filled H t i src dst v e y w := by
  obtain ⟨e,issue⟩ := vis (k:=0) (j:=0) rfl
  obtain ⟨ix,h,all⟩ := U hr issue
  have read : H.X.ev (ix 0) = .unit e ⟨src,.read .weak (.feed .src) v⟩ :=
    h 0 ⟨src,.read .weak (.feed .src) v⟩ rfl
  have write : H.X.ev (ix 1) = .unit e ⟨dst,.copy (ix 0)⟩ := h 1 ⟨dst,.copy 0⟩ rfl
  refine ⟨e,ix 0,ix 1,issue,read,write,?_⟩
  intro q b he
  obtain ⟨n,lt,rfl⟩ := all q b he
  change n < 2 at lt
  interval_cases n <;> simp

namespace Filled
variable {e y w : H.E} (D : Filled H t i src dst v e y w)
include D

theorem unique {q : H.E} {x l}
    (hr : (H.runs t)[i]? = some (copiedBytes src dst v))
    (W : Shared.Writer H q x l t i (copiedBytes src dst v)) (wr : H.X.Writes q) : q = w := by
  obtain ⟨_,e',x',a,ev,he⟩ := W.copy rfl
  obtain rfl := single_own hr D.issue he
  rcases D.covers _ _ ev with rfl|eq
  · simp [Exec.Writes,acc?,D.read,Op.writes] at wr
  exact eq

theorem writes : H.X.Writes w := by rw [Writes,acc?,D.write]; rfl

theorem not_init : ¬H.X.IsInit w := by simp [IsInit,D.write]

theorem value : H.X.wv w = v := by
  rw [wv,acc?,D.write]
  change H.X.rv y = v
  rw [rv,acc?,D.read]; rfl

theorem async : H.X.asyncOp e = some .cpAsync := by simp [asyncOp,D.issue]

theorem footprint {t' : S.Thread} {off n} (hd : dst = localBytes t' off n) :
    H.X.fp w = dst := by
  rw [fp_unit D.write,hd]
  simp only [localBytes,List.map_map]
  exact List.map_congr_left fun _ _ => rfl

end Filled
end Lachesis.FA4SplitContext.Combine
