import Kernels.AllReduce.Meet.Cases
import Kernels.AllReduce.SharedCells

/-! # The norm's array of 28 subtotals

Only lane zero of each warp writes the warp's subtotal. After the CTA
wait every warp reads the words on lanes 0 through 27.
-/

namespace Lachesis.AllReduce
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread} {k : Nat}

theorem Norm.subtotal_ok {v : Nat} (h : Record.Has (subtotal (S:=S) t v) k .fail) : False := by
  have bad := h.singleton.2
  contradiction

theorem Norm.fetched_ok {v : VectorRead} (h : Record.Has (fetched (S:=S) t v) k .fail) : False := by
  have bad := h.singleton.2
  contradiction

namespace Norm.Plan

variable {Q : H.Prefix t} {j r n x u : Nat} (A : Plan Q j r n x u)

theorem store_record (hl : t.2.2.val%32 = 0) :
    Q.recd (A.saveAt+61+15+5) = subtotal (S:=S) t (A.W 294) := by
  apply (A.front.path.record _).2.2
  simp only [List.mem_append]
  exact .inl (.inr (by simp [warp,sharing,hl]))

theorem fetch_record (hl : t.2.2.val%32 < 28) :
    Q.recd (atSync t.2.2.val (A.saveAt+61+15)+8) = fetched (S:=S) t A.partials := by
  apply (A.front.path.record _).2.2
  simp only [List.mem_append]
  exact .inl (.inr (by simp [warp,reading,hl]))

end Norm.Plan

namespace History

variable {P : ∀ t, H.Prefix t} (N : NormPlans P)

def WarpStore (t : S.Thread) (ht : 8 ≤ t.1.val%16) (e : H.E) : Prop :=
  t.2.2.val%32 = 0 ∧ H.X.ev e = .own t (t,(N t ht).saveAt+61+15+5) 0
    (.acc ⟨sharedBytes t.1.val t.2.1.val warpName (4*(t.2.2.val/32)) 4,
      .write .weak ((N t ht).W 294%2^32)⟩)

def WarpFetch (t : S.Thread) (ht : 8 ≤ t.1.val%16) (e : H.E) : Prop :=
  t.2.2.val%32 < 28 ∧ H.X.ev e = .own t (t,Norm.atSync t.2.2.val ((N t ht).saveAt+61+15)+8) 0
    (.acc ⟨sharedBytes t.1.val t.2.1.val warpName (4*(t.2.2.val%32)) 4,
      .read .weak .ret ((N t ht).partials.told.own 0)⟩)

variable {N} {ht : 8 ≤ t.1.val%16} {e : H.E}

theorem WarpStore.fp (h : WarpStore N t ht e) :
    H.X.fp e = sharedBytes t.1.val t.2.1.val warpName (4*(t.2.2.val/32)) 4 :=
  (fp_own h.2).trans sharedBytes.mapped

theorem WarpFetch.fp (h : WarpFetch N t ht e) :
    H.X.fp e = sharedBytes t.1.val t.2.1.val warpName (4*(t.2.2.val%32)) 4 :=
  (fp_own h.2).trans sharedBytes.mapped

theorem WarpStore.write (h : WarpStore N t ht e) : H.X.Writes e := by rw [Writes,acc?,h.2]; rfl

theorem WarpStore.value (h : WarpStore N t ht e) :
    H.X.wv e = .num ((N t ht).W 294%2^32) := by rw [wv,acc?,h.2]; rfl

theorem WarpStore.not_read (h : WarpStore N t ht e) : ¬H.X.Reads e := by
  simp [Exec.Reads,acc?,h.2,Op.reads]

theorem WarpFetch.read (h : WarpFetch N t ht e) : H.X.Reads e := by rw [Exec.Reads,acc?,h.2]; rfl

theorem WarpFetch.not_write (h : WarpFetch N t ht e) : ¬H.X.Writes e := by
  simp [Writes,acc?,h.2,Op.writes]

end History
end Lachesis.AllReduce
