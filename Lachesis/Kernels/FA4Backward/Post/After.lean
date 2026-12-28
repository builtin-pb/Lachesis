import Kernels.FA4Backward.Post.Middle
import Kernels.FA4Backward.Post.Gather

/-!
# From the CTA barrier to the first output guard

The loads preserve the registers used to form the output pointer.
The last six instructions on Q and five on KV preserve all sixty
words they returned. The continuation also gets the address of the
guarded reload, still in register 443 or 402.
-/

namespace Lachesis.Backward.Post
open Front Setup Lachesis.Flow

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {S : Launches} {D : Setup S} {x : Grad} {t : S.Thread}
  {d n pc m : Nat} {f : List Act} {l : List Record} {endLog : List Record → Prop}
  {u : Nat → Told} {v : Nat → Pick} {tail b : Regs}

namespace Middle

/-- Expose the saved registers to `Go.alu` without losing the loads
whose answers are still in `b`. -/
private theorem resume (h : Fetched d tail b u v) (bound : ∀ z ∈ tail, z.1 < d-4)
    (cont : (∀ j, 0 < j → j < 16 → ∀ i < 4,
        (tail ++ b).lookup (d+8*(j-1)+i) = some (pending u v j i)) →
      (script D x t endLog).Walk t (fun _ => True) n pc m (tail ++ b) f l) :
    (script D x t endLog).Walk t (fun _ => True) n pc m b f l := by
  have same (r : Nat) : (tail ++ b).lookup r = b.lookup r := by
    rw [List.lookup_append]
    cases hit : tail.lookup r with
    | none => rfl
    | some w =>
      have lo := bound _ (Lachesis.Realizable.Layout.lookup_mem hit)
      rw [h.below r lo,hit] <;> rfl
  intro s hs
  refine cont (fun j hj lt i hi => (same _).trans (h.atWord j hj lt i hi)) s
    ⟨hs.pc,hs.mt,?_,hs.rest⟩
  intro r w hit
  exact hs.kn ((same r).symm.trans hit)

theorem afterQ (h : Active D .q t) (loaded : Fetched 448 (savedQ D t) b u v)
    (cont : ∀ b', Outputs D .q t u v b' →
      (script D .q t endLog).Walk t (fun _ => True) n 441 3 b' f l) :
    (script D .q t endLog).Walk t (fun _ => True) (n+6) 435 3 b f l := by
  have tx := h.query_text
  refine resume loaded (rangeQ D t) ?_
  intro words
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl h.store_left ?_
  refine Go.alu tx rfl rfl rfl rfl rfl h.query_row_base ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine cont _ ⟨?_,?_⟩
  · repeat' first | exact True.intro | exact rfl | constructor
  intro j pos hj i hi
  have small : channel .q+8*(j-1)+i < 564 := by
    change 448+8*(j-1)+i < 564
    omega
  rw [lookup_low (by omega),lookup_low (by omega),lookup_low (by omega),
    lookup_low (by omega),lookup_low (by omega),lookup_low small]
  exact words j pos hj i hi

theorem afterKV (h : Active D x t) (hx : x ≠ .q)
    (loaded : Fetched 407 (savedKV D x t) b u v)
    (cont : ∀ b', Outputs D x t u v b' →
      (script D x t endLog).Walk t (fun _ => True) n 397 2 b' f l) :
    (script D x t endLog).Walk t (fun _ => True) (n+5) 392 2 b f l := by
  have tx := h.kv_text hx
  refine resume loaded (rangeKV D x t) ?_
  intro words
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl h.store_left ?_
  refine Go.alu tx rfl rfl rfl rfl rfl h.kv_row_base ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine cont _ ⟨?_,?_⟩
  · simp only [outputRegs,outputReg,bias,origin,width,ite_eq_right hx]
    repeat' first | exact True.intro | exact rfl | constructor
  intro j pos hj i hi
  rw [channel,outputReg,ite_eq_right hx,lookup_low (by omega),lookup_low (by omega),
    lookup_low (by omega),lookup_low (by omega),lookup_low (by omega)]
  exact words j pos hj i hi

end Middle

open Middle

/-- Q PCs 342–440, between `bar.sync 0` and the guard on row zero. -/
theorem middleQ (h : Active D .q t)
    (cont : ∀ u v b, Outputs D .q t u v b →
      (script D .q t endLog).Walk t (fun _ => True) n 441 3 b f (reloads t u 15 ++ l)) :
    (script D .q t endLog).Walk t (fun _ => True) (n+99) 342 3 (queryRegs D t)
      (((List.range 15).map fun j => Act.reload (j+1)) ++ f) l := by
  refine beforeQ (n:=n+6+75) h ?_
  refine gatherQ (n:=n+6) h (rangeQ D t) rfl ?_
  intro u v b loaded
  exact afterQ h loaded (cont u v)

/-- K and V PCs 301–396. The fifteen reloads also cover padded rows. -/
theorem middleKV (h : Active D x t) (hx : x ≠ .q)
    (cont : ∀ u v b, Outputs D x t u v b →
      (script D x t endLog).Walk t (fun _ => True) n 397 2 b f (reloads t u 15 ++ l)) :
    (script D x t endLog).Walk t (fun _ => True) (n+96) 301 2 (keyRegs D x t)
      (((List.range 15).map fun j => Act.reload (j+1)) ++ f) l := by
  refine beforeKV (n:=n+5+75) h hx ?_
  refine gatherKV (n:=n+5) h hx (rangeKV D x t) rfl ?_
  intro u v b loaded
  exact afterKV h hx loaded (cont u v)

end Lachesis.Backward.Post

#print axioms Lachesis.Backward.Post.middleQ
#print axioms Lachesis.Backward.Post.middleKV
