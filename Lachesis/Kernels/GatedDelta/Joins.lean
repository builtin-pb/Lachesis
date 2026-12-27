import Kernels.GatedDelta.Parameters
import Kernels.GatedDelta.MeetAlloc

/-! # Common steps at role entry and exit -/

namespace Lachesis.GatedDelta
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k}
  {pc m n : Nat} {b : Regs} {q : Tree}

def Tree.tiles (k : KLaunch) := Tree.parameter k 23 0 4 1

def Tree.handleRead (c : Nat) := Tree.fixed 4 [handle c] (fun _ => 0)

def Tree.quit := Tree.record none (fun _ => ⟨[[.exit]], []⟩) .done

theorem Setup.tiles (h : Setup k d) : (k.arg 23).field 0 4 = B k * 32 := by
  have hb := h.batch_le
  have ht := h.total_le
  rw [h.host.tiles, Nat.field]
  simp only [pow_zero,Nat.div_one]
  exact Nat.mod_eq_of_lt (by omega)

namespace Walk

theorem tiles (h : Setup k d) {x : Nat}
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none, .ld .weak (.sp .param) 4 [x] (.imm 6291456)))
    (cont : Walk (env k d t) n (pc+1) m ((x, B k*32)::b) q) :
    Walk (env k d t) (n+1) pc m b (Tree.tiles k q) := by
  refine parameter h (i := 24) (o := 0) (w := 4) (ds := [x]) hp hc rfl rfl rfl ?_ ?_
  · change 0 < 24 ∧ 0 + 4*1 ≤ 4 ∧ 0 < 4*1 ∧ 0 % (4*1) = 0 ∧
      4 % (4*1) = 0 ∧ 2^18 * 24 % (4*1) = 0
    decide
  · change Walk _ _ _ _ ((x,(k.arg 23).field 0 4)::b) _
    rw [h.tiles]
    exact cont

theorem handleRead (h : Setup k d) {x : Nat} {a : Src Nat}
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none, .ld .weak (.sp .shared) 4 [x] a))
    (ha : opd 0 b a = some (adr 560))
    (cont : Walk (env k d t) n (pc+1) m ((x,0)::b) q) :
    Walk (env k d t) (n+1) pc m b (Tree.handleRead t.1 q) := by
  refine fixed h (xs := fun _ => 0) hp hc ha ?_ cont
  rw [List.length_singleton, Env.elems_one, h.handleBytes]
  rfl

theorem quit (h : Setup k d)
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (none, .exit)) :
    Walk (env k d t) (n+2) pc m b Tree.quit := by
  refine issue (h.ofText t) hp hc (fun _ _ => ⟨.all,.all,_,_,rfl⟩) ?_
  intro s r z u v hs hv
  cases hv
  have ex : Exited (env k d t) {s with pc := (env k d t).code.length} := by simp [Exited]
  exact ⟨rfl, fun _ _ => ⟨hs.mt,.inl ⟨⟨rfl,ex⟩,Flow.Exited.stuck ex⟩⟩⟩

end Walk
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Walk.tiles
#print axioms Lachesis.GatedDelta.Walk.quit
