import Kernels.MoeDispatch.Send.Vector

/-! # Successive vectors of the same payload

The hardware stride is the CTA width times sixteen. The loop head on
the last iteration denotes the common tail which moves to the next
payload. -/

namespace Lachesis.Dispatch.Send
open Front Lachesis.Flow

def vecPC (p u k : Nat) := if byteAt u k < width p then 333 else 589

def working (p n r u z base k : Nat) : Regs :=
  if byteAt u k < width p then
    (226,byteAt u k)::ready p n r u z base
  else header n r u z p

abbrev Transfers := Nat → Copy

def Transfers.pos (a : Transfers) (p u i k : Nat) :=
  Loop.pos (fun k j (c : Copy) => c.endStep p u k j) i a k

variable {S : Launches} {C : Calls} {t : S.Thread} {good : Record → Prop}
    {T : Track (S.prog.env t) good}
    {i j r n z u m p k : Nat}

def Transfers.records (t : S.Thread) (a : Transfers) (p z u i : Nat) :=
  Loop.log (fun k j (c : Copy) => c.endStep p u k j)
    (Copy.records (S := S) t p z u) i a (iters p u)

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

theorem copy (H : History S C) (hk : t.1.val/8%6 = 1) (hj : t.1.val/48 = j)
    (hr : t.1.val%8 = r) (hz : z < C.rows j r) (hp : p < 4) (hit : k < iters p u)
    (w : T.Walk i i (vecPC p u k) m (working p n r u z (rowBase C j r z p) k) []) :
    ∃ c : Copy, T.Walk i (c.endStep p u k i) (vecPC p u (k+1)) m
      (working p n r u z (rowBase C j r z p) (k+1))
      (c.records (S := S) t p z u k i) := by
  have h := H.kernel_text t hk
  have hv := iteration.mp hit
  rw [vecPC,working,ite_eq_left hv,ite_eq_left hv] at w
  obtain ⟨a,w⟩ := gather H hk hj hr hz hp hv w
  have small : width p ≤ 7168 := by rcases width_cases hp with eq|eq|eq <;> omega
  let y := byteAt u (k+1)
  have eq : byteAt u k + 4096 = y := by unfold y byteAt; omega
  have w := w.alu (ns := [byteAt u k,4096]) (w := y) h rfl rfl rfl rfl rfl
    (by rw [a_add,eq,Nat.mod_eq_of_lt (by omega)])
  have w := w.alu (ns := [y,width p]) (w := ind (y < width p)) h rfl rfl rfl rfl rfl
    (by rw [a_lts,positive32 (by omega),positive32 (by omega)]; simp [ind])
  have w := w.branch (w := ind (y < width p)) h rfl rfl rfl
  refine ⟨a,?_⟩
  by_cases next : y < width p
  · rw [ite_eq_right (ind_ne.mpr next)] at w
    rw [vecPC,working,Copy.endStep,ite_eq_left next,ite_eq_left next,ite_eq_left next]
    exact w.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  rw [ite_eq_left (ind_zero next)] at w
  have w := w.jump h rfl rfl
  rw [vecPC,working,Copy.endStep,ite_eq_right next,ite_eq_right next,ite_eq_right next]
  exact w.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

theorem copies (H : History S C) (hk : t.1.val/8%6 = 1) (hj : t.1.val/48 = j)
    (hr : t.1.val%8 = r) (hz : z < C.rows j r) (hp : p < 4)
    (w : T.Walk i i (vecPC p u 0) m (working p n r u z (rowBase C j r z p) 0) []) :
    ∃ a : Transfers, T.Walk i (a.pos p u i (iters p u)) 589 m
      (header n r u z p) (Transfers.records (S := S) t a p z u i) := by
  obtain ⟨a,w⟩ := Loop.run (T := T) (n := iters p u) (m := m)
    (next := fun k b (c : Copy) => c.endStep p u k b)
    (events := Copy.records (S := S) t p z u) (pc := vecPC p u)
    (regs := working p n r u z (rowBase C j r z p))
    Copy.empty (fun _ h _ w => copy H hk hj hr hz hp h w) w
  have last : ¬byteAt u (iters p u) < width p := mt iteration.mpr (Nat.lt_irrefl _)
  rw [vecPC,working,ite_eq_right last,ite_eq_right last] at w
  exact ⟨a,w⟩

end Lachesis.Dispatch.Send
#print axioms Lachesis.Dispatch.Send.copies
