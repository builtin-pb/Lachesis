import Kernels.MoeDispatch.Send.Pointer
import Kernels.MoeDispatch.Send.Loop

/-! # One sixteen-byte vector read and its eight possible recipients -/

namespace Lachesis.Dispatch.Send
open Front Lachesis.Flow

structure Copy where
  data : VectorRead
  pointers : Nat → VectorRead

def Copy.empty : Copy := ⟨⟨.all,.all⟩,fun _ => ⟨.all,.all⟩⟩

def byteAt (u k : Nat) := 16*u+4096*k
def iters (p u : Nat) := (width p + 4095 - 16*u)/4096

theorem iteration {k p u : Nat} : k < iters p u ↔ byteAt u k < width p := by
  unfold iters byteAt
  omega

def header (n r u z p : Nat) : Regs :=
  [(209,p),(208,4096),(207,16*u)] ++ block n r u z

def rowBase (C : Calls) (j r z p : Nat) := C.tensor j r p + z*width p

def ready (p n r u z base : Nat) : Regs :=
  [(222,1024+64*p),(219,base),(216,width p)] ++ header n r u z p

def nextCol (_ i : Nat) (d : VectorRead) := after i d

def Copy.atCol (c : Copy) (i a : Nat) := Loop.pos nextCol (i+3) c.pointers a

def Copy.endStep (c : Copy) (p u k i : Nat) :=
  c.atCol i 8 + if byteAt u (k+1) < width p then 3 else 4

variable {S : Launches} {C : Calls} {t : S.Thread} {good : Record → Prop}
    {T : Track (S.prog.env t) good}
    {i j r n z u m p v k : Nat}

def Copy.fan (t : S.Thread) (p v i : Nat) (c : Copy) :=
  Loop.log nextCol (fun a b => forward (S := S) t p a b v c.data) (i+3) c.pointers 8

def sourceRead (κ : Nat) (p z v : Nat) (d : VectorRead) :=
  readVec (heapVec κ (8+p) (z*width p+v) 4 4) .weak d.told

def Copy.records (t : S.Thread) (p z u k i : Nat) (c : Copy) :=
  [(i+2,sourceRead t.1.val p z (byteAt u k) c.data)] ++ c.fan (S := S) t p (byteAt u k) i

theorem sourceBound (H : History S C) (hk : t.1.val/8%6 = 1) (hj : t.1.val/48 = j)
    (hr : t.1.val%8 = r) (hz : z < C.rows j r) (hp : p < 4) :
    rowBase C j r z p + width p < 2^64 ∧ z * width p < 2^31 := by
  have g := input H t.1 hk hp
  rw [hj,hr] at g
  have cap := H.contract.valid.step j (hj ▸ H.contract.bound t.1)
  have lim := (cap.2.2.1 r (by omega)).trans (cap.2.1.trans H.contract.valid.room)
  have end_ : z*width p + width p ≤ C.rows j r * width p := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hz
  have bound := g.bound
  unfold rowBase
  constructor
  · omega
  rcases width_cases hp with eq|eq|eq <;> rw [eq] <;> omega

theorem vecOffset (hp : p < 4) (hv : byteAt u k < width p) :
    byteAt u k + 16 ≤ width p ∧ byteAt u k % 16 = 0 := by
  unfold byteAt at *
  rcases width_cases hp with eq|eq|eq <;> rw [eq] at hv ⊢ <;> omega

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

theorem gather (H : History S C) (hk : t.1.val/8%6 = 1) (hj : t.1.val/48 = j)
    (hr : t.1.val%8 = r) (hz : z < C.rows j r) (hp : p < 4) (hv : byteAt u k < width p)
    (w : T.Walk i i 333 m ((226,byteAt u k)::ready p n r u z (rowBase C j r z p)) []) :
    ∃ c : Copy, T.Walk i (c.atCol i 8) 376 m
      (vector p n r u z (rowBase C j r z p) (byteAt u k) c.data)
      (c.records (S := S) t p z u k i) := by
  have h := H.kernel_text t hk
  let base := rowBase C j r z p
  let v := byteAt u k
  have cap := (sourceBound (z := z) H hk hj hr hz hp).1
  have al := H.contract.valid.aligned j (hj ▸ H.contract.bound t.1) r (by omega) p (by omega)
  obtain ⟨lim,mod⟩ := vecOffset hp hv
  have small : v < 2^31 := by rcases width_cases hp with h|h|h <;> omega
  have w := w.alu (ns := [v]) (w := v) h rfl rfl rfl rfl rfl
    (show ofInt 64 (toInt 32 v) = v by rw [positive32 small,ofInt_nat (by omega)])
  have w := w.alu (ns := [base,v]) (w := base+v) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_eq_of_lt (by omega)])
  have g := input H t.1 hk hp
  rw [hj,hr] at g
  have o : z * width p + width p ≤ C.rows j r * width p := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hz
  have aligned : (C.tensor j r p + (z * width p + v)) % (4 * 4) = 0 := by
    have : 32 ∣ z * width p := dvd_mul_of_dvd_right (width_block hp) _
    omega
  obtain ⟨f,d,w⟩ := w.read4 h rfl rfl
    (show some (ofInt 64 (↑(base+v)+0)) = some (C.tensor j r p + (z*width p+v)) from
      congrArg some (ofInt_add (by unfold base rowBase; omega)
        (by unfold rowBase at cap; omega)))
    (H.elems_heap t (.inl rfl) g (k := 4) (u := 4) (by decide) aligned (by omega))
  let x : VectorRead := ⟨f,d⟩
  obtain ⟨a,w'⟩ := Loop.run (T := T) (n := 8) (pc := fanPC) (m := m)
    (next := nextCol) (events := fun a b => forward (S := S) t p a b v x)
    (regs := fun _ => vector p n r u z base v x) (i := i+3)
    ⟨.all,.all⟩ (fun _ ha _ wp => column H hk hp ha wp)
    (w.resume.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial))
  exact ⟨⟨x,a⟩,w.join w'⟩

end Lachesis.Dispatch.Send
#print axioms Lachesis.Dispatch.Send.gather
