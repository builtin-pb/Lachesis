import Kernels.MoeDispatch.Send.Source

/-! # The four payloads use one loop

Each lane processes its own sequence of sixteen-byte vectors of each
payload. Registers 207 and 208 give its first offset and common stride.
The exit is the second CTA barrier. -/

namespace Lachesis.Dispatch.Send
open Front Lachesis.Flow

def payloadPC (p : Nat) := if p < 4 then 314 else Site.copied

def tailAt (u p i : Nat) (a : Transfers) := a.pos p u (start i p u) (iters p u)
def payloadEnd (u p i : Nat) (a : Transfers) := tailAt u p i a + 3

variable {S : Launches} {C : Calls} {t : S.Thread} {allow : Record → Prop}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i j r n z u m p : Nat}

noncomputable def payload (t : S.Thread) (C : Calls) (j r z u p i : Nat) (a : Transfers) :=
  columns (S := S) t.1 C i j r p ++ Transfers.records (S := S) t a p z u (start i p u)

abbrev Bundle := Nat → Transfers

def Bundle.pos (b : Bundle) (u i p : Nat) := Loop.pos (payloadEnd u) i b p

noncomputable def Bundle.records (t : S.Thread) (C : Calls) (j r z u i : Nat) (b : Bundle) :=
  Loop.log (payloadEnd u) (payload (S := S) t C j r z u) i b 4

set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

theorem one_payload (H : History S C) (hk : t.1.val/8%6 = 1) (hj : t.1.val/48 = j)
    (hr : t.1.val%8 = r) (hz : z < C.rows j r)
    (ha : Open (S := S) t.1 allow) (arg : Table C j r (S.launches[t.1].ℓ.arg 1))
    (hu : u < 256) (hp : p < 4)
    (w : T.Walk i i (payloadPC p) m (header n r u z p) []) :
    ∃ a : Transfers, T.Walk i (payloadEnd u p i a) (payloadPC (p+1)) m
      (header n r u z (p+1)) (payload (S := S) t C j r z u p i a) := by
  have h := H.kernel_text t hk
  rw [payloadPC,ite_eq_left hp] at w
  have q := source H hk hj hr hz ha arg hu hp w
  obtain ⟨a,g⟩ := copies H hk hj hr hz hp q.resume
  have w := q.join g
  have w := w.alu (ns := [p,1]) (w := p+1) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_eq_of_lt (by omega)])
  have w := w.alu (ns := [p+1,4]) (w := ind (p+1 < 4)) h rfl rfl rfl rfl rfl
    (by interval_cases p <;> rfl)
  have w := w.branch (w := ind (p+1 < 4)) h rfl rfl rfl
  rw [show (if ind (p+1 < 4) = 0 then 591+1 else 314) = payloadPC (p+1)
    by interval_cases p <;> rfl] at w
  exact ⟨a,w.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩

private theorem scale {x k s : Nat} (hx : x ≤ 256) (hs : s ≤ 16)
    (he : 2 ^ Nat.min (k % 2 ^ 32) 32 = s) :
    AluOp.apply (.shl 32) [x,k] = s*x := by
  have := Nat.mul_le_mul hx hs
  rw [a_shl he,Nat.mod_eq_of_lt (by omega),Nat.mul_comm]

theorem distribute (H : History S C) (hk : t.1.val/8%6 = 1) (hj : t.1.val/48 = j)
    (hr : t.1.val%8 = r) (hz : z < C.rows j r)
    (ha : Open (S := S) t.1 allow) (arg : Table C j r (S.launches[t.1].ℓ.arg 1))
    (hu : u < 256) (w : T.Walk i i (Site.destinations+1) m (block n r u z) []) :
    ∃ b : Bundle, T.Walk i (b.pos u (i+12) 4) Site.copied m
      (header n r u z 4) (Bundle.records (S := S) t C j r z u (i+12) b) := by
  have h := H.kernel_text t hk
  have w := w.alu (ns := [4,1]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have w := w.branch (w := 0) h rfl rfl rfl
  have w := w.alu (ns := [256]) (w := 256) h rfl rfl rfl rfl rfl rfl
  have w := w.alu (ns := [u,1]) (w := 2*u) h rfl rfl rfl rfl rfl (scale hu.le (by decide) rfl)
  have w := w.alu (ns := [256,1]) (w := 512) h rfl rfl rfl rfl rfl rfl
  have w := w.alu (ns := [u,2]) (w := 4*u) h rfl rfl rfl rfl rfl (scale hu.le (by decide) rfl)
  have w := w.alu (ns := [256,2]) (w := 1024) h rfl rfl rfl rfl rfl rfl
  have w := w.alu (ns := [u,3]) (w := 8*u) h rfl rfl rfl rfl rfl (scale hu.le (by decide) rfl)
  have w := w.alu (ns := [256,3]) (w := 2048) h rfl rfl rfl rfl rfl rfl
  have w := w.alu (ns := [u,4]) (w := 16*u) h rfl rfl rfl rfl rfl (scale hu.le (by decide) rfl)
  have w := w.alu (ns := [256,4]) (w := 4096) h rfl rfl rfl rfl rfl rfl
  have w := w.alu (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  obtain ⟨b,v⟩ := Loop.run (T := T) (n := 4) (m := m) (i := i+12)
    (next := payloadEnd u) (events := payload (S := S) t C j r z u)
    (pc := payloadPC) (regs := header n r u z) (fun _ => Copy.empty)
    (fun _ hp _ a => one_payload H hk hj hr hz ha arg hu hp a)
    (w.resume.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial))
  exact ⟨b,w.join v⟩

end Lachesis.Dispatch.Send
#print axioms Lachesis.Dispatch.Send.distribute
