import Kernels.MoeDispatch.Exchange.Transfer

/-!
# Putting the two flag protocols together

The local traces specialize the exchange number to a dispatch (d = 0)
or a combine (d = 1) within call j. Both use the same write coverage,
unique announcement, completed poll and receive obligations.
-/

namespace Lachesis.Dispatch.Exchange
open Front Exec

variable {S : Launches} {C : Calls} (H : History S C)

def Covered (d : Nat) (sent : Nat → Nat → Nat → H.E → Prop) : Prop :=
  ∀ {s r e l}, s < 8 → r < 8 → l ∈ globalBytes r (offset C.capacity d s) 4 →
    H.X.Writes e → ¬H.X.IsInit e → H.X.In e l → ∃ j, sent j s r e

structure Side (d : Nat) where
  sent : Nat → Nat → Nat → H.E → Prop
  poll : Nat → Nat → Nat → H.E → Prop
  posts : ∀ {j s r e}, sent j s r e → ∃ t : S.Thread, ∃ q k, t.1.val = grid (2*j+d) s ∧
    H.X.ev e = .own t q k (.acc ⟨heapBytes t.1.val r (offset C.capacity (2*j+d) s) 4,
      .write (.strong (mode (2*j+d)) .sys) (tag C.before (2*j+d))⟩)
  polls : ∀ {j s r e}, poll j s r e → ∃ t : S.Thread, ∃ q k v, t.1.val = grid (2*j+d) r ∧
    H.X.ev e = .own t q k (.acc ⟨heapBytes t.1.val r (offset C.capacity (2*j+d) s) 4,
      .read (.strong .relaxed .sys) (.wait (.cmp .ne 32 true (tag C.before (2*j+d)) true)) v⟩)
  writes : Covered H d sent
  once : ∀ {j s r x y}, sent j s r x → sent j s r y → x = y
  finished : ∀ {j s r}, j < C.count → s < 8 → r < 8 →
    (∀ t : S.Thread, t.1.val = grid (2*j+d) r → ∃ q k e, H.X.ev e = .own t q k .exit) →
    ∃ e, poll j s r e
  receive : ∀ {j s r e}, poll j s r e →
    (∀ t : S.Thread, t.1.val = grid (2*j+d) r → ∃ q k e, H.X.ev e = .own t q k .exit) →
    ∃ g, Acquired H e g

namespace Side
variable {H} (D : Side H 0) (A : Side H 1)

def choose (d : Nat) (h : d < 2) : Side H d :=
  match d with
  | 0 => D
  | 1 => A
  | _+2 => False.elim (by omega)

private theorem sent_eq {a b : Nat} (h : a = b) (ha : a < 2) (hb : b < 2) :
    (choose D A a ha).sent = (choose D A b hb).sent := by subst a; rfl

private theorem poll_eq {a b : Nat} (h : a = b) (ha : a < 2) (hb : b < 2) :
    (choose D A a ha).poll = (choose D A b hb).poll := by subst a; rfl

def both : Flags H where
  sent i := (choose D A (i%2) (Nat.mod_lt _ (by decide))).sent (i/2)
  poll i := (choose D A (i%2) (Nat.mod_lt _ (by decide))).poll (i/2)
  posts := by
    intro i s r e he
    simpa only [Nat.div_add_mod] using (choose D A (i%2) (Nat.mod_lt _ (by decide))).posts he
  polls := by
    intro i s r e he
    simpa only [Nat.div_add_mod] using (choose D A (i%2) (Nat.mod_lt _ (by decide))).polls he
  writes := by
    intro i s r e l hs hr mem wr ni hit
    have h : i%2 < 2 := Nat.mod_lt _ (by decide)
    rw [same (show i%2 = (i%2)%2 by omega)] at mem
    obtain ⟨j,hj⟩ := (choose D A _ h).writes hs hr mem wr ni hit
    refine ⟨2*j+i%2,by omega,?_⟩
    rw [sent_eq D A (show (2*j+i%2)%2 = i%2 by omega) (by omega) h, show (2*j+i%2)/2 = j by omega]
    exact hj
  once := by
    intro i s r x y hx hy
    exact (choose D A (i%2) (Nat.mod_lt _ (by decide))).once hx hy
  finished := by
    intro i s r hi hs hr end_
    exact (choose D A (i%2) (Nat.mod_lt _ (by decide))).finished hi hs hr (by simpa only [Nat.div_add_mod] using end_)

@[simp] theorem d_sent (j : Nat) : (both D A).sent (2*j) = D.sent j := by
  simp only [both,show 2*j/2 = j by omega]
  rw [sent_eq D A (show 2*j%2 = 0 by omega) (by omega) (by decide)]
  rfl

@[simp] theorem d_poll (j : Nat) : (both D A).poll (2*j) = D.poll j := by
  simp only [both,show 2*j/2 = j by omega]
  rw [poll_eq D A (show 2*j%2 = 0 by omega) (by omega) (by decide)]
  rfl

@[simp] theorem c_sent (j : Nat) : (both D A).sent (2*j+1) = A.sent j := by
  simp only [both,show (2*j+1)/2 = j by omega]
  rw [sent_eq D A (show (2*j+1)%2 = 1 by omega) (by omega) (by decide)]
  rfl

@[simp] theorem c_poll (j : Nat) : (both D A).poll (2*j+1) = A.poll j := by
  simp only [both,show (2*j+1)/2 = j by omega]
  rw [poll_eq D A (show (2*j+1)%2 = 1 by omega) (by omega) (by decide)]
  rfl

theorem fences
    (dispatch : ∀ {j s r w}, D.sent j s r w → ∃ f, Released H f w)
    (combine : ∀ {j s r w}, A.sent j s r w → ∃ f t q k,
      H.X.ev f = .own t q k (.fence .aliased) ∧ H.PastGrid f ∧ H.X.po f w) :
    Fences (both D A) where
  dispatch := by
    intro j s r w hw
    rw [d_sent] at hw
    exact dispatch hw
  combine := by
    intro j s r w hw
    rw [c_sent] at hw
    exact combine hw
  receive := by
    intro i s r e he end_
    exact (choose D A (i%2) (Nat.mod_lt _ (by decide))).receive he
      (by simpa only [Nat.div_add_mod] using end_)

end Side
end Lachesis.Dispatch.Exchange
#print axioms Lachesis.Dispatch.Exchange.Side.fences
