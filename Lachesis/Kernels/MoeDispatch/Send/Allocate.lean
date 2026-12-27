import Kernels.MoeDispatch.Send.Mask
import Kernels.MoeDispatch.Send.Arguments
import Kernels.MoeDispatch.Send.Atomic

/-! # The lane which reserves the slot

Lanes with an invalid expert and nonleading lanes leave both map
entries at minus one. Each other lane increments exactly one local
counter, that of the expert's rank. -/

namespace Lachesis.Dispatch.Send
open Front Lachesis.Flow

theorem leader_bound (x : Nat) : leader x < 2^32 := by
  change (match msb? 32 (AluOp.apply (.brev 32) [x]) with
    | some i => 31 - i | none => 2^32-1) < _
  split
  · exact lt_of_le_of_lt (Nat.sub_le _ _) (by decide)
  · decide

private theorem different {x y : Nat} (hx : x < 2^32) (hy : y < 2^32) :
    AluOp.apply (.setp .ne 32 true) [x,y] = ind (x ≠ y) := by
  have eq : toInt 32 x = toInt 32 y ↔ x = y := by
    unfold toInt
    split_ifs <;> omega
  simp [AluOp.apply,Cmp.on,Cmp.test,ind,eq]

def leads (x u mask : Nat) := active x ∧ leader mask = u

instance (x u mask : Nat) : Decidable (leads x u mask) :=
  inferInstanceAs (Decidable (active x ∧ leader mask = u))

def destination (x u mask : Nat) := if leads x u mask then rank x else invalid
def slot (x u mask : Nat) (a : VectorRead) := if leads x u mask then a.get 0 else invalid

def reserved (m n r u z q y : Nat) : Regs :=
  (52,q)::(53,y)::routing m n r u z

def allocEnd (i x u mask : Nat) :=
  if active x then (if leader mask = u then i+13 else i+7) else i+3

variable {S : Launches} {C : Calls} {t : S.Thread} {allow : Record → Prop}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i x j r n m z u prior : Nat}

noncomputable def allocation (κ : Fin S.launches.length) (i x r u b prior : Nat)
    (a : VectorRead) : Actions :=
  if leads x u prior then
    [(i+7,field (S := S) κ 12344 8 (b+At.sent 0)),
     (i+11,increment κ.val r (At.sent (rank x)) .relaxed a)]
  else []

set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

theorem allocate (H : History S C) (hk : t.1.val/8%6 = 1) (hr : t.1.val%8 = r)
    (ha : Open (S := S) t.1 allow) (arg : Table C j r (S.launches[t.1].ℓ.arg 1))
    (hu : u < 8)
    (p : T.Walk i i 71 4 (bitRegs x m n r u z prior 8) []) :
    ∃ a : VectorRead, T.Walk i (allocEnd i x u prior) 84 4
      (reserved m n r u z (destination x u prior) (slot x u prior a))
      (allocation (S := S) t.1 i x r u (C.buffer r r) prior a) := by
  have h := H.kernel_text t hk
  have p := p.alu (ns := [invalid]) (w := invalid) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [invalid]) (w := invalid) h rfl rfl rfl rfl rfl rfl
  have p := p.branch (w := ind (¬active x)) h rfl rfl rfl
  by_cases valid : active x
  case neg =>
    rw [ite_eq_right (ind_ne.mpr valid)] at p
    refine ⟨⟨.all,.all⟩,?_⟩
    simp only [allocEnd,allocation,destination,slot,leads,valid,false_and,↓reduceIte]
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  rw [ite_eq_left (ind_zero (not_not.mpr valid))] at p
  let rev := AluOp.apply (.brev 32) [prior]
  have p := p.alu (ns := [prior]) (w := rev) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [rev]) (w := leader prior) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [leader prior,u]) (w := ind (leader prior ≠ u)) h rfl rfl rfl rfl rfl
    (different (leader_bound prior) (by omega))
  have p := p.branch (w := ind (leader prior ≠ u)) h rfl rfl rfl
  by_cases winner : leader prior = u
  case neg =>
    rw [ite_eq_right (ind_ne.mpr winner)] at p
    refine ⟨⟨.all,.all⟩,?_⟩
    simp only [allocEnd,allocation,destination,slot,leads,valid,winner,true_and,↓reduceIte]
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  rw [ite_eq_left (ind_zero (not_not.mpr winner))] at p
  have hr' : r < 8 := by omega
  have g := H.buffers_at t.1 hr'
  rw [hr] at g
  let b := C.buffer r r
  let q := rank x
  have hq : q < 8 := rank_lt valid
  have hb : b+At.size C.capacity < 2^64 := g.bound
  have al : 128 ∣ b := H.contract.valid.buffer_aligned hr' r
  have room := control_room C.capacity
  have p := fetch (x := 57) (o := 12344) (k := 8) H hk ha p rfl rfl rfl (.inr rfl) rfl
    (by decide) arg.sent
  have p := p.alu (ns := [b+At.sent 0]) (w := b+At.sent 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [q,4]) (w := q*4) h rfl rfl rfl rfl rfl (wideSigned (by omega) (by decide))
  have p := p.alu (ns := [b+At.sent 0,q*4]) (w := b+At.sent q) h rfl rfl rfl rfl rfl
    (by rw [a_add]; unfold At.sent; omega)
  obtain ⟨a,p⟩ := ticket (off := At.sent q) (w := .relaxed) H h g
    (by unfold At.sent; omega) (by unfold At.sent; omega) p rfl rfl
    (show some (ofInt 64 (↑(b+At.sent q)+0)) = some (b+At.sent q) from
      congrArg some (ofInt_add (by omega) (by unfold At.sent; omega)))
  have p := p.alu (ns := [q]) (w := q) h rfl rfl rfl rfl rfl rfl
  refine ⟨a,?_⟩
  simp only [allocEnd,allocation,destination,slot,leads,valid,winner,true_and,↓reduceIte]
  exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.Dispatch.Send
#print axioms Lachesis.Dispatch.Send.allocate
