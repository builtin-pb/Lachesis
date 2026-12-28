import Kernels.MoeDispatch.Prepare.Head

/-! # Enter dispatch

The empty rank has one block. It takes its own grid wait and jumps straight
to the last-writer protocol. On a nonempty rank, block i owns input row i.
Both paths retain the arguments needed by the last warp. -/

namespace Lachesis.Dispatch
open Front Lachesis.Flow

abbrev Site.emptyGrid := 15
abbrev Site.sendGrid := 19
abbrev Site.destinations := 354
abbrev Site.copied := 730
abbrev Site.dispatchTrigger := 731

namespace Send
variable {S : Launches} {C : Calls} {t : S.Thread} {allow : Record → Prop}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i j r n m z u : Nat}

structure Open (κ : Fin S.launches.length) (allow : Record → Prop) : Prop where
  param : ∀ p o k v, allow (argumentRead (S := S) κ p o k v)
  meet : AllowsMeet allow

def arguments (κ : Fin S.launches.length) (i : Nat) : Actions :=
  [(i,scalar (S := S) κ 0 8),
   (i+2,scalar (S := S) κ 2 4),
   (i+3,scalar (S := S) κ 3 4),
   (i+4,scalar (S := S) κ 4 4),
   (i+5,scalar (S := S) κ 5 4),
   (i+6,scalar (S := S) κ 6 4),
   (i+7,scalar (S := S) κ 7 4)]

def beginGrid (κ : Fin S.launches.length) (i n : Nat) : Actions :=
  arguments (S := S) κ i ++ [(if n = 0 then i+Site.emptyGrid else i+15,⟨[[.asyncWait .grid]],[]⟩)]

def args (n r u : Nat) : Regs := [(7,n),(8,r),(9,8),(11,524288),(12,u)]
def block (n r u z : Nat) : Regs := (2,256)::(5,4)::(13,z)::args n r u
def routing (m n r u z : Nat) : Regs := (6,m)::block n r u z
def row (b m n r u z : Nat) : Regs := (3,b)::(10,256)::routing m n r u z

def gridAt (i n : Nat) := if n = 0 then i+17 else i+16

set_option maxRecDepth 10000
set_option maxHeartbeats 2200000

theorem head (H : History S C) (hk : t.1.val/8%6 = 1) (hj : t.1.val/48 = j)
    (hr : t.1.val%8 = r) (hn : C.rows j r = n) (hm : C.slots j = m)
    (ha : Open (S := S) t.1 allow) (hz : z < max n 1) (size : n < 2^31)
    (p : T.Walk i i 0 0 (initial [u,z,256]) []) :
    T.Walk i (gridAt i n) (if n = 0 then Site.dispatchTrigger else 20) 0
      (row (C.tensor j r 2) m n r u z) (beginGrid (S := S) t.1 i n) := by
  have h := H.kernel_text t hk
  have call := H.contract.call t.1
  rw [hk,hj,hr] at call
  have hd : S.launches[t.1].d = kernelText.program := by rw [call]; rfl
  have p := p.loadScalar (idx := 0) (x := 3) (n := 8) (v := C.tensor j r 2) H h rfl rfl hd
    (.inr rfl) rfl rfl rfl rfl (by rw [call]; rfl) (ha.param _ _ _ _)
  have p := p.alu (ns := [524288]) (w := 524288) h rfl rfl rfl rfl rfl rfl
  have p := p.loadScalar (idx := 2) (x := 5) (n := 4) (v := 4) H h rfl rfl hd
    (.inl rfl) rfl rfl rfl rfl (by rw [call]; rfl) (ha.param _ _ _ _)
  have p := p.loadScalar (idx := 3) (x := 6) (n := 4) (v := m) H h rfl rfl hd
    (.inl rfl) rfl rfl rfl rfl (by rw [call,← hm]; rfl) (ha.param _ _ _ _)
  have p := p.loadScalar (idx := 4) (x := 7) (n := 4) (v := n) H h rfl rfl hd
    (.inl rfl) rfl rfl rfl rfl (by rw [call,← hn]; rfl) (ha.param _ _ _ _)
  have p := p.loadScalar (idx := 5) (x := 8) (n := 4) (v := r) H h rfl rfl hd
    (.inl rfl) rfl rfl rfl rfl (by rw [call]; rfl) (ha.param _ _ _ _)
  have p := p.loadScalar (idx := 6) (x := 9) (n := 4) (v := 8) H h rfl rfl hd
    (.inl rfl) rfl rfl rfl rfl (by rw [call]; rfl) (ha.param _ _ _ _)
  have p := p.loadScalar (idx := 7) (x := 10) (n := 4) (v := 256) H h rfl rfl hd
    (.inl rfl) rfl rfl rfl rfl (by rw [call]; rfl) (ha.param _ _ _ _)
  have p := p.alu (ns := [524288]) (w := 524288) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [u]) (w := u) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [n,0]) (w := ind (n ≠ 0)) h rfl rfl rfl rfl rfl (test_nonzero size)
  have p := p.branch (w := ind (n ≠ 0)) h rfl rfl rfl
  by_cases emp : n = 0
  · rw [ite_eq_left (ind_zero (not_not.mpr emp))] at p
    have p := p.alu (ns := [z,0]) (w := 0) h rfl rfl rfl rfl rfl
      (by rw [show z = 0 by omega]; rfl)
    have p := p.branch (w := 0) h rfl rfl rfl
    have p := p.one (pc := Site.emptyGrid) (out := ⟨[[.asyncWait .grid]],[]⟩)
      h rfl rfl (fun _ _ => rfl)
    have p := p.jump h rfl rfl
    simp only [gridAt,beginGrid,emp,↓reduceIte] at p ⊢
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  · rw [ite_eq_right (ind_ne.mpr emp)] at p
    have p := p.alu (ns := [z,n]) (w := 0) h rfl rfl rfl rfl rfl
      (by rw [a_ges,positive32 size,positive32 (by omega)]; exact ind_zero (by omega))
    have p := p.branch (w := 0) h rfl rfl rfl
    have p := p.one (pc := Site.sendGrid) (out := ⟨[[.asyncWait .grid]],[]⟩)
      h rfl rfl (fun _ _ => rfl)
    simp only [gridAt,beginGrid,emp,↓reduceIte]
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Send
end Lachesis.Dispatch
#print axioms Lachesis.Dispatch.Send.head
