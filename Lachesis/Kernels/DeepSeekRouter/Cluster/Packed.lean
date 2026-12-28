import Kernels.DeepSeekRouter.Cluster.Initialize

/-! # Two independent halfword reads

The weight stays in register 172. The expert passes through a signed
conversion. The joint tests reject exactly the unsigned halfwords ≥ 256,
including those with the sign bit set. No requirement is made here on the
values, their provenance or the order of the subsequent atomics. -/

namespace Lachesis.Router.Cluster
open Front Flow

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread} {allow : Record → Prop}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}

structure Half where
  read : Val
  pick : Nat

def Half.raw (h : Half) : Nat := h.read.loaded 2 h.pick

def Half.bits (h : Half) : Nat := h.raw % 65536

def packedRead (t : S.Thread) (k : KLaunch) (o : Nat) (v : Val) : Record :=
  ⟨[[.acc ⟨arrayBytes (S := S) k t .packed (4*slot t + o) 2,.read .weak .ret v⟩]],[]⟩

def reads (t : S.Thread) (k : KLaunch) (x y : Half) : Events :=
  [(63,packedRead t k 0 x.read),(64,packedRead t k 2 y.read)]

def loaded (t : S.Thread) (k : KLaunch) (x y : Half) : Regs :=
  [(172,x.raw),(173,y.raw)] ++ slotRegs t k

def extension (x : Nat) : Nat := ofInt 32 (toInt 16 x)

theorem extension_lt (x : Nat) : extension x < 2^32 := by
  unfold extension ofInt
  omega

theorem extension_signed (x : Nat) : toInt 32 (extension x) = toInt 16 x := by
  rw [toInt,Nat.mod_eq_of_lt (extension_lt x)]
  unfold extension ofInt toInt
  split_ifs <;> omega

theorem extension_small (x : Nat) (h : x % 65536 < 256) : extension x = x % 65536 := by
  unfold extension ofInt toInt
  split <;> omega

theorem outside (x : Nat) :
    AluOp.apply (.or 1)
      [ind (toInt 32 (extension x) < toInt 32 0),ind (toInt 32 256 ≤ toInt 32 (extension x))] =
        ind (256 ≤ x % 65536) := by
  rw [ind_or,extension_signed]
  unfold ind toInt
  split_ifs <;> omega

theorem slot_test (H : History g S A B) (ht : t.1.val = 1) :
    AluOp.apply (.setp .ge 32 true) [slot t,8*rows A.ℓ] = ind (8*rows A.ℓ ≤ slot t) := by
  have := (slot_bound H ht).1
  have hn := H.contract.tokens
  rw [a_ges,toInt_small (by omega),toInt_small (by omega)]
  unfold ind; split_ifs <;> omega

theorem packed_bytes (H : History g S A B)
    (hs : slot t < 8*rows A.ℓ) (o : Nat) (ho : o = 0 ∨ o = 2) :
    (S.prog.env t).bytes .generic 2 2 (Arr.packed.addr A.ℓ + (4*slot t+o)) =
      some (arrayBytes (S := S) A.ℓ t .packed (4*slot t+o) 2) ∧
    Arr.packed.addr A.ℓ + (4*slot t+o) < 2^64 := by
  have ha : 4 ∣ Arr.packed.addr A.ℓ := (H.contract.arrays .packed).2.1
  exact H.array_bytes .packed t (.inl rfl) (by decide) (by omega)
    (by change 4*slot t+o+2 ≤ 4*(8*rows A.ℓ); omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem loadSlot (H : History g S A B) (ht : t.1.val = 1)
    (hs : slot t < 8*rows A.ℓ) (p : Segment T 57 57 194 2 0 (slotRegs t A.ℓ) []) :
    ∃ x y, Segment T 57 65 202 2 0 (loaded t A.ℓ x y) (reads t A.ℓ x y) := by
  have h := text H ht
  have p := p.alu (ns := [0,0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.next h rfl rfl rfl
  have p := p.alu (ns := [slot t,8*rows A.ℓ]) (w := 0) h rfl rfl rfl rfl rfl
    ((slot_test H ht).trans (ind_zero (by omega)))
  have p := p.next h rfl rfl rfl
  obtain ⟨lo,l⟩ := packed_bytes H hs 0 (.inl rfl)
  obtain ⟨hi,r⟩ := packed_bytes H hs 2 (.inr rfl)
  let z := Arr.packed.addr A.ℓ + 4*slot t
  have p := p.alu (ns := [slot t,4]) (w := 4*slot t) h rfl rfl rfl rfl rfl
    (by have := (slot_bound H ht).1; rw [mulWide32 _ (by omega) (by decide),Nat.mul_comm])
  have p := p.alu (ns := [Arr.packed.addr A.ℓ,4*slot t]) (w := z) h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt l)
  obtain ⟨v,f,p⟩ := p.read h rfl rfl
    (show some (ofInt 64 (↑z + 0)) = some (Arr.packed.addr A.ℓ + (4*slot t+0))
      from congrArg some (ofInt_add (by unfold z; omega) l)) lo
  obtain ⟨w,q,p⟩ := p.read h rfl rfl
    (show some (ofInt 64 (↑z + 2)) = some (Arr.packed.addr A.ℓ + (4*slot t+2))
      from congrArg some (ofInt_add (by unfold z; omega) r)) hi
  refine ⟨⟨v,f⟩,⟨w,q⟩,p.keep _ ?_⟩
  repeat' first | refine ⟨rfl,?_⟩ | trivial

def tested (t : S.Thread) (k : KLaunch) (x y : Half) : Regs :=
  [(67,extension y.raw),(74,0),(180,ind (256 ≤ y.bits)),(172,x.raw)] ++ slotRegs t k

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem testSlot (H : History g S A B) (ht : t.1.val = 1)
    {x y : Half} (p : Segment T 57 65 202 2 0 (loaded t A.ℓ x y) (reads t A.ℓ x y)) :
    Segment T 57 74 211 2 0 (tested t A.ℓ x y) (reads t A.ℓ x y) := by
  have h := text H ht
  let z := extension y.raw
  let neg := ind (toInt 32 z < toInt 32 0)
  let large := ind (toInt 32 256 ≤ toInt 32 z)
  let bad := ind (256 ≤ y.bits)
  have p := p.alu (ns := [y.raw]) (w := z) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [z,0]) (w := z) h rfl rfl rfl rfl rfl
    (a_sub_nat (Nat.zero_le _) (extension_lt _))
  have p := p.alu (ns := [z,0]) (w := neg) h rfl rfl rfl rfl rfl (a_lts _ _)
  have p := p.alu (ns := [z,256]) (w := large) h rfl rfl rfl rfl rfl (a_ges _ _)
  have p := p.alu (ns := [neg,large]) (w := bad) h rfl rfl rfl rfl rfl (outside _)
  have p := p.alu (ns := [z,0]) (w := 0) h rfl rfl rfl rfl rfl (by simp [AluOp.apply])
  have p := p.alu (ns := [0,0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [bad,0]) (w := bad) h rfl rfl rfl rfl rfl
    (by unfold bad ind; split <;> rfl)
  exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

def beforeAtom (t : S.Thread) (k : KLaunch) (x y : Half) : Regs :=
  [(183,window t+1152+4*y.bits)] ++ tested t k x y

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem target (H : History g S A B) (ht : t.1.val = 1)
    {x y : Half} (hy : y.bits < 256)
    (p : Segment T 57 74 211 2 0 (tested t A.ℓ x y) (reads t A.ℓ x y)) :
    Segment T 57 78 215 2 0 (beforeAtom t A.ℓ x y) (reads t A.ℓ x y) := by
  have h := text H ht
  have hr := (limits H ht).1
  have p := p.next h rfl rfl (congrArg some (ind_zero (show ¬256 ≤ y.bits by omega)))
  have p := p.alu (ns := [extension y.raw,2]) (w := 4*y.bits) h rfl rfl rfl rfl rfl
    (by rw [a_shl (P := 4) rfl,extension_small _ hy]; unfold Half.bits at *; omega)
  have p := p.alu (ns := [window t+1152]) (w := window t+1152) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [window t+1152,4*y.bits]) (w := window t+1152+4*y.bits)
    h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt (by unfold window; omega))
  exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.Router.Cluster
