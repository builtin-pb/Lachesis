import Kernels.SpeculativeTree.LoopSpec
import Proofs.Kit.Flow.Arith

/-! Register projections and composition of exact walk access lists. -/

namespace Lachesis.SpeculativeTree
open Front Flow
variable {S : Launches} {t : S.Thread} {x : Batch}

namespace Effects

variable {rs ss : List (Nat × Record)} {us vs : List (Tensor × Nat × Nat)}

theorem nil : Effects (S:=S) x t [] [] := by simp [Effects]

theorem append (h : Effects (S:=S) x t rs us) (g : Effects (S:=S) x t ss vs) :
    Effects (S:=S) x t (rs ++ ss) (us ++ vs) := by
  constructor
  · intro k r hm
    rcases List.mem_append.mp hm with hm | hm
    · rcases h.1 _ _ hm with hr | ⟨a,i,v,hw,he⟩
      · exact .inl hr
      · exact .inr ⟨a,i,v,List.mem_append_left _ hw,he⟩
    · rcases g.1 _ _ hm with hr | ⟨a,i,v,hw,he⟩
      · exact .inl hr
      · exact .inr ⟨a,i,v,List.mem_append_right _ hw,he⟩
  · intro a i v hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨k,hk⟩ := h.2 _ _ _ hm
      exact ⟨k,List.mem_append_left _ hk⟩
    · obtain ⟨k,hk⟩ := g.2 _ _ _ hm
      exact ⟨k,List.mem_append_right _ hk⟩

theorem regroup (h : Effects (S:=S) x t rs us)
    (hm : ∀ a i v, (a,i,v) ∈ us ↔ (a,i,v) ∈ vs) : Effects (S:=S) x t rs vs := by
  constructor
  · intro k r hr
    rcases h.1 k r hr with he | ⟨a,i,v,hu,e⟩
    · exact .inl he
    · exact .inr ⟨a,i,v,(hm _ _ _).mp hu,e⟩
  · exact fun a i v hv => h.2 _ _ _ ((hm _ _ _).mpr hv)

theorem read {a : Tensor} {i v : Nat}
    (ha : a ∈ [Tensor.coins,.index,.child,.sibling,.candidate,.target])
    (hi : i < x.length a) (hv : v < 256^a.width)
    (h : S.launches[t.1].ℓ.Holds (x.addr a i) a.width v) (j : Nat) :
    Effects (S:=S) x t [(j,wordRead (S:=S) x t a i (.num v))] [] := by
  constructor
  · intro k r hm
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hm)
    exact .inl ⟨a,ha,i,hi,v,hv,h,rfl⟩
  · simp

theorem write (a : Tensor) (i v j : Nat) :
    Effects (S:=S) x t [(j,wordWrite (S:=S) x t a i v)] [(a,i,v)] := by
  constructor
  · intro k r hm
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hm)
    exact .inr ⟨a,i,v,List.mem_singleton_self _,rfl⟩
  · intro a' i' v' hm
    rw [List.mem_singleton] at hm
    cases hm
    exact ⟨j,List.mem_singleton_self _⟩

end Effects

namespace Loop

/-- PC 59, with a current child i. Register 46 now holds the running
sum, and the previous value of 47 is dead. -/
def scan (x : Batch) (b p j i a : Nat) : Regs :=
  [(52,i),(46,a),(54,0)] ++ (beforeLoop x b p j).take 18 ++ (48,j+1) :: afterLoop x b p j

/-- PC 68 and the two successors of the floating-point tests. -/
def loaded (x : Batch) (b p j i a : Nat) : Regs :=
  let z := (x.tree b).token i
  [(63,(x.tree b).prob p z),(58,z),(56,8*x.row b i),(60,x.cell b p z)] ++ scan x b p j i a

def stopped (x : Batch) (b p j : Nat) : Regs :=
  [(54,0),(48,j+1),(13,x.depth)] ++ afterLoop x b p j

theorem disp {b : Regs} {a z : Nat} (h : b.lookup a = some z) (hz : z < 2^64) :
    opd 0 b (.disp a 64 0) = some z := by
  rw [opd,h]
  exact congrArg some (ofInt_add (Int.add_zero _) hz)

theorem shift3 {i : Nat} (hi : i < 2^32) :
    (AluOp.shl 64).apply [i,3] = 8*i := by
  rw [a_shl (P := 8) rfl, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]

theorem shift2 {i : Nat} (hi : i < 2^32) :
    (AluOp.shl 64).apply [i,2] = 4*i := by
  rw [a_shl (P := 4) rfl, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]

end Loop
end Lachesis.SpeculativeTree
