import Kernels.DeepSeekRouter.Cluster.TileFacts

/-! # Contiguous padding, with scalar or vector stores -/

namespace Lachesis.Router.Cluster
open Front

inductive Pads (j : Nat) : Nat → Nat → Stores → Prop
 | nil (p : Nat) : Pads j p p []
 | cons {p n hi : Nat} {zs : Stores} (i : Nat) (size : n = 1 ∨ n = 4)
    (rest : Pads j (p+n) hi zs) : Pads j p hi ((i,.padding j p n)::zs)

namespace Pads

variable {j p h k : Nat} {zs ws : Stores}

theorem le (a : Pads j p h zs) : p ≤ h := by induction a <;> omega

theorem append (a : Pads j p h zs) (b : Pads j h k ws) : Pads j p k (zs ++ ws) := by
  induction a with
  | nil => exact b
  | cons i size _ ih => exact .cons i size (ih b)

theorem bounds (a : Pads j p h zs) {v : Nat × TileWrite} (hv : v ∈ zs) :
    ∃ x n, v.2 = .padding j x n ∧ (n = 1 ∨ n = 4) ∧ p ≤ x ∧ x+n ≤ h := by
  induction a with
  | nil => contradiction
  | cons i hn rest ih =>
    rcases List.mem_cons.mp hv with rfl|hv
    · exact ⟨_,_,rfl,hn,le_rfl,rest.le⟩
    obtain ⟨x,n,eq,size,lo,hi⟩ := ih hv
    exact ⟨x,n,eq,size,by omega,hi⟩

theorem covers (a : Pads j p h zs) {q : Nat} (lo : p ≤ q) (hi : q < h) :
    ∃! z : Nat × Nat × Nat, (z.1,.padding j z.2.1 z.2.2) ∈ zs ∧ z.2.1 ≤ q ∧ q < z.2.1 + z.2.2 := by
  induction a with
  | nil => omega
  | @cons p n h zs i hn rest ih =>
    by_cases here : q < p+n
    · refine ⟨(i,p,n),⟨List.mem_cons_self,lo,here⟩,?_⟩
      rintro ⟨u,x,k⟩ ⟨hv,hx,_⟩
      rcases List.mem_cons.mp hv with eq|hv
      · simp only [Prod.mk.injEq,TileWrite.padding.injEq] at eq
        exact Prod.ext eq.1 (Prod.ext eq.2.2.1 eq.2.2.2)
      obtain ⟨p',n',eq,_,bound,_⟩ := rest.bounds hv
      cases eq
      omega
    · obtain ⟨z,⟨mem,left,right⟩,uniq⟩ := ih (by omega) hi
      refine ⟨z,⟨List.mem_cons.mpr (Or.inr mem),left,right⟩,?_⟩
      rintro ⟨u,x,k⟩ ⟨hv,hx,hh⟩
      rcases List.mem_cons.mp hv with eq|hv
      · simp only [Prod.mk.injEq,TileWrite.padding.injEq] at eq
        dsimp only at hh
        omega
      exact uniq _ ⟨hv,hx,hh⟩

end Pads
end Lachesis.Router.Cluster
