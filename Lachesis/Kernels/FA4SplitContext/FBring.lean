import Kernels.FA4SplitContext.FParam

/-! # Registers from the 25 unpredicated parameter and symbol lines -/
namespace Lachesis.FA4SplitContext.Tile.Seed
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {i k : Nat} {y : Ev Location}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2400000 in
theorem fetch (H : History c S p f a) (ht : t.1.val = 1) {d : H.E}
    (ev : H.X.ev d = .own t (t,i) k y) (use : ∀ r, (H.runs t)[i]? = some r → ¬ Quiet r) :
    AtStep H t i 27 25 0 (loaded c t.2.2.val t.2.1.val) := by
  have h0 := cursor H ev use ht
  have h1 := one H ht ev use (idx:=3) (o:=32) (size:=8) h0 rfl (by decide) rfl
    (at_field H ht (by decide) (by decide) rfl rfl (by decide) rfl)
  have h2 := one H ht ev use (idx:=3) (o:=24) (size:=8) h1 rfl (by decide) rfl
    (at_field H ht (by decide) (by decide) rfl rfl (by decide) rfl)
  have h3 := one H ht ev use (idx:=3) (o:=16) (size:=4) h2 rfl (by decide) rfl
    (at_field H ht (by decide) (by decide) rfl rfl (by decide) rfl)
  have h4 := two H ht ev use (idx:=3) h3 rfl (by decide) rfl (pair_bytes
    (at_field H ht (j:=3) (off:=8) (width:=8) (by decide) (by decide) rfl rfl (by decide) rfl)
    (at_field H ht (j:=3) (off:=8) (width:=4) (by decide) (by decide) rfl rfl (by decide) rfl)
    (at_field H ht (j:=3) (off:=12) (width:=4) (by decide) (by decide) rfl rfl (by decide) rfl))
  have h5 := one H ht ev use (idx:=3) (o:=0) (size:=8) h4 rfl (by decide) rfl
    (at_field H ht (by decide) (by decide) rfl rfl (by decide) rfl)
  have h6 := one H ht ev use (idx:=4) (o:=16) (size:=8) h5 rfl (by decide) rfl
    (at_field H ht (by decide) (by decide) rfl rfl (by decide) rfl)
  have h7 := two H ht ev use (idx:=4) h6 rfl (by decide) rfl (pair_bytes
    (at_field H ht (j:=4) (off:=8) (width:=8) (by decide) (by decide) rfl rfl (by decide) rfl)
    (at_field H ht (j:=4) (off:=8) (width:=4) (by decide) (by decide) rfl rfl (by decide) rfl)
    (at_field H ht (j:=4) (off:=12) (width:=4) (by decide) (by decide) rfl rfl (by decide) rfl))
  have h8 := one H ht ev use (idx:=4) (o:=0) (size:=8) h7 rfl (by decide) rfl
    (at_field H ht (by decide) (by decide) rfl rfl (by decide) rfl)
  have h9 := one H ht ev use (idx:=5) (o:=40) (size:=8) h8 rfl (by decide) rfl
    (at_field H ht (by decide) (by decide) rfl rfl (by decide) rfl)
  have h10 := one H ht ev use (idx:=5) (o:=32) (size:=8) h9 rfl (by decide) rfl
    (at_field H ht (by decide) (by decide) rfl rfl (by decide) rfl)
  have h11 := one H ht ev use (idx:=5) (o:=24) (size:=8) h10 rfl (by decide) rfl
    (at_field H ht (by decide) (by decide) rfl rfl (by decide) rfl)
  have h12 := two H ht ev use (idx:=5) h11 rfl (by decide) rfl (pair_bytes
    (at_field H ht (j:=5) (off:=8) (width:=8) (by decide) (by decide) rfl rfl (by decide) rfl)
    (at_field H ht (j:=5) (off:=8) (width:=4) (by decide) (by decide) rfl rfl (by decide) rfl)
    (at_field H ht (j:=5) (off:=12) (width:=4) (by decide) (by decide) rfl rfl (by decide) rfl))
  have h13 := one H ht ev use (idx:=5) (o:=0) (size:=8) h12 rfl (by decide) rfl
    (at_field H ht (by decide) (by decide) rfl rfl (by decide) rfl)
  have h14 := one H ht ev use (idx:=6) (o:=32) (size:=8) h13 rfl (by decide) rfl
    (at_field H ht (by decide) (by decide) rfl rfl (by decide) rfl)
  have h15 := one H ht ev use (idx:=6) (o:=24) (size:=8) h14 rfl (by decide) rfl
    (at_field H ht (by decide) (by decide) rfl rfl (by decide) rfl)
  have h16 := two H ht ev use (idx:=6) h15 rfl (by decide) rfl (pair_bytes
    (at_field H ht (j:=6) (off:=8) (width:=8) (by decide) (by decide) rfl rfl (by decide) rfl)
    (at_field H ht (j:=6) (off:=8) (width:=4) (by decide) (by decide) rfl rfl (by decide) rfl)
    (at_field H ht (j:=6) (off:=12) (width:=4) (by decide) (by decide) rfl rfl (by decide) rfl))
  have h17 := one H ht ev use (idx:=6) (o:=0) (size:=8) h16 rfl (by decide) rfl
    (at_field H ht (by decide) (by decide) rfl rfl (by decide) rfl)
  have h18 := one H ht ev use (idx:=7) (o:=0) (size:=8) h17 rfl (by decide) rfl
    (at_field H ht (by decide) (by decide) rfl rfl (by decide) rfl)
  have h19 := one H ht ev use (idx:=8) (o:=0) (size:=8) h18 rfl (by decide) rfl
    (at_field H ht (by decide) (by decide) rfl rfl (by decide) rfl)
  have h20 := alu H ev use ht h19 rfl rfl rfl rfl rfl rfl
  have h21 := alu H ev use ht h20 rfl rfl rfl rfl rfl rfl
  have h22 := alu H ev use ht h21 rfl rfl rfl rfl rfl rfl
  have h23 := one H ht ev use (idx:=20) (o:=0) (size:=8) h22 rfl (by decide) rfl
    (at_field H ht (by decide) (by decide) rfl rfl (by decide) rfl)
  have h24 := one H ht ev use (idx:=21) (o:=0) (size:=8) h23 rfl (by decide) rfl
    (at_field H ht (by decide) (by decide) rfl rfl (by decide) rfl)
  have h25 := one H ht ev use (idx:=22) (o:=0) (size:=8) h24 rfl (by decide) rfl
    (at_field H ht (by decide) (by decide) rfl rfl (by decide) rfl)
  obtain ⟨s,z,hs,le,go⟩ := h25
  refine ⟨s,z,⟨hs.pc,hs.mt,fun x v hx => hs.kn (Keeps.lookup ?_ hx),trivial⟩,le,go⟩
  simp only [show S.launches[t.1].ℓ.arg = f.ℓ.arg from congrArg (fun a : Launched => a.ℓ.arg) (second H ht)]
  obtain ⟨v,v0,v1,v2,s0,s1,w,n,columns,stride,o,r,u,h,z,l,q0,q1,q2,cq,ck,_,_,_,_,cq',cnt,ct⟩ :=
    H.contract.forwardArgs
  have ctr : (f.ℓ.arg 22).field 0 8 = c.base .counter := by
    rw [ct,Nat.field,pow_zero,Nat.div_one]
    exact Nat.mod_eq_of_lt (((layout H ht).data .counter (by simp) 0 le_rfl).2)
  simp only [v,v0,v1,v2,s0,s1,w,n,columns,stride,o,r,u,h,z,l,q0,q1,q2,cq,ck,cq',cnt,ctr]
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Tile.Seed
