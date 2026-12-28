import Kernels.MoeDispatch.Finish.Count

/-! # Dispatch's system fence, announcement, poll and acquire -/

namespace Lachesis.Dispatch.Finish
open Front Lachesis.Flow
open AllReduce (VectorRead wideSigned)

variable {S : Launches} {C : Calls} {t : S.Thread} {allow : Record → Prop}
    {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
    {i j m n r u : Nat}

set_option maxRecDepth 10000
set_option maxHeartbeats 2200000

theorem flag (H : History S C) (hk : t.1.val/8%6 = 1) (hr : t.1.val%8 = r)
    (ha : Send.Open (S:=S) t.1 allow) (arg : Send.Table C j r (S.launches[t.1].ℓ.arg 1))
    (hu : u < 32) (p : T.Walk i i 780 m (Send.args n r u) []) :
    ∃ a : Flag, T.Walk i (acquireAt i u+1) Site.sendExit m []
      (a.records (S:=S) t.1 C i r u) := by
  have h := H.kernel_text t hk
  have hr' : r < 8 := by omega
  let b := C.buffer r r
  let d := C.buffer r u
  obtain ⟨bound,mem,-⟩ := control H t (.inl rfl) hr hr' 0 rfl (by decide)
  have p := p.alu (ns := [u,8]) (w := ind (8 ≤ u)) h rfl rfl rfl rfl rfl (beyond hu)
  have p := Send.fetch (x := 524) (o := 10288) (k := 8) H hk ha p rfl rfl rfl (.inr rfl) rfl
    (by decide) arg.localBase
  have p := p.alu (ns := [b]) (w := b) h rfl rfl rfl rfl rfl rfl
  obtain ⟨a,c,p⟩ := p.read1 h rfl rfl
    (show some (ofInt 64 (↑b+0)) = some (b+0) from congrArg some (ofInt_add (by omega) bound)) mem
  let phase : VectorRead := ⟨a,c⟩
  let v := (phase.get 0+4294967295)%2^32
  have p := p.alu (ns := [phase.get 0,4294967295]) (w := v) h rfl rfl rfl rfl rfl rfl
  have p := p.one (out := ⟨[[.fence (.thread .release .sys)]],[]⟩) h rfl rfl (fun _ _ => rfl)
  have p := p.branch (w := ind (8 ≤ u)) h rfl rfl rfl
  by_cases yes : u < 8
  case neg =>
    rw [ite_eq_right (ind_ne.mpr (by omega : 8 ≤ u))] at p
    have p := p.one (out := ⟨[[.fence (.thread .acquire .sys)]],[]⟩) h rfl rfl (fun _ _ => rfl)
    refine ⟨⟨phase,.all⟩,?_⟩
    simp only [acquireAt,Flag.records,yes,↓reduceIte]
    exact p.keep _ trivial
  rw [ite_eq_left (ind_zero (by omega : ¬ 8 ≤ u))] at p
  obtain ⟨bound,mem,-⟩ := control H t (.inr rfl) hr yes (At.dispatch r)
    (by unfold At.dispatch; omega) (by unfold At.dispatch; omega)
  have p := p.alu (ns := [u,8]) (w := u*8) h rfl rfl rfl rfl rfl (a_wide (by omega) (by decide))
  have p := p.alu (ns := [u*8,524288]) (w := 524288+8*u) h rfl rfl rfl rfl rfl (by rw [a_add]; omega)
  let base := 524288+(8240+8*u)
  have p := p.alu (ns := [524288+8*u,8240]) (w := base) h rfl rfl rfl rfl rfl
    (by rw [a_add]; unfold base; omega)
  have p := p.alu (ns := [r,4]) (w := r*4) h rfl rfl rfl rfl rfl (wideSigned (by omega) (by decide))
  have p := p.alu (ns := [u]) (w := u) h rfl rfl rfl rfl rfl rfl
  have p := Send.fetch (x := 533) (o := 8240+8*u) (k := 8) H hk ha p rfl rfl
    (show some (ofInt 64 (↑base+0)) = some base from
      congrArg some (ofInt_add (by omega) (by unfold base; omega)))
    (.inr rfl) (by omega) (by omega) (arg.flag u yes)
  have p := p.alu (ns := [d+At.dispatch 0,r*4]) (w := d+At.dispatch r) h rfl rfl rfl rfl rfl
    (by rw [a_add,show d+At.dispatch 0+r*4 = d+At.dispatch r by unfold At.dispatch; omega]
        exact Nat.mod_eq_of_lt bound)
  have p := p.put (xs := [v]) h rfl rfl
    (show some (ofInt 64 (↑(d+At.dispatch r)+0)) = some (d+At.dispatch r) from
      congrArg some (ofInt_add (by omega) bound)) rfl mem
  have p := p.alu (ns := [u,32]) (w := u+32) h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt (by omega))
  have p := p.alu (ns := [base,256]) (w := (base+256)%2^64) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [u+32,8]) (w := 0) h rfl rfl rfl rfl rfl (once yes)
  have p := p.branch (w := 0) h rfl rfl rfl
  rw [ite_eq_left rfl] at p
  obtain ⟨bound,-,mem⟩ := control H t (.inr rfl) hr hr' (At.dispatch u)
    (by unfold At.dispatch; omega) (by unfold At.dispatch; omega)
  have p := p.alu (ns := [r,8]) (w := r*8) h rfl rfl rfl rfl rfl (wideSigned (by omega) (by decide))
  have p := p.alu (ns := [524288,r*8]) (w := 524288+8*r) h rfl rfl rfl rfl rfl (by rw [a_add]; omega)
  have p := Send.fetch (x := 538) (o := 8240+8*r) (k := 8) H hk ha p rfl rfl
    (show some (ofInt 64 (↑(524288+8*r)+8240)) = some (524288+(8240+8*r)) from
      congrArg some (ofInt_add (by omega) (by omega)))
    (.inr rfl) (by omega) (by omega) (arg.flag r hr')
  have p := p.alu (ns := [u,4]) (w := u*4) h rfl rfl rfl rfl rfl (a_wide (by omega) (by decide))
  have p := p.alu (ns := [b+At.dispatch 0,u*4]) (w := b+At.dispatch u) h rfl rfl rfl rfl rfl
    (by rw [a_add,show b+At.dispatch 0+u*4 = b+At.dispatch u by unfold At.dispatch; omega]
        exact Nat.mod_eq_of_lt bound)
  obtain ⟨s,x,y,p⟩ := p.poll (pc := Site.sendSpin) (d := 541) (g := 527) (a := 540) (phase := v)
    h rfl rfl (show some (ofInt 64 (↑(b+At.dispatch u)+0)) = some (b+At.dispatch u) from
      congrArg some (ofInt_add (by omega) bound)) mem (by decide) rfl
  have p := p.alu (ns := [u,32]) (w := u+32) h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt (by omega))
  have p := p.alu (ns := [u+32,8]) (w := 0) h rfl rfl rfl rfl rfl (once yes)
  have p := p.branch (w := 0) h rfl rfl rfl
  rw [ite_eq_left rfl] at p
  have p := p.one (out := ⟨[[.fence (.thread .acquire .sys)]],[]⟩) h rfl rfl (fun _ _ => rfl)
  refine ⟨⟨phase,s⟩,?_⟩
  simp only [acquireAt,Flag.records,yes,↓reduceIte]
  exact p.keep _ trivial

end Lachesis.Dispatch.Finish
#print axioms Lachesis.Dispatch.Finish.flag
