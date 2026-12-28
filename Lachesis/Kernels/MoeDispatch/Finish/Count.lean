import Kernels.MoeDispatch.Finish.Data

/-! # Forward the counts

The lower eight lanes have one peer each. The count for peer u
is copied to the selected bank at the sender index r in its heap. -/

namespace Lachesis.Dispatch.Finish
open Front Lachesis.Flow
open AllReduce (VectorRead)

variable {S : Launches} {C : Calls} {t : S.Thread} {allow : Record → Prop}
    {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
    {i j m n r u : Nat}

theorem control (H : History S C) (t : S.Thread) {w : Win} (hw : w = .sp .global ∨ w = .generic)
    (hr : t.1.val%8 = r) {q : Nat} (hq : q < 8) (o : Nat) (al : o%4 = 0) (ho : o+4 ≤ 256) :
    let b := C.buffer r q
    b+o < 2^64 ∧ (S.prog.env t).elems w 4 1 (b+o) = some (heapVec t.1.val q o 4 1) ∧
      (S.prog.env t).bytes w 4 4 (b+o) = some (heapBytes t.1.val q o 4) := by
  have g := H.buffers_at t.1 hq
  rw [hr] at g
  have bound := g.bound
  have aligned := H.contract.valid.buffer_aligned (show r < 8 by omega) q
  have room := control_room C.capacity
  have ha : (C.buffer r q+o)%4 = 0 := by omega
  exact ⟨by omega,H.elems_heap t hw g (by decide) ha (by omega),H.bytes_heap t hw g (by decide) ha (by omega)⟩

theorem beyond (hu : u < 32) :
    AluOp.apply (.setp .ge 32 true) [u,8] = ind (8 ≤ u) := by
  rw [a_ges,positive32 (by decide),positive32 (by omega)]
  simp

theorem once (hu : u < 8) :
    AluOp.apply (.setp .lt 32 true) [u+32,8] = 0 := by
  rw [a_lts,positive32 (by omega),positive32 (by decide)]
  exact ind_zero (by omega)

set_option maxRecDepth 10000
set_option maxHeartbeats 2200000

theorem count (H : History S C) (hk : t.1.val/8%6 = 1) (hr : t.1.val%8 = r)
    (ha : Send.Open (S:=S) t.1 allow) (arg : Send.Table C j r (S.launches[t.1].ℓ.arg 1))
    (hu : u < 32) (p : T.Walk i i 751 m (Send.args n r u) []) :
    ∃ a : Count, T.Walk i (flagAt i u) 780 m (Send.args n r u)
      (a.records (S:=S) t.1 C i r u) := by
  have h := H.kernel_text t hk
  have p := p.alu (ns := [u,8]) (w := ind (8 ≤ u)) h rfl rfl rfl rfl rfl (beyond hu)
  have p := p.branch (w := ind (8 ≤ u)) h rfl rfl rfl
  by_cases yes : u < 8
  case neg =>
    rw [ite_eq_right (ind_ne.mpr (by omega : 8 ≤ u))] at p
    refine ⟨⟨⟨.all,.all⟩,⟨.all,.all⟩⟩,?_⟩
    simp only [flagAt,Count.records,yes,↓reduceIte]
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  rw [ite_eq_left (ind_zero (by omega : ¬ 8 ≤ u))] at p
  let b := C.buffer r r
  let d := C.buffer r u
  have hr' : r < 8 := by omega
  obtain ⟨bound,mem,-⟩ := control H t (.inl rfl) hr hr' 0 rfl (by decide)
  have p := Send.fetch (x := 501) (o := 10288) (k := 8) H hk ha p rfl rfl rfl (.inr rfl) rfl
    (by decide) arg.localBase
  have p := p.alu (ns := [b]) (w := b) h rfl rfl rfl rfl rfl rfl
  obtain ⟨a,c,p⟩ := p.read1 h rfl rfl
    (show some (ofInt 64 (↑b+0)) = some (b+0) from congrArg some (ofInt_add (by omega) bound)) mem
  let phase : VectorRead := ⟨a,c⟩
  let v := phase.get 0
  let w := bank v
  let z := v*1073741824%2^32
  let y := (z+3221225472)%2^32
  have hw : w < 2 := Nat.mod_lt _ (by decide)
  have p := p.alu (ns := [v,30]) (w := z) h rfl rfl rfl rfl rfl (a_shl (P := 1073741824) rfl)
  have p := Send.fetch (x := 505) (o := 12344) (k := 8) H hk ha p rfl rfl rfl (.inr rfl) rfl
    (by decide) arg.sent
  have p := p.alu (ns := [b+At.sent 0]) (w := b+At.sent 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [z,3221225472]) (w := y) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [y,31]) (w := (2^32-1)*w) h rfl rfl rfl rfl rfl (bank_shr v)
  have p := p.alu (ns := [(2^32-1)*w,8]) (w := 8*w) h rfl rfl rfl rfl rfl (bank_and v)
  have p := p.alu (ns := [8*w,r]) (w := 8*w+r) h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt (by omega))
  have p := p.alu (ns := [u,8]) (w := u*8) h rfl rfl rfl rfl rfl (a_wide (by omega) (by decide))
  have p := p.alu (ns := [u*8,524288]) (w := 524288+8*u) h rfl rfl rfl rfl rfl (by rw [a_add]; omega)
  let base := 524288+(12352+8*u)
  have p := p.alu (ns := [524288+8*u,12352]) (w := base) h rfl rfl rfl rfl rfl
    (by rw [a_add]; unfold base; omega)
  have p := p.alu (ns := [u,4]) (w := u*4) h rfl rfl rfl rfl rfl (a_wide (by omega) (by decide))
  obtain ⟨bound,mem,-⟩ := control H t (.inl rfl) hr hr' (At.sent u)
    (by unfold At.sent; omega) (by unfold At.sent; omega)
  have p := p.alu (ns := [b+At.sent 0,u*4]) (w := b+At.sent u) h rfl rfl rfl rfl rfl
    (by rw [a_add,show b+At.sent 0+u*4 = b+At.sent u by unfold At.sent; omega]
        exact Nat.mod_eq_of_lt bound)
  have p := p.alu (ns := [8*w+r,4]) (w := (8*w+r)*4) h rfl rfl rfl rfl rfl
    (a_wide (by omega) (by decide))
  have p := p.alu (ns := [u]) (w := u) h rfl rfl rfl rfl rfl rfl
  obtain ⟨a,c,p⟩ := p.read1 h rfl rfl
    (show some (ofInt 64 (↑(b+At.sent u)+0)) = some (b+At.sent u) from
      congrArg some (ofInt_add (by omega) bound)) mem
  let cnt : VectorRead := ⟨a,c⟩
  have p := Send.fetch (x := 519) (o := 12352+8*u) (k := 8) H hk ha p rfl rfl
    (show some (ofInt 64 (↑base+0)) = some base from
      congrArg some (ofInt_add (by omega) (by unfold base; omega)))
    (.inr rfl) (by omega) (by omega) (arg.bank u yes)
  obtain ⟨bound,mem,-⟩ := control H t (.inl rfl) hr yes (At.received w r)
    (by unfold At.received; omega) (by unfold At.received; omega)
  let o := At.received w r
  have p := p.alu (ns := [d+At.received 0 0]) (w := d+At.received 0 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [d+At.received 0 0,(8*w+r)*4]) (w := d+o) h rfl rfl rfl rfl rfl
    (by rw [a_add,show d+At.received 0 0+(8*w+r)*4 = d+o by unfold o At.received; omega]
        exact Nat.mod_eq_of_lt bound)
  have p := p.put (xs := [cnt.get 0]) h rfl rfl
    (show some (ofInt 64 (↑(d+o)+0)) = some (d+o) from
      congrArg some (ofInt_add (by omega) bound)) rfl mem
  have p := p.alu (ns := [u,32]) (w := u+32) h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt (by omega))
  have p := p.alu (ns := [base,256]) (w := (base+256)%2^64) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [b+At.sent u,128]) (w := (b+At.sent u+128)%2^64) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [u+32,8]) (w := 0) h rfl rfl rfl rfl rfl (once yes)
  have p := p.branch (w := 0) h rfl rfl rfl
  refine ⟨⟨phase,cnt⟩,?_⟩
  simp only [flagAt,Count.records,yes,↓reduceIte]
  exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.Dispatch.Finish
#print axioms Lachesis.Dispatch.Finish.count
