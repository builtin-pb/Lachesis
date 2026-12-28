import Kernels.MoeDispatch.Combine.Vote

/-! # Publishing one pointer at its compacted position -/

namespace Lachesis.Dispatch.Combine
open Front Flow
open AllReduce (sharedVec)

variable {S : Launches} {C : Calls} {t : S.Thread} {allow : Record → Prop}
    {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
    {i j r x u : Nat} {a : Routes} {v : Told}

def sourceWrite (κ x k w : Nat) := writeVec (sharedVec κ x sourcesName (8*k) 8 1) .weak 8 [w]

noncomputable def sourceEvents (κ : Fin S.launches.length) (C : Calls)
    (j r x u i : Nat) (a : Routes) (v : Told) : Actions :=
  [(i,field (S:=S) κ 4112 (C.buffer r r + At.ranks)),
   (i+4,oneRead (cell κ.val r At.ranks x u) (.num (a.rank u))),
   (i+12,field (S:=S) κ (8+8*a.rank u)
     (C.buffer r (a.rank u)+At.contributions C.capacity+r*C.slots j*rowBytes)),
   (i+19,sourceWrite κ.val x (place v u) (a.ptr C j r u))]

theorem pointer_lt (H : History S C) (t : S.Thread)
    (hr : t.1.val%8 = r) (hj : t.1.val/48 = j)
    (ha : a.Valid (C.slots j)) (active : a.active u) : a.ptr C j r u < 2^64 := by
  subst j r
  obtain ⟨hq,hy⟩ := Routes.used ha active
  have bound := (H.buffers_at t.1 hq).bound
  have size := row_fits C (d:=⟨8,a.rank,a.ticket⟩) (k:=u)
    (Nat.mod_lt t.1.val (by decide)) (H.contract.valid.step _ (H.contract.bound t.1)).2.1 hy
  change At.contributions C.capacity + returnRow C (t.1.val/48) (t.1.val%8) (a.ticket u) + rowBytes ≤ _ at size
  unfold Routes.ptr
  omega

set_option maxRecDepth 9000
set_option maxHeartbeats 1800000

theorem write_source (H : History S C)
    (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (ok : AllowsParams (S:=S) t.1 allow) (hc : t.1.val/8%6 = 5)
    (hr : t.1.val%8 = r) (hj : t.1.val/48 = j)
    (hx : t.2.1.val < C.rows j r) (ha : a.Valid (C.slots j))
    (hm : Maps (Follows (S:=S) t.1 allow) t.1.val C.capacity r t.2.1.val u a)
    (active : a.active u)
    (p : T.Walk i i 79 1 (voted t.2.1.val u (C.tensor j r 6) a v) []) :
    T.Walk i (i+20) 99 1 (preserved t.2.1.val (32+u) (C.tensor j r 6))
      (sourceEvents (S:=S) t.1 C j r t.2.1.val u i a v) := by
  subst j r
  let j := t.1.val/48
  let r := t.1.val%8
  let x := t.2.1.val
  let q := a.rank u
  let z := a.ticket u
  let b := C.buffer r r + At.ranks
  let y := C.buffer r q + At.contributions C.capacity + r*C.slots j*rowBytes
  have hu := Routes.live_lane active
  obtain ⟨hq,hy⟩ := Routes.used ha active
  have rank := Nat.mod_lt t.1.val (by decide : 0 < 8)
  have step := H.contract.valid.step _ (H.contract.bound t.1)
  have size := step.2.1.trans H.contract.valid.room
  have small : x < 16384 := hx.trans_le ((step.2.2.1 _ rank).trans size)
  obtain ⟨lt,mem⟩ := map_address H t rfl rfl hx hu (.inl rfl)
  have p := read_field H h ok hc p rfl rfl rfl rfl (by decide) (table H t.1 hc).ranks
  have p := p.alu (ns:=[b]) (w:=b) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[8*x+u,4]) (w:=32*x+4*u) h rfl rfl rfl rfl rfl
    (by rw [mulWide32 _ (by omega) (by decide)]; omega)
  have p := p.alu (ns:=[b,32*x+4*u]) (w:=b+(32*x+4*u)) h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt lt)
  have p := p.readKnown h rfl rfl
    (show some (ofInt 64 (↑(b+(32*x+4*u))+0)) = some (b+(32*x+4*u)) from
      congrArg some (ofInt_add (by omega) lt)) mem (hm.rank active) (by omega)
  have p := p.alu (ns:=[invalid]) (w:=invalid) h rfl rfl rfl rfl rfl rfl
  let raw := AluOp.apply (.shl 32) [invalid,u]
  have p := p.alu (ns:=[invalid,u]) (w:=raw) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[raw]) (w:=2^u-1) h rfl rfl rfl rfl rfl (prefix_mask hu)
  have p := p.alu (ns:=[mask v,2^u-1]) (w:=mask v%2^u) h rfl rfl rfl rfl rfl
    (a_low (k:=u) rfl (by omega))
  have p := p.alu (ns:=[mask v%2^u]) (w:=place v u) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[q,8]) (w:=q*8) h rfl rfl rfl rfl rfl (mulWide32 _ (by omega) (by decide))
  have p := p.alu (ns:=[262144,q*8]) (w:=262144+8*q) h rfl rfl rfl rfl rfl (by rw [a_add]; omega)
  have p := read_field H h ok hc p rfl rfl
    (show some (ofInt 64 (↑(262144+8*q)+8)) = some (262144+(8+8*q)) from
      congrArg some (ofInt_add (by omega) (by omega)))
    (by omega) (by omega) ((table H t.1 hc).data q hq)
  have p := p.alu (ns:=[z]) (w:=z) h rfl rfl rfl rfl rfl (by rw [a_cvt]; omega)
  have p := p.alu (ns:=[rowBytes]) (w:=rowBytes) h rfl rfl rfl rfl rfl rfl
  have bound := pointer_lt H t rfl rfl ha active
  have eq : z * rowBytes + y = a.ptr C j r u := by
    unfold Routes.ptr returnRow
    rw [Nat.add_mul]
    unfold z y q
    omega
  have p := p.alu (ns:=[z,rowBytes,y]) (w:=a.ptr C j r u) h rfl rfl rfl rfl rfl
    (by rw [a_mad,eq]; exact Nat.mod_eq_of_lt bound)
  have k := place_lt v hu
  have p := p.alu (ns:=[place v u,3]) (w:=8*place v u) h rfl rfl rfl rfl rfl
    (by rw [a_shl (P:=8) rfl]; omega)
  have p := p.alu (ns:=[1024]) (w:=1024) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[1024,8*place v u]) (w:=1024+8*place v u) h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt (by omega))
  have p := p.put (xs:=[a.ptr C j r u]) h rfl rfl
    (show some (ofInt 32 (↑(1024+8*place v u)+0)) = some (1024+8*place v u) from
      congrArg some (ofInt_add (by omega) (by omega))) rfl (H.source_vec t hc k)
  exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.Dispatch.Combine
