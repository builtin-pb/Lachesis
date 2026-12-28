import Kernels.MoeDispatch.Stage.Plan
import Kernels.MoeDispatch.Sanitize.Head

/-! # After the grid wait each stage thread selects the current bank

The direct call has no staged rows and skips the count load.
A staged call always reads its block's count.
-/

namespace Lachesis.Dispatch.Stage
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {t : S.Thread}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 (fun _ => True))}
    {i x u : Nat}

def regs (C : Calls) (call r x u : Nat) (phase : VectorRead) : Regs :=
  let m := C.slots call
  let d := C.direct call r
  let b := C.buffer r r
  let dst := b+At.contributions C.capacity
  let src := if d then dst else C.tensor call r 5
  [(1,256),(2,u),(3,dst),(4,src),(5,7168),(7,m),(9,b+At.received 0 0),
    (10,rowBytes),(11,rowBytes),(12,0),(13,if d then 0 else 8*m),(14,0),(15,r),
    (21,8*bank (phase.get 0)),(22,x)]

def ready (C : Calls) (call r x u : Nat) : Regs :=
  [(1,256),(2,u),(3,C.buffer r r+At.contributions C.capacity),(4,C.tensor call r 5),
    (5,7168),(10,rowBytes),(11,rowBytes),(13,8*C.slots call),(14,0),(15,r),(26,x),(27,x/C.slots call)]

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

theorem head (H : History S C) (hk : t.1.val/8%6 = 4)
    (hx : x < max (if C.direct (t.1.val/48) (t.1.val%8) then 0 else 8*C.slots (t.1.val/48)) 1)
    (p : T.Walk i i 0 0 (initial [x,256,u]) []) :
    let call := t.1.val/48
    let r := t.1.val%8
    ∃ phase, T.Walk i (i+23) (if C.direct call r then 315 else 23) 0
      (regs C call r x u phase) (beginGrid (S := S) t.1 r i phase) := by
  let r := t.1.val%8
  let callId := t.1.val/48
  let m := C.slots callId
  let d := C.direct callId r
  let b := C.buffer r r
  let dst := b+At.contributions C.capacity
  let src := if d then dst else C.tensor callId r 5
  let n := if d then 0 else 8*m
  have h := H.stage_text t hk
  have call := H.contract.call t.1
  rw [hk] at call
  have hd : S.launches[t.1].d = stageText.program := by rw [call]; rfl
  obtain ⟨hm0,hm,_⟩ := H.contract.valid.step _ (H.contract.bound t.1)
  have hc := H.contract.valid.room
  have hm' : 256 < m ∧ m ≤ 16384 := by unfold m callId; omega
  have hx' : x < max n 1 := hx
  have hn : n ≤ 8*m := by unfold n; split <;> omega
  have hr : r < 8 := Nat.mod_lt _ (by decide)
  have g := H.buffers_at t.1 hr
  have hb : b + At.size C.capacity < 2^64 := g.bound
  have al : 128 ∣ b := H.contract.valid.buffer_aligned hr _
  have room := control_room C.capacity
  have p := p.loadScalar (idx := 0) (x := 3) (n := 8) (v := dst) H h rfl rfl hd
    (.inr rfl) rfl rfl rfl rfl (by rw [call]; rfl) trivial
  have p := p.loadScalar (idx := 1) (x := 4) (n := 8) (v := src) H h rfl rfl hd
    (.inr rfl) rfl rfl rfl rfl (by rw [call]; rfl) trivial
  have p := p.loadScalar (idx := 2) (x := 5) (n := 4) (v := 7168) H h rfl rfl hd
    (.inl rfl) rfl rfl rfl rfl (by rw [call]; rfl) trivial
  have p := p.loadScalar (idx := 3) (x := 6) (n := 4) (v := 8) H h rfl rfl hd
    (.inl rfl) rfl rfl rfl rfl (by rw [call]; rfl) trivial
  have p := p.loadScalar (idx := 4) (x := 7) (n := 4) (v := m) H h rfl rfl hd
    (.inl rfl) rfl rfl rfl rfl (by rw [call]; rfl) trivial
  have p := p.loadScalar (idx := 5) (x := 8) (n := 8) (v := b) H h rfl rfl hd
    (.inr rfl) rfl rfl rfl rfl (by rw [call]; rfl) trivial
  have p := p.loadScalar (idx := 6) (x := 9) (n := 8) (v := b+At.received 0 0) H h rfl rfl hd
    (.inr rfl) rfl rfl rfl rfl (by rw [call]; rfl) trivial
  have p := p.loadScalar (idx := 7) (x := 10) (n := 4) (v := rowBytes) H h rfl rfl hd
    (.inl rfl) rfl rfl rfl rfl (by rw [call]; rfl) trivial
  have p := p.loadScalar (idx := 8) (x := 11) (n := 4) (v := rowBytes) H h rfl rfl hd
    (.inl rfl) rfl rfl rfl rfl (by rw [call]; rfl) trivial
  have p := p.loadScalar (idx := 9) (x := 12) (n := 4) (v := 0) H h rfl rfl hd
    (.inl rfl) rfl rfl rfl rfl (by rw [call]; rfl) trivial
  have p := p.loadScalar (idx := 10) (x := 13) (n := 4) (v := n) H h rfl rfl hd
    (.inl rfl) rfl rfl rfl rfl (by rw [call]; rfl) trivial
  have p := p.loadScalar (idx := 11) (x := 14) (n := 8) (v := 0) H h rfl rfl hd
    (.inr rfl) rfl rfl rfl rfl (by rw [call]; rfl) trivial
  have p := p.loadScalar (idx := 12) (x := 15) (n := 4) (v := r) H h rfl rfl hd
    (.inl rfl) rfl rfl rfl rfl (by rw [call]; rfl) trivial
  have p := p.alu (ns := [b]) (w := b) h rfl rfl rfl rfl rfl rfl
  have p := p.one (pc := Site.stageGrid) (out := ⟨[[.asyncWait .grid]],[]⟩) h rfl rfl (fun _ _ => rfl)
  obtain ⟨a,c,p⟩ := p.read1 h rfl rfl
    (show some (ofInt 64 (↑b + 0)) = some (b+0) from congrArg some (ofInt_add (by omega) (by omega)))
    (H.elems_heap t (.inl rfl) g (k := 4) (u := 1) (o := 0) (by decide)
      (by change (b+0) % (4*1) = 0; omega) (by omega))
  let phase : VectorRead := ⟨a,c⟩
  let v := phase.get 0
  let w := bank v
  let z := v*1073741824%2^32
  let y := (z+3221225472)%2^32
  have p := p.alu (ns := [v,30]) (w := z) h rfl rfl rfl rfl rfl (a_shl (P := 1073741824) rfl)
  have p := p.alu (ns := [z,3221225472]) (w := y) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [y,31]) (w := (2^32-1)*w) h rfl rfl rfl rfl rfl (bank_shr v)
  have p := p.alu (ns := [(2^32-1)*w,8]) (w := 8*w) h rfl rfl rfl rfl rfl (bank_and v)
  have p := p.alu (ns := [x]) (w := x) h rfl rfl rfl rfl rfl rfl
  have hit : (n ≤ x) ↔ d = true := by
    by_cases hd : d = true
    · simp [n,hd]
    · have hn' : n = 8*m := ite_eq_right hd
      exact iff_of_false (by omega) hd
  have p := p.alu (ns := [x,n]) (w := ind (d = true)) h rfl rfl rfl rfl rfl
    (by rw [a_geu,Nat.mod_eq_of_lt (by omega : x < 2^32),Nat.mod_eq_of_lt (by omega : n < 2^32)]
        simp only [hit])
  have p := p.branch (w := ind (d = true)) h rfl rfl rfl
  rw [show (if ind (d = true) = 0 then 23 else 315) = (if d then 315 else 23) by cases d <;> rfl] at p
  exact ⟨phase,p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩

theorem count (H : History S C) (hk : t.1.val/8%6 = 4)
    (staged : C.direct (t.1.val/48) (t.1.val%8) = false)
    (hx : x < 8*C.slots (t.1.val/48)) {phase : VectorRead}
    (p : T.Walk (i+23) (i+23) 23 0 (regs C (t.1.val/48) (t.1.val%8) x u phase) []) :
    let m := C.slots (t.1.val/48)
    ∃ cnt, T.Walk (i+23) (i+36) (if used x m cnt then 36 else Site.stageBarrier) 0
      (ready C (t.1.val/48) (t.1.val%8) x u)
      (test t.1.val (t.1.val%8) i m x phase cnt) := by
  let r := t.1.val%8
  let m := C.slots (t.1.val/48)
  let b := C.buffer r r
  let w := bank (phase.get 0)
  have hw : w < 2 := Nat.mod_lt _ (by decide)
  have h := H.stage_text t hk
  obtain ⟨hm0,hm,_⟩ := H.contract.valid.step _ (H.contract.bound t.1)
  have hc := H.contract.valid.room
  have hv : x < 2^31 := by omega
  have sm : m < 2^31 := by unfold m; omega
  have mp : 0 < m := by unfold m; omega
  have q : x/m < 8 := (Nat.div_lt_iff_lt_mul mp).mpr hx
  have hr : r < 8 := Nat.mod_lt _ (by decide)
  have g := H.buffers_at t.1 hr
  have hb : b + At.size C.capacity < 2^64 := g.bound
  have al : 128 ∣ b := H.contract.valid.buffer_aligned hr _
  have room := control_room C.capacity
  simp only [regs,staged,Bool.false_eq_true,ite_false] at p
  have p := p.alu (ns := [8*w]) (w := 8*w) h rfl rfl rfl rfl rfl (by rw [a_cvt]; omega)
  have p := p.alu (ns := [b+At.received 0 0]) (w := b+At.received 0 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [0,x]) (w := x) h rfl rfl rfl rfl rfl (by rw [a_add]; omega)
  have p := p.alu (ns := [x,m]) (w := x/m) h rfl rfl rfl rfl (div_test sm mp) (signed_div hv sm)
  have p := p.alu (ns := [x/m,m]) (w := x/m*m) h rfl rfl rfl rfl rfl
    (by rw [a_mul,Nat.mod_eq_of_lt (by have := Nat.div_mul_le_self x m; omega)])
  have p := p.alu (ns := [x,x/m*m]) (w := x%m) h rfl rfl rfl rfl rfl (ticket_sub hv)
  have p := p.alu (ns := [x/m]) (w := x/m) h rfl rfl rfl rfl rfl
    (by change ofInt 64 (toInt 32 (x/m)) = _; rw [positive32 (by omega)]; exact ofInt_nat (by omega))
  have p := p.alu (ns := [x/m,8*w]) (w := x/m+8*w) h rfl rfl rfl rfl rfl (by rw [a_add]; exact Nat.mod_eq_of_lt (by omega))
  have p := p.alu (ns := [x/m+8*w,2]) (w := (x/m+8*w)*4) h rfl rfl rfl rfl rfl
    (by rw [a_shl (P := 4) rfl]; omega)
  let off := At.received w (x/m)
  have p := p.alu (ns := [b+At.received 0 0,(x/m+8*w)*4]) (w := b+off) h rfl rfl rfl rfl rfl
    (by rw [a_add]; unfold off At.received; omega)
  obtain ⟨a,c,p⟩ := p.read1 h rfl rfl
    (show some (ofInt 64 (↑(b+off) + 0)) = some (b+off) from
      congrArg some (ofInt_add (by omega) (by unfold off At.received; omega)))
    (H.elems_heap t (.inl rfl) g (k := 4) (u := 1) (o := off) (by decide)
      (by change (b+off) % (4*1) = 0; unfold off At.received; omega)
      (by unfold off At.received; omega))
  let cnt : VectorRead := ⟨a,c⟩
  have p := p.alu (ns := [x%m,cnt.get 0]) (w := ind (toInt 32 (cnt.get 0) ≤ toInt 32 (x%m)))
    h rfl rfl rfl rfl rfl (a_ges _ _)
  have p := p.branch (w := ind (toInt 32 (cnt.get 0) ≤ toInt 32 (x%m))) h rfl rfl rfl
  simp only [ind_eq,not_le] at p
  exact ⟨cnt,p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩

end Lachesis.Dispatch.Stage
