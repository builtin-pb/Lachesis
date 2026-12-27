import Kernels.MoeDispatch.Stage.Plan
import Kernels.MoeDispatch.Sanitize.Head

/-! # After the grid wait each stage thread selects the current bank

Only thread zero of block zero writes the next phase. The copy loop is
bypassed on direct calls.
-/

namespace Lachesis.Dispatch.Stage
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {t : S.Thread}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 (fun _ => True))}
    {i j x u : Nat}

def regs (C : Calls) (call r x u : Nat) (phase : VectorRead) : Regs :=
  let m := C.slots call
  let d := C.direct call r
  let b := C.buffer r r
  let dst := b+At.contributions C.capacity
  let src := if d then dst else C.tensor call r 5
  [(2,256),(3,dst),(4,src),(5,7168),(7,m),(9,b+At.received 0 0),
    (10,rowBytes),(11,rowBytes),(12,0),(13,if d then 0 else 8*m),(14,0),(15,r),
    (20,8*bank (phase.get 0)),(21,x),(22,u)]

def ready (C : Calls) (call r x u : Nat) : Regs :=
  [(2,256),(3,C.buffer r r+At.contributions C.capacity),(4,C.tensor call r 5),
    (5,7168),(10,rowBytes),(11,rowBytes),(14,0),(15,r),(22,u),(27,x),(28,x/C.slots call)]

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

theorem head (H : History S C) (hk : t.1.val/8%6 = 4)
    (hx : x < max (if C.direct (t.1.val/48) (t.1.val%8) then 0 else 8*C.slots (t.1.val/48)) 1)
    (hu : u < 256) (p : T.Walk i i 0 0 (initial [x,u,256]) []) :
    let call := t.1.val/48
    let r := t.1.val%8
    ∃ first phase, T.Walk i (after i x u) (if C.direct call r then 301 else 29) 0
      (regs C call r x u phase) (beginGrid (S := S) t.1 r i first phase ++ update t.1.val r i x u phase) := by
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
  have p := p.one (pc := Site.stageGrid) (out := ⟨[[.asyncWait .grid]],[]⟩) h rfl rfl (fun _ _ => rfl)
  obtain ⟨first,p⟩ := p.launchDependents h rfl rfl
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
  have p := p.alu (ns := [u]) (w := u) h rfl rfl rfl rfl rfl rfl
  have bound : x ||| u < 2^31 := Nat.or_lt_two_pow (by omega) (by omega)
  have p := p.alu (ns := [x,u]) (w := x ||| u) h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt (by omega))
  have p := p.alu (ns := [x ||| u,0]) (w := ind (x ||| u ≠ 0)) h rfl rfl rfl rfl rfl
    (test_nonzero bound)
  have p := p.branch (w := ind (x ||| u ≠ 0)) h rfl rfl rfl
  have start : T.Walk i (if x = 0 ∧ u = 0 then i+27 else i+25) 27 0
      (regs C callId r x u phase) (beginGrid (S := S) t.1 r i first phase ++ update t.1.val r i x u phase) := by
    by_cases yes : x = 0 ∧ u = 0
    · rw [ite_eq_left (ind_zero (not_not.mpr (Nat.or_eq_zero_iff.mpr yes)))] at p
      have p := p.alu (ns := [v,1]) (w := (v+1)%2^32) h rfl rfl rfl rfl rfl rfl
      have p := p.put (xs := [(v+1)%2^32]) h rfl rfl
        (show some (ofInt 64 (↑b + 0)) = some (b+0) from congrArg some (ofInt_add (by omega) (by omega)))
        rfl (H.elems_heap t (.inl rfl) g (k := 4) (u := 1) (o := 0) (by decide)
          (by change (b+0) % (4*1) = 0; omega) (by omega))
      simp only [update,ite_eq_left yes]
      exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
    · have no : x ||| u ≠ 0 := fun he => yes (Nat.or_eq_zero_iff.mp he)
      rw [ite_eq_right (ind_ne.mpr no)] at p
      simp only [update,ite_eq_right yes,List.append_nil]
      exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  have hit : (n ≤ x) ↔ d = true := by
    by_cases hd : d = true
    · simp [n,hd]
    · have hn' : n = 8*m := ite_eq_right hd
      exact iff_of_false (by omega) hd
  have p := start.alu (ns := [x,n]) (w := ind (d = true)) h rfl rfl rfl rfl rfl
    (by rw [a_geu,Nat.mod_eq_of_lt (by omega : x < 2^32),Nat.mod_eq_of_lt (by omega : n < 2^32)]
        simp only [hit])
  have p := p.branch (w := ind (d = true)) h rfl rfl rfl
  refine ⟨first,phase,?_⟩
  rw [show (if ind (d = true) = 0 then 29 else 301) = (if d then 301 else 29) by cases d <;> rfl] at p
  unfold after
  split <;> rename_i hh
  · rw [ite_eq_left hh] at p; exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  · rw [ite_eq_right hh] at p; exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

theorem count (H : History S C) (hk : t.1.val/8%6 = 4)
    (staged : C.direct (t.1.val/48) (t.1.val%8) = false)
    (hx : x < 8*C.slots (t.1.val/48)) {phase : VectorRead}
    (p : T.Walk j j 29 0 (regs C (t.1.val/48) (t.1.val%8) x u phase) []) :
    let m := C.slots (t.1.val/48)
    ∃ cnt, T.Walk j (j+13) (if used x m cnt then 42 else 301) 0
      (ready C (t.1.val/48) (t.1.val%8) x u)
      (test t.1.val (t.1.val%8) j m x phase cnt) := by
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
  have p := p.alu (ns := [0,x]) (w := x) h rfl rfl rfl rfl rfl (by rw [a_add]; omega)
  have p := p.alu (ns := [x,m]) (w := x/m) h rfl rfl rfl rfl (div_test sm mp) (signed_div hv sm)
  have p := p.alu (ns := [x/m,m]) (w := x/m*m) h rfl rfl rfl rfl rfl
    (by rw [a_mul,Nat.mod_eq_of_lt (by have := Nat.div_mul_le_self x m; omega)])
  have p := p.alu (ns := [x,x/m*m]) (w := x%m) h rfl rfl rfl rfl rfl (ticket_sub hv)
  have p := p.alu (ns := [x/m]) (w := x/m) h rfl rfl rfl rfl rfl
    (by change ofInt 64 (toInt 32 (x/m)) = _; rw [positive32 (by omega)]; exact ofInt_nat (by omega))
  have p := p.alu (ns := [8*w]) (w := 8*w) h rfl rfl rfl rfl rfl (by rw [a_cvt]; omega)
  have p := p.alu (ns := [x/m,8*w]) (w := x/m+8*w) h rfl rfl rfl rfl rfl (by rw [a_add]; exact Nat.mod_eq_of_lt (by omega))
  have p := p.alu (ns := [b+At.received 0 0]) (w := b+At.received 0 0) h rfl rfl rfl rfl rfl rfl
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
