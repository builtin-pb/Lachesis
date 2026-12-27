import Kernels.MoeDispatch.Sanitize.Plan
import Kernels.MoeDispatch.Prepare.Head

/-! # The bounds test and the two word loads of sanitize -/

namespace Lachesis.Dispatch
open Front Lachesis.Flow

theorem signed_div {x m : Nat} (hx : x < 2^31) (hm : m < 2^31) :
    AluOp.apply (.div 32 true) [x,m] = x/m := by
  change ofInt 32 ((toInt 32 x).tdiv (toInt 32 m)) = _
  rw [positive32 hx,positive32 hm,← Int.ofNat_tdiv]
  exact ofInt_nat (by have := Nat.div_le_self x m; omega)

theorem div_test {x m : Nat} (hm : m < 2^31) (hm0 : 0 < m) :
    AluOp.unspec (.div 32 true) [x,m] = none := by
  exact div_ok (by rw [Nat.mod_eq_of_lt (by omega : m < 2^32)]; omega)

theorem ticket_sub {x m : Nat} (hx : x < 2^31) :
    AluOp.apply (.sub 32) [x,x/m*m] = x%m := by
  rw [a_sub_nat (Nat.div_mul_le_self _ _) (by omega),Nat.mul_comm (x/m)]
  have := Nat.div_add_mod x m
  omega

namespace Sanitize

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 (fun _ => True))}
    {i x u row : Nat}

def regs (C : Calls) (r m row : Nat) : Regs :=
  let b := C.buffer r r
  [(4,b+At.received 0 0),(5,b),(6,8),(7,m),(8,8),(9,2^32-1),
    (10,b+At.array C.capacity m 2),(14,row)]

def stores (C : Calls) (r m row : Nat) : Regs :=
  [(8,8),(9,2^32-1),(10,C.buffer r r+At.array C.capacity m 2),(14,row)]

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem head (H : History S C) (hk : t.1.val/8%6 = 2)
    (hx : x < (8*C.slots (t.1.val/48)+255)/256) (hu : u < 256)
    (p : T.Walk i i 0 0 (initial [x,256,u]) []) :
    let row := 256*x+u
    let m := C.slots (t.1.val/48)
    T.Walk i (i+15) (if row < 8*m then 15 else 158) 0
      (regs C (t.1.val%8) m row) (args (S := S) t.1 i) := by
  let r := t.1.val%8
  let m := C.slots (t.1.val/48)
  let b := C.buffer r r
  let row := 256*x+u
  have h := H.sanitize_text t hk
  have call := H.contract.call t.1
  rw [hk] at call
  have hd : S.launches[t.1].d = sanitizeText.program := by rw [call]; rfl
  have hm : m ≤ C.capacity := (H.contract.valid.step _ (H.contract.bound t.1)).2.1
  have hc := H.contract.valid.room
  have hr : row < 2^31 := by unfold row; omega
  have p := p.loadScalar (idx := 0) (x := 3) (n := 8) (v := b+At.array C.capacity m 2) H h rfl rfl hd
    (.inr rfl) rfl rfl rfl rfl (by rw [call]; rfl) trivial
  have p := p.loadScalar (idx := 1) (x := 4) (n := 8) (v := b+At.received 0 0) H h rfl rfl hd
    (.inr rfl) rfl rfl rfl rfl (by rw [call]; rfl) trivial
  have p := p.loadScalar (idx := 2) (x := 5) (n := 8) (v := b) H h rfl rfl hd
    (.inr rfl) rfl rfl rfl rfl (by rw [call]; rfl) trivial
  have p := p.loadScalar (idx := 3) (x := 6) (n := 4) (v := 8) H h rfl rfl hd
    (.inl rfl) rfl rfl rfl rfl (by rw [call]; rfl) trivial
  have p := p.loadScalar (idx := 4) (x := 7) (n := 4) (v := m) H h rfl rfl hd
    (.inl rfl) rfl rfl rfl rfl (by rw [call]; rfl) trivial
  have p := p.loadScalar (idx := 5) (x := 8) (n := 4) (v := 8) H h rfl rfl hd
    (.inl rfl) rfl rfl rfl rfl (by rw [call]; rfl) trivial
  have p := p.loadScalar (idx := 6) (x := 9) (n := 4) (v := 2^32-1) H h rfl rfl hd
    (.inl rfl) rfl rfl rfl rfl (by rw [call]; rfl) trivial
  have p := p.alu (ns := [b+At.array C.capacity m 2]) (w := b+At.array C.capacity m 2)
    h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [x]) (w := x) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [256]) (w := 256) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [u]) (w := u) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [x,256,u]) (w := row) h rfl rfl rfl rfl rfl
    (by rw [a_mad,Nat.mul_comm x]; exact Nat.mod_eq_of_lt (by omega))
  have p := p.alu (ns := [m,8]) (w := 8*m) h rfl rfl rfl rfl rfl
    (by rw [a_mul,Nat.mul_comm m,Nat.mod_eq_of_lt (by omega)])
  have p := p.alu (ns := [row,8*m]) (w := ind (8*m ≤ row)) h rfl rfl rfl rfl rfl
    (by rw [a_ges,positive32 hr,positive32 (by omega)]; simp only [Int.ofNat_le])
  have p := p.branch (w := ind (8*m ≤ row)) h rfl rfl rfl
  simp only [ind_eq,not_le] at p
  exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

theorem count (H : History S C) (hk : t.1.val/8%6 = 2)
    (live : row < 8*C.slots (t.1.val/48))
    (p : T.Walk i (i+15) 15 0 (regs C (t.1.val%8) (C.slots (t.1.val/48)) row)
      (args (S := S) t.1 i)) :
    let m := C.slots (t.1.val/48)
    ∃ first phase cnt, T.Walk i (i+33) (if used row m cnt then 158 else 33) 0
      (stores C (t.1.val%8) m row)
      (args (S := S) t.1 i ++ test t.1.val (t.1.val%8) i m row first phase cnt) := by
  let r := t.1.val%8
  let m := C.slots (t.1.val/48)
  let b := C.buffer r r
  have h := H.sanitize_text t hk
  obtain ⟨hm0,hm,_⟩ := H.contract.valid.step _ (H.contract.bound t.1)
  have hc := H.contract.valid.room
  have hv : row < 2^31 := by omega
  have sm : m < 2^31 := by unfold m; omega
  have mp : 0 < m := by unfold m; omega
  have q : row/m < 8 := (Nat.div_lt_iff_lt_mul mp).mpr live
  have hr : r < 8 := Nat.mod_lt _ (by decide)
  have g := H.buffers_at t.1 hr
  have hb : b + At.size C.capacity < 2^64 := g.bound
  have al : 128 ∣ b := H.contract.valid.buffer_aligned hr _
  have room := control_room C.capacity
  have p := p.alu (ns := [b]) (w := b) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [b+At.received 0 0]) (w := b+At.received 0 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [row,m]) (w := row/m) h rfl rfl rfl rfl (div_test sm mp) (signed_div hv sm)
  have p := p.alu (ns := [row/m,m]) (w := row/m*m) h rfl rfl rfl rfl rfl
    (by rw [a_mul,Nat.mod_eq_of_lt (by have := Nat.div_mul_le_self row m; omega)])
  have p := p.alu (ns := [row,row/m*m]) (w := row%m) h rfl rfl rfl rfl rfl (ticket_sub hv)
  have p := p.one (pc := Site.sanitizeGrid) (out := ⟨[[.asyncWait .grid]],[]⟩) h rfl rfl (fun _ _ => rfl)
  obtain ⟨first,p⟩ := p.launchDependents h rfl rfl
  obtain ⟨a,c,p⟩ := p.read1 h rfl rfl
    (show some (ofInt 64 (↑b + 0)) = some (b+0) from congrArg some (ofInt_add (by omega) (by omega)))
    (H.elems_heap t (.inl rfl) g (k := 4) (u := 1) (o := 0) (by decide)
      (by change (b+0) % (4*1) = 0; omega) (by omega))
  let phase : VectorRead := ⟨a,c⟩
  let v := phase.get 0
  let w := bank v
  have hw : w < 2 := Nat.mod_lt _ (by decide)
  let z := v*1073741824%2^32
  let y := (z+3221225472)%2^32
  have p := p.alu (ns := [v,30]) (w := z) h rfl rfl rfl rfl rfl (a_shl (P := 1073741824) rfl)
  have p := p.alu (ns := [z,3221225472]) (w := y) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [y,31]) (w := (2^32-1)*w) h rfl rfl rfl rfl rfl (bank_shr v)
  have p := p.alu (ns := [(2^32-1)*w,8]) (w := 8*w) h rfl rfl rfl rfl rfl (bank_and v)
  have p := p.alu (ns := [8*w,row/m]) (w := 8*w+row/m) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_eq_of_lt (by omega)])
  have p := p.alu (ns := [8*w+row/m,4]) (w := (8*w+row/m)*4) h rfl rfl rfl rfl rfl
    (a_wide (by omega) (by decide))
  let off := At.received w (row/m)
  have p := p.alu (ns := [b+At.received 0 0,(8*w+row/m)*4]) (w := b+off) h rfl rfl rfl rfl rfl
    (by rw [a_add]; unfold off At.received; omega)
  obtain ⟨a',c',p⟩ := p.read1 h rfl rfl
    (show some (ofInt 64 (↑(b+off) + 0)) = some (b+off) from
      congrArg some (ofInt_add (by omega) (by unfold off At.received; omega)))
    (H.elems_heap t (.inl rfl) g (k := 4) (u := 1) (o := off) (by decide)
      (by change (b+off) % (4*1) = 0; unfold off At.received; omega)
      (by unfold off At.received; omega))
  let cnt : VectorRead := ⟨a',c'⟩
  have p := p.alu (ns := [row%m,cnt.get 0]) (w := ind (used row m cnt)) h rfl rfl rfl rfl rfl (a_lts _ _)
  have p := p.branch (w := ind (used row m cnt)) h rfl rfl rfl
  simp only [ind_eq,ite_not] at p
  exact ⟨first,phase,cnt,p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩

end Sanitize
end Lachesis.Dispatch
