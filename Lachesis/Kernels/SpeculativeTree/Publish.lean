import Kernels.SpeculativeTree.LoopCore
import Kernels.MoeDispatch.Meeting

/-! # The count and three metadata words precede the trigger -/

namespace Lachesis.SpeculativeTree
open Front Flow

def published (x : Batch) (b p j : Nat) : List (Tensor × Nat × Nat) :=
  [(.count,b,j),(.metadata,3*b,x.row b p*x.vocab),(.metadata,3*b+1,j),(.metadata,3*b+2,x.row b p)]

def ending (x : Batch) (b j r s : Nat) : Regs :=
  [(11,x.ptr .metadata),(22,b),(25,s),(35,j),(36,r)]

def fields (b j r s : Nat) : List (Tensor × Nat × Nat) :=
  [(.count,b,j),(.metadata,3*b,s),(.metadata,3*b+1,j),(.metadata,3*b+2,r)]

namespace History
variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  (H : History S programs n calls) {allow : Record → Prop}
  {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}

include H
set_option maxHeartbeats 1600000 in
theorem publish_fields {k b j r s : Nat} (ht : t.1.val%3 = 0)
    (hb : b < (calls (t.1.val/3)).size) (hr : r < 2^32) (hs32 : s < 2^32)
    (ok : ∀ p v, allow (argumentRead (S:=S) t.1 p 0 p.size (.num v)))
    (hj : j < (calls (t.1.val/3)).depth)
    (P : T.Walk k k 110 0 (ending (calls (t.1.val/3)) b j r s) []) :
    let x := calls (t.1.val/3)
    ∃ rs, T.Walk k (k+21) 131 0 [] (argEvents (S:=S) t.1 2 k 1 ++ rs) ∧ Effects (S:=S) x t rs (fields b j r s) := by
  let x := calls (t.1.val/3)
  let a := x.ptr .metadata
  have h := H.walk_text (t:=t) ht
  have hx : x.Inputs S.launches[t.1].ℓ := H.inputs t.1
  have hb' := hb.trans_le hx.sizes.2.1
  have hb32 : b < 2^32 := by omega
  have hj32 : j < 2^32 := hj.trans hx.depth.2.1
  have hj64 : j < 2^64 := hj32.trans (by decide)
  have hr64 : r < 2^64 := hr.trans (by decide)
  have hs64 : s < 2^64 := hs32.trans (by decide)
  have ac := H.addr_lt64 t .count b hb
  have i0 : 3*b < x.length .metadata := by change 3*b < 3072; omega
  have i1 : 3*b+1 < x.length .metadata := by change 3*b+1 < 3072; omega
  have i2 : 3*b+2 < x.length .metadata := by change 3*b+2 < 3072; omega
  have a0 := H.addr_lt64 t .metadata _ i0
  have a1 := H.addr_lt64 t .metadata _ i1
  have a2 := H.addr_lt64 t .metadata _ i2
  have w := H.args P h (a:=2) (r:=86) (l:=1) (by decide)
    (by rw [H.walk_program ht]; exact walkText.at110) ok
  have eq : S.launches[t.1].ℓ.arg 2 = x.ptr .count := by
    rw [KLaunch.arg,(H.walk_shape ht).2.2.2]
    rfl
  change T.Walk k (k+1) 111 0
    ((86,S.launches[t.1].ℓ.arg 2)::ending x b j r s) (argEvents (S:=S) t.1 2 k 1) at w
  rw [eq] at w
  have w := w.alu (ns:=[a]) h rfl rfl rfl rfl rfl (a_mov _)
  have w := w.alu (ns:=[x.ptr .count]) h rfl rfl rfl rfl rfl (a_mov _)
  have w := w.alu (ns:=[b,4]) (w:=4*(b)) h rfl rfl rfl rfl rfl
    (by rw [a_wide (by omega) (by decide),Nat.mul_comm (b)])
  have w := w.alu (ns:=[x.ptr .count,4*(b)]) (w:=x.addr .count (b)) h rfl rfl rfl rfl rfl
    (by rw [a_add]; exact Nat.mod_eq_of_lt ac)
  have w := H.store (t:=t) (a:=.count) (i:=b) (v:=j) w h rfl rfl (Loop.disp rfl ac) hb hj32 rfl
  have w := w.alu (ns:=[s]) (w:=s) h rfl rfl rfl rfl rfl
    (by rw [a_cvt,Nat.mod_eq_of_lt hs32,Nat.mod_eq_of_lt hs64])
  have w := w.alu (ns:=[b,3]) (w:=3*b) h rfl rfl rfl rfl rfl
    (by rw [a_mul,Nat.mul_comm b]; exact Nat.mod_eq_of_lt (by omega))
  have w := w.alu (ns:=[3*b,8]) (w:=8*(3*b)) h rfl rfl rfl rfl rfl
    (by rw [a_wide (by omega) (by decide),Nat.mul_comm (3*b)])
  have w := w.alu (ns:=[a,8*(3*b)]) (w:=x.addr .metadata (3*b)) h rfl rfl rfl rfl rfl
    (by rw [a_add]; exact Nat.mod_eq_of_lt a0)
  have w := H.store (t:=t) (a:=.metadata) (i:=3*b) (v:=s) w h rfl rfl (Loop.disp rfl a0) i0 hs64 rfl
  have w := w.alu (ns:=[j]) (w:=j) h rfl rfl rfl rfl rfl
    (by rw [a_cvt,Nat.mod_eq_of_lt hj32,Nat.mod_eq_of_lt hj64])
  have w := w.alu (ns:=[3*b,1]) (w:=3*b+1) h rfl rfl rfl rfl rfl
    (by rw [a_add]; exact Nat.mod_eq_of_lt (by omega))
  have w := w.alu (ns:=[3*b+1,8]) (w:=8*(3*b+1)) h rfl rfl rfl rfl rfl
    (by rw [a_wide (by omega) (by decide),Nat.mul_comm (3*b+1)])
  have w := w.alu (ns:=[a,8*(3*b+1)]) (w:=x.addr .metadata (3*b+1)) h rfl rfl rfl rfl rfl
    (by rw [a_add]; exact Nat.mod_eq_of_lt a1)
  have w := H.store (t:=t) (a:=.metadata) (i:=3*b+1) (v:=j) w h rfl rfl (Loop.disp rfl a1) i1 hj64 rfl
  have w := w.alu (ns:=[r]) (w:=r) h rfl rfl rfl rfl rfl
    (by rw [a_cvt,Nat.mod_eq_of_lt hr,
      Nat.mod_eq_of_lt hr64])
  have w := w.alu (ns:=[3*b,2]) (w:=3*b+2) h rfl rfl rfl rfl rfl
    (by rw [a_add]; exact Nat.mod_eq_of_lt (by omega))
  have w := w.alu (ns:=[3*b+2,8]) (w:=8*(3*b+2)) h rfl rfl rfl rfl rfl
    (by rw [a_wide (by omega) (by decide),Nat.mul_comm (3*b+2)])
  have w := w.alu (ns:=[a,8*(3*b+2)]) (w:=x.addr .metadata (3*b+2)) h rfl rfl rfl rfl rfl
    (by rw [a_add]; exact Nat.mod_eq_of_lt a2)
  have w := H.store (t:=t) (a:=.metadata) (i:=3*b+2) (v:=r) w h rfl rfl (Loop.disp rfl a2) i2 hr64 rfl
  let wr := @Effects.write S t x
  refine ⟨_,?_,(((wr .count b j (k+5)).append
    (wr .metadata (3*b) s (k+10))).append (wr .metadata (3*b+1) j (k+15))).append
      (wr .metadata (3*b+2) r (k+20))⟩
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using w.keep [] trivial

theorem publish {k b p j : Nat} (ht : t.1.val%3 = 0)
    (hb : b < (calls (t.1.val/3)).size) (hp : p < (calls (t.1.val/3)).nodes)
    (ok : ∀ p v, allow (argumentRead (S:=S) t.1 p 0 p.size (.num v)))
    (hj : j < (calls (t.1.val/3)).depth)
    (P : T.Walk k k 110 0 (afterLoop (calls (t.1.val/3)) b p j) []) :
    let x := calls (t.1.val/3)
    ∃ rs, T.Walk k (k+21) 131 0 [] (argEvents (S:=S) t.1 2 k 1 ++ rs) ∧ Effects (S:=S) x t rs (published x b p j) := by
  have hx := H.inputs t.1
  have hr := Batch.row_lt hb hp
  exact H.publish_fields ht hb (hr.trans_le (hx.batch.2.trans (by decide)))
    ((Nat.mul_le_mul_right _ hr.le).trans hx.rows32 |>.trans_lt (by decide)) ok hj P

end History
end Lachesis.SpeculativeTree
#print axioms Lachesis.SpeculativeTree.History.publish
