import Kernels.MoeDispatch.Sanitize.Head

/-! # Sanitize selects the two-vector store path when no ticket uses a row -/

namespace Lachesis.Dispatch.Sanitize
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 (fun _ => True))}
    {i row : Nat}

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem padding (H : History S C) (hk : t.1.val/8%6 = 2)
    (live : row < 8*C.slots (t.1.val/48))
    (p : T.Walk (i+33) (i+33) 33 0 (stores C (t.1.val%8) (C.slots (t.1.val/48)) row) []) :
    T.Walk (i+33) (i+63) 158 0 [] (clear t.1.val (t.1.val%8) i C.capacity (C.slots (t.1.val/48)) row) := by
  let r := t.1.val%8
  let m := C.slots (t.1.val/48)
  let b := C.buffer r r
  have h := H.sanitize_text t hk
  have hm : m ≤ C.capacity := (H.contract.valid.step _ (H.contract.bound t.1)).2.1
  have hc := H.contract.valid.room
  have hr : r < 8 := Nat.mod_lt _ (by decide)
  have g := H.buffers_at t.1 hr
  have hb : b + At.size C.capacity < 2^64 := g.bound
  have al : 128 ∣ b := H.contract.valid.buffer_aligned hr _
  let arr := At.array C.capacity m 2
  let off := arr + 32*row
  have ha : 16 ∣ arr := At.array_aligned _ _ _
  have he : arr + 8*m*32 ≤ At.size C.capacity := At.array_size hm (show 2 < 4 by decide)
  have hx : row < 8*m := live
  have hz : off + 32 ≤ At.size C.capacity := by unfold off; omega
  have align : 16 ∣ b + off := by unfold off; omega
  have p := p.alu (ns := [8,row]) (w := 8*row) h rfl rfl rfl rfl rfl
    (by rw [a_mul,Nat.mod_eq_of_lt (by omega)])
  have p := p.alu (ns := [8*row,4]) (w := 8*row*4) h rfl rfl rfl rfl rfl (wideSigned (by omega) (by decide))
  have p := p.alu (ns := [b+arr,8*row*4]) (w := b+off) h rfl rfl rfl rfl rfl
    (by rw [a_add]; unfold off; omega)
  have p := p.alu (ns := [8,3]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [0,0]) (w := 1) h rfl rfl rfl rfl rfl rfl
  have p := p.branch (w := 1) h rfl rfl rfl
  have p := p.alu (ns := [8,2]) (w := 2) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [2,1]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.branch (w := 0) h rfl rfl rfl
  have p := p.alu (ns := [2,7]) (w := 2) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [2,8]) (w := 1) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.branch (w := 1) h rfl rfl rfl
  have p := p.alu (ns := [2,0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.branch (w := 0) h rfl rfl rfl
  have p := p.alu (ns := [2,4]) (w := 1) h rfl rfl rfl rfl rfl rfl
  have p := p.branch (w := 1) h rfl rfl rfl
  have p := p.alu (ns := [2,3]) (w := 2) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [2,0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.branch (w := 0) h rfl rfl rfl
  have p := p.alu (ns := [2,1]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.branch (w := 0) h rfl rfl rfl
  have p := p.alu (ns := [0,16]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [b+off,0]) (w := b+off) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.add_zero,Nat.mod_eq_of_lt (by omega)])
  let ones := [2^32-1,2^32-1,2^32-1,2^32-1]
  have p := p.put (xs := ones) h rfl rfl
    (show some (ofInt 64 (↑(b+off) + 0)) = some (b+off) from
      congrArg some (ofInt_add (by omega) (by omega)))
    rfl (H.elems_heap t (.inl rfl) g (k := 4) (u := 4) (o := off) (by decide)
      (by change (b+off) % 16 = 0; omega) (by omega))
  have p := p.put (xs := ones) h rfl rfl
    (show some (ofInt 64 (↑(b+off) + 16)) = some (b+(off+16)) from
      congrArg some (ofInt_add (by omega) (by omega)))
    rfl (H.elems_heap t (.inl rfl) g (k := 4) (u := 4) (o := off+16) (by decide)
      (by change (b+(off+16)) % 16 = 0; omega) (by omega))
  have p := p.alu (ns := [0,2]) (w := 2) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [8,4]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [0,0]) (w := 1) h rfl rfl rfl rfl rfl rfl
  have p := p.branch (w := 1) h rfl rfl rfl
  exact p.keep _ trivial

theorem trace (P : H.Prefix t (fun _ => True)) (hk : t.1.val/8%6 = 2) :
    Nonempty (Plan P (t.1.val%8) (C.slots (t.1.val/48)) (256*t.2.1.val+t.2.2.val)) := by
  obtain ⟨hx,hu⟩ := H.sanitize_dims t hk
  have h := H.sanitize_text t hk
  have ent := P.beginAt (H.sanitize_regs t hk)
  have p := head H hk hx hu ent.resume
  dsimp only at p
  by_cases live : 256*t.2.1.val+t.2.2.val < 8*C.slots (t.1.val/48)
  · rw [ite_eq_left live] at p
    obtain ⟨first,phase,cnt,p⟩ := count H hk live p
    refine ⟨first,phase,cnt,?_⟩
    by_cases used_row : used (256*t.2.1.val+t.2.2.val) (C.slots (t.1.val/48)) cnt
    · rw [ite_eq_left used_row] at p
      have run := (ent.join p).exit h rfl rfl
      simp only [actions,last,ite_eq_left live,ite_eq_left used_row,List.append_nil,List.append_assoc] at run ⊢
      exact run
    · rw [ite_eq_right used_row] at p
      have q := padding H hk live p.resume
      have run := ((ent.join p).join q).exit h rfl rfl
      simp only [actions,last,ite_eq_left live,ite_eq_right used_row,List.append_assoc] at run ⊢
      exact run
  · rw [ite_eq_right live] at p
    have run := (ent.join p).exit h rfl rfl
    refine ⟨false,⟨.all,.all⟩,⟨.all,.all⟩,?_⟩
    simp only [actions,last,ite_eq_right live,List.append_nil,List.append_assoc] at run ⊢
    exact run

end Lachesis.Dispatch.Sanitize
#print axioms Lachesis.Dispatch.Sanitize.trace
