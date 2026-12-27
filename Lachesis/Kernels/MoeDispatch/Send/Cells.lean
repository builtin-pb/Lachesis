import Kernels.MoeDispatch.Send.Cell

/-! # Publish one shared destination per payload

A null pointer is the agreed representation of no slot. The tenant
of column u writes it explicitly even when the lane is inactive. -/

namespace Lachesis.Dispatch.Send
open Front Lachesis.Flow
open AllReduce (sharedVec)
noncomputable section

variable {S : Launches} {C : Calls} {t : S.Thread} {allow : Record → Prop}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i j r n m z u q y : Nat}

def destWrite (t : S.Thread) (u p x : Nat) :=
  writeVec (sharedVec t.1.val t.2.1.val destName (8*u+64*p) 8 1) .weak 8 [x]

def liveCells (t : S.Thread) (C : Calls) (i j r q y u : Nat) : Actions :=
  let send := fun p => destWrite (S := S) t u p (destCell C j r q y p)
  cellFields (S := S) t.1 C (i+3) j r q 0 ++ [(i+14,send 0)] ++
  cellFields (S := S) t.1 C (i+17) j r q 1 ++ [(i+26,send 1)] ++
  cellFields (S := S) t.1 C (i+29) j r q 2 ++ [(i+38,send 2)] ++
  cellFields (S := S) t.1 C (i+41) j r q 3 ++ [(i+49,send 3)]

def nullCells (t : S.Thread) (i u : Nat) : Actions :=
  [(i+6,destWrite (S := S) t u 0 0),(i+10,destWrite (S := S) t u 1 0),
   (i+14,destWrite (S := S) t u 2 0),(i+17,destWrite (S := S) t u 3 0)]

def cells (t : S.Thread) (C : Calls) (i j r q y u : Nat) : Actions :=
  if y%2^32 < C.slots j then liveCells (S := S) t C i j r q y u
  else nullCells (S := S) t i u

def cellsEnd (i m y : Nat) := if y%2^32 < m then i+53 else i+21

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem publish (H : History S C) (hk : t.1.val/8%6 = 1) (hj : t.1.val/48 = j)
    (hr : t.1.val%8 = r) (ha : Open (S := S) t.1 allow)
    (arg : Table C j r (S.launches[t.1].ℓ.arg 1)) (hu : u < 8) (pair : pairOK q y)
    (p : T.Walk i i 201 4 (prepared (C.slots j) n r u z q y) []) :
    T.Walk i (cellsEnd i (C.slots j) y) Site.destinations 4 (block n r u z)
      (cells (S := S) t C i j r q y u) := by
  have h := H.kernel_text t hk
  let m := C.slots j
  have hm : m ≤ 16384 := (H.contract.valid.step j (hj ▸ H.contract.bound t.1)).2.1.trans
    H.contract.valid.room
  have cmp : AluOp.apply (.setp .ge 32 false) [y,m] = ind (m ≤ y%2^32) := by
    rw [a_geu,Nat.mod_eq_of_lt (by omega : m < 2^32)]
  by_cases valid : y%2^32 < C.slots j
  · have hq := ticket_ok pair hm valid
    have off : AluOp.apply (.setp .ge 32 false) [y,m] = 0 := cmp.trans (ind_zero (by omega))
    have p := p.alu (ns := [y,m]) (w := 0) h rfl rfl rfl rfl rfl off
    have p := p.alu (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl
    have p := p.branch (w := 0) h rfl rfl rfl
    have w := cell H hk hj hr ha arg hq (p := 0) (by decide) valid
      (p.resume.keep (cellStart 0 m n r u z q y) (by repeat' first | refine ⟨rfl,?_⟩ | trivial))
    have p := p.join w
    have p := p.alu (ns := [y,m]) (w := 0) h rfl rfl rfl rfl rfl off
    have p := p.alu (ns := [0,6]) (w := 0) h rfl rfl rfl rfl rfl rfl
    have p := p.alu (ns := [1024+8*u,0]) (w := 1024+8*u) h rfl rfl rfl rfl rfl
      (by rw [a_add,Nat.add_zero,Nat.mod_eq_of_lt (by omega)])
    have p := p.put (xs := [destCell C j r q y 0]) h rfl rfl
      (show some (ofInt 32 (↑(1024+8*u)+0)) = some (1024+(8*u+64*0)) from
        congrArg some (ofInt_add (by omega) (by omega)))
      rfl (H.dest_vec t hk (o := 8*u+64*0) (by omega) (by omega))
    have p := p.alu (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl
    have p := p.branch (w := 0) h rfl rfl rfl
    have w := cell H hk hj hr ha arg hq (p := 1) (by decide) valid
      (p.resume.keep (cellStart 1 m n r u z q y) (by repeat' first | refine ⟨rfl,?_⟩ | trivial))
    have p := p.join w
    have p := p.alu (ns := [y,m]) (w := 0) h rfl rfl rfl rfl rfl off
    have p := p.put (xs := [destCell C j r q y 1]) h rfl rfl
      (show some (ofInt 32 (↑(1024+8*u)+64)) = some (1024+(8*u+64*1)) from
        congrArg some (ofInt_add (by omega) (by omega)))
      rfl (H.dest_vec t hk (o := 8*u+64*1) (by omega) (by omega))
    have p := p.alu (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl
    have p := p.branch (w := 0) h rfl rfl rfl
    have w := cell H hk hj hr ha arg hq (p := 2) (by decide) valid
      (p.resume.keep (cellStart 2 m n r u z q y) (by repeat' first | refine ⟨rfl,?_⟩ | trivial))
    have p := p.join w
    have p := p.alu (ns := [y,m]) (w := 0) h rfl rfl rfl rfl rfl off
    have p := p.put (xs := [destCell C j r q y 2]) h rfl rfl
      (show some (ofInt 32 (↑(1024+8*u)+128)) = some (1024+(8*u+64*2)) from
        congrArg some (ofInt_add (by omega) (by omega)))
      rfl (H.dest_vec t hk (o := 8*u+64*2) (by omega) (by omega))
    have p := p.alu (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl
    have p := p.branch (w := 0) h rfl rfl rfl
    have w := cell H hk hj hr ha arg hq (p := 3) (by decide) valid
      (p.resume.keep (cellStart 3 m n r u z q y) (by repeat' first | refine ⟨rfl,?_⟩ | trivial))
    have p := p.join w
    have p := p.put (xs := [destCell C j r q y 3]) h rfl rfl
      (show some (ofInt 32 (↑(1024+8*u)+192)) = some (1024+(8*u+64*3)) from
        congrArg some (ofInt_add (by omega) (by omega)))
      rfl (H.dest_vec t hk (o := 8*u+64*3) (by omega) (by omega))
    have p := p.alu (ns := [0,4]) (w := 4) h rfl rfl rfl rfl rfl rfl
    have p := p.alu (ns := [0,0]) (w := 1) h rfl rfl rfl rfl rfl rfl
    have p := p.branch (w := 1) h rfl rfl rfl
    rw [ite_eq_right (by decide : (1:Nat) ≠ 0)] at p
    rw [cells,cellsEnd,ite_eq_left valid,ite_eq_left valid]
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  · have off : AluOp.apply (.setp .ge 32 false) [y,m] = 1 := cmp.trans (ind_one (by omega))
    have p := p.alu (ns := [y,m]) (w := 1) h rfl rfl rfl rfl rfl off
    have p := p.alu (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl
    have p := p.branch (w := 1) h rfl rfl rfl
    rw [ite_eq_right (by decide : (1:Nat) ≠ 0)] at p
    have p := p.alu (ns := [y,m]) (w := 1) h rfl rfl rfl rfl rfl off
    have p := p.alu (ns := [0,6]) (w := 0) h rfl rfl rfl rfl rfl rfl
    have p := p.alu (ns := [1024+8*u,0]) (w := 1024+8*u) h rfl rfl rfl rfl rfl
      (by rw [a_add,Nat.add_zero,Nat.mod_eq_of_lt (by omega)])
    have p := p.put (xs := [0]) h rfl rfl
      (show some (ofInt 32 (↑(1024+8*u)+0)) = some (1024+(8*u+64*0)) from
        congrArg some (ofInt_add (by omega) (by omega)))
      rfl (H.dest_vec t hk (o := 8*u+64*0) (by omega) (by omega))
    have p := p.alu (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl
    have p := p.branch (w := 1) h rfl rfl rfl
    rw [ite_eq_right (by decide : (1:Nat) ≠ 0)] at p
    have p := p.alu (ns := [y,m]) (w := 1) h rfl rfl rfl rfl rfl off
    have p := p.put (xs := [0]) h rfl rfl
      (show some (ofInt 32 (↑(1024+8*u)+64)) = some (1024+(8*u+64*1)) from
        congrArg some (ofInt_add (by omega) (by omega)))
      rfl (H.dest_vec t hk (o := 8*u+64*1) (by omega) (by omega))
    have p := p.alu (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl
    have p := p.branch (w := 1) h rfl rfl rfl
    rw [ite_eq_right (by decide : (1:Nat) ≠ 0)] at p
    have p := p.alu (ns := [y,m]) (w := 1) h rfl rfl rfl rfl rfl off
    have p := p.put (xs := [0]) h rfl rfl
      (show some (ofInt 32 (↑(1024+8*u)+128)) = some (1024+(8*u+64*2)) from
        congrArg some (ofInt_add (by omega) (by omega)))
      rfl (H.dest_vec t hk (o := 8*u+64*2) (by omega) (by omega))
    have p := p.alu (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl
    have p := p.branch (w := 1) h rfl rfl rfl
    rw [ite_eq_right (by decide : (1:Nat) ≠ 0)] at p
    have p := p.put (xs := [0]) h rfl rfl
      (show some (ofInt 32 (↑(1024+8*u)+192)) = some (1024+(8*u+64*3)) from
        congrArg some (ofInt_add (by omega) (by omega)))
      rfl (H.dest_vec t hk (o := 8*u+64*3) (by omega) (by omega))
    have p := p.alu (ns := [0,4]) (w := 4) h rfl rfl rfl rfl rfl rfl
    have p := p.alu (ns := [0,0]) (w := 1) h rfl rfl rfl rfl rfl rfl
    have p := p.branch (w := 1) h rfl rfl rfl
    rw [ite_eq_right (by decide : (1:Nat) ≠ 0)] at p
    rw [cells,cellsEnd,ite_eq_right valid,ite_eq_right valid]
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end
end Lachesis.Dispatch.Send
#print axioms Lachesis.Dispatch.Send.publish
