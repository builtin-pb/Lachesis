import Kernels.MoeDispatch.Stage.Vector

/-! # Four loads, then four stores and the branch to the meeting -/

namespace Lachesis.Dispatch.Stage
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {t : S.Thread}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 (fun _ => True))}
    {i x u : Nat}

set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

theorem copy (H : History S C) (hk : t.1.val/8%6 = 4)
    (staged : C.direct (t.1.val/48) (t.1.val%8) = false)
    (hx : x < 8*C.slots (t.1.val/48)) (hu : u < 224)
    (p : T.Walk (i+58) (i+58) 58 0 (selected C (t.1.val/48) (t.1.val%8) x u) []) :
    ∃ vs, T.Walk (i+58) (i+72) Site.stageBarrier 0 [(2,u)]
      (copies t.1.val (t.1.val%8) C.capacity i x u vs) := by
  let n := t.1.val/48
  let r := t.1.val%8
  let s := src C n r x
  let d := dst C r x
  have h := H.stage_text t hk
  have p := p.alu (ns := [u,16]) (w := 16*u) h rfl rfl rfl rfl rfl
    (by rw [a_wide (by omega) (by decide)]; omega)
  obtain ⟨hs0,hd0,rs0,rd0⟩ := locations H hk staged hx hu (a := 0) (by decide)
  obtain ⟨hs1,hd1,rs1,rd1⟩ := locations H hk staged hx hu (a := 1) (by decide)
  obtain ⟨hs2,hd2,rs2,rd2⟩ := locations H hk staged hx hu (a := 2) (by decide)
  obtain ⟨hs3,hd3,rs3,rd3⟩ := locations H hk staged hx hu (a := 3) (by decide)
  have p := p.alu (ns := [s,16*u]) (w := s+16*u) h rfl rfl rfl rfl rfl
    (by rw [a_add]; exact Nat.mod_eq_of_lt hs0)
  obtain ⟨z,c,p⟩ := p.read4 h rfl rfl
    (show some (ofInt 64 (↑(s+16*u)+0)) = some (s+16*u+0) from
      congrArg some (ofInt_add (by omega) hs0)) rs0
  let v0 : VectorRead := ⟨z,c⟩
  obtain ⟨z,c,p⟩ := p.read4 h rfl rfl
    (show some (ofInt 64 (↑(s+16*u)+3584)) = some (s+16*u+3584) from
      congrArg some (ofInt_add (by omega) hs1)) rs1
  let v1 : VectorRead := ⟨z,c⟩
  obtain ⟨z,c,p⟩ := p.read4 h rfl rfl
    (show some (ofInt 64 (↑(s+16*u)+7168)) = some (s+16*u+7168) from
      congrArg some (ofInt_add (by omega) hs2)) rs2
  let v2 : VectorRead := ⟨z,c⟩
  obtain ⟨z,c,p⟩ := p.read4 h rfl rfl
    (show some (ofInt 64 (↑(s+16*u)+10752)) = some (s+16*u+10752) from
      congrArg some (ofInt_add (by omega) hs3)) rs3
  let v3 : VectorRead := ⟨z,c⟩
  have p := p.alu (ns := [d,16*u]) (w := d+16*u) h rfl rfl rfl rfl rfl
    (by rw [a_add]; exact Nat.mod_eq_of_lt hd0)
  have p := p.put (xs := [v0.get 0,v0.get 1,v0.get 2,v0.get 3]) h rfl rfl
    (show some (ofInt 64 (↑(d+16*u)+0)) = some (d+16*u+0) from
      congrArg some (ofInt_add (by omega) hd0)) rfl rd0
  have p := p.put (xs := [v1.get 0,v1.get 1,v1.get 2,v1.get 3]) h rfl rfl
    (show some (ofInt 64 (↑(d+16*u)+3584)) = some (d+16*u+3584) from
      congrArg some (ofInt_add (by omega) hd1)) rfl rd1
  have p := p.put (xs := [v2.get 0,v2.get 1,v2.get 2,v2.get 3]) h rfl rfl
    (show some (ofInt 64 (↑(d+16*u)+7168)) = some (d+16*u+7168) from
      congrArg some (ofInt_add (by omega) hd2)) rfl rd2
  have p := p.put (xs := [v3.get 0,v3.get 1,v3.get 2,v3.get 3]) h rfl rfl
    (show some (ofInt 64 (↑(d+16*u)+10752)) = some (d+16*u+10752) from
      congrArg some (ofInt_add (by omega) hd3)) rfl rd3
  have p := p.jump h rfl rfl
  have step := H.contract.valid.step n (H.contract.bound t.1)
  have cap := H.contract.valid.room
  have size : 8*C.slots n < 2^31 := by omega
  have ne : C.slots n ≠ 0 := by omega
  have p := p.alu (ns := [8*C.slots n,0]) (w := 0) h rfl rfl rfl rfl rfl
    (by simp [AluOp.apply,Cmp.on,Cmp.test,positive32 size,positive32 (v := 0) (by decide),ne])
  have p := p.branch (w := 0) h rfl rfl rfl
  let vs : Nat → VectorRead := fun a => match a with | 0 => v0 | 1 => v1 | 2 => v2 | _ => v3
  exact ⟨vs,p.keep _ ⟨rfl,trivial⟩⟩

end Lachesis.Dispatch.Stage
