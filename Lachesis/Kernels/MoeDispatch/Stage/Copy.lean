import Kernels.MoeDispatch.Stage.Vector

/-! # The loop and the unrolled path -/

namespace Lachesis.Dispatch.Stage
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {t : S.Thread}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 (fun _ => True))}
    {j x u : Nat}

set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

theorem upper (H : History S C) (hk : t.1.val/8%6 = 4)
    (staged : C.direct (t.1.val/48) (t.1.val%8) = false)
    (hx : x < 8*C.slots (t.1.val/48)) (hu : u < 256) (high : ¬ u < 128)
    (p : T.Walk (j+47) (j+47) 76 0 (selected C (t.1.val/48) (t.1.val%8) x u) []) :
    ∃ vs, T.Walk (j+47) (j+81) 301 0 []
      (copies t.1.val (t.1.val%8) C.capacity j x u vs) := by
  have h := H.stage_text t hk
  simp only [selected,ite_eq_right high] at p
  have p := p.alu (ns := [u,16]) (w := delta u 0) h rfl rfl rfl rfl rfl
    (by rw [a_wide (by omega) (by decide)]; unfold delta; omega)
  have p := p.alu (ns := [256,16]) (w := 4096) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [2,1]) (w := 3) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [3,3]) (w := 3) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [3]) (w := 2^32-3) h rfl rfl rfl rfl rfl rfl
  have start := p.keep (loopRegs C (t.1.val/48) (t.1.val%8) x u 0)
    (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  obtain ⟨v₀,p₀⟩ := body H hk staged hx hu high (a := 0) (j := j) (by decide) start.resume
  obtain ⟨v₁,p₁⟩ := body H hk staged hx hu high (a := 1) (j := j) (by decide) p₀.resume
  obtain ⟨v₂,p₂⟩ := body H hk staged hx hu high (a := 2) (j := j) (by decide) p₁.resume
  have p := ((start.join p₀).join p₁).join p₂
  have p := p.alu (ns := [2,3]) (w := 1) h rfl rfl rfl rfl rfl rfl
  have p := p.branch (w := 1) h rfl rfl rfl
  let vs : Nat → VectorRead := fun a => match a with | 0 => v₀ | 1 => v₁ | _ => v₂
  refine ⟨vs,?_⟩
  rw [copies,ite_eq_right high]
  exact p.keep _ trivial

theorem lower (H : History S C) (hk : t.1.val/8%6 = 4)
    (staged : C.direct (t.1.val/48) (t.1.val%8) = false)
    (hx : x < 8*C.slots (t.1.val/48)) (hu : u < 256) (low : u < 128)
    (p : T.Walk (j+47) (j+47) 90 0 (selected C (t.1.val/48) (t.1.val%8) x u) []) :
    ∃ vs, T.Walk (j+47) (j+76) 301 0 []
      (copies t.1.val (t.1.val%8) C.capacity j x u vs) := by
  let n := t.1.val/48
  let r := t.1.val%8
  let s := src C n r x
  let d := dst C r x
  have h := H.stage_text t hk
  simp only [selected,ite_eq_left low] at p
  have p := p.alu (ns := [3,3]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.branch (w := 0) h rfl rfl rfl
  obtain ⟨hs,hd,rs,rd⟩ := locations H hk staged hx hu (a := 0) (by rw [ite_eq_left low]; decide)
  have p := p.alu (ns := [delta u 0]) (w := delta u 0) h rfl rfl rfl rfl rfl
    (by rw [a_cvt]; unfold delta; omega)
  have p := p.alu (ns := [s,delta u 0]) (w := s+delta u 0) h rfl rfl rfl rfl rfl
    (by rw [a_add]; exact Nat.mod_eq_of_lt hs)
  obtain ⟨z,c,p⟩ := p.read4 h rfl rfl
    (show some (ofInt 64 (↑(s+delta u 0)+0)) = some (s+delta u 0) from
      congrArg some (ofInt_add (by omega) hs)) rs
  let v0 : VectorRead := ⟨z,c⟩
  have p := p.alu (ns := [d,delta u 0]) (w := d+delta u 0) h rfl rfl rfl rfl rfl
    (by rw [a_add]; exact Nat.mod_eq_of_lt hd)
  have p := p.put (xs := [v0.get 0,v0.get 1,v0.get 2,v0.get 3]) h rfl rfl
    (show some (ofInt 64 (↑(d+delta u 0)+0)) = some (d+delta u 0) from
      congrArg some (ofInt_add (by omega) hd)) rfl rd
  have p := p.alu (ns := [delta u 0,4096]) (w := delta u 1) h rfl rfl rfl rfl rfl
    (by rw [a_add]; unfold delta; omega)
  obtain ⟨hs,hd,rs,rd⟩ := locations H hk staged hx hu (a := 1) (by rw [ite_eq_left low]; decide)
  have p := p.alu (ns := [delta u 1]) (w := delta u 1) h rfl rfl rfl rfl rfl
    (by rw [a_cvt]; unfold delta; omega)
  have p := p.alu (ns := [s,delta u 1]) (w := s+delta u 1) h rfl rfl rfl rfl rfl
    (by rw [a_add]; exact Nat.mod_eq_of_lt hs)
  obtain ⟨z,c,p⟩ := p.read4 h rfl rfl
    (show some (ofInt 64 (↑(s+delta u 1)+0)) = some (s+delta u 1) from
      congrArg some (ofInt_add (by omega) hs)) rs
  let v1 : VectorRead := ⟨z,c⟩
  have p := p.alu (ns := [d,delta u 1]) (w := d+delta u 1) h rfl rfl rfl rfl rfl
    (by rw [a_add]; exact Nat.mod_eq_of_lt hd)
  have p := p.put (xs := [v1.get 0,v1.get 1,v1.get 2,v1.get 3]) h rfl rfl
    (show some (ofInt 64 (↑(d+delta u 1)+0)) = some (d+delta u 1) from
      congrArg some (ofInt_add (by omega) hd)) rfl rd
  have p := p.alu (ns := [delta u 1,4096]) (w := delta u 2) h rfl rfl rfl rfl rfl
    (by rw [a_add]; unfold delta; omega)
  obtain ⟨hs,hd,rs,rd⟩ := locations H hk staged hx hu (a := 2) (by rw [ite_eq_left low]; decide)
  have p := p.alu (ns := [delta u 2]) (w := delta u 2) h rfl rfl rfl rfl rfl
    (by rw [a_cvt]; unfold delta; omega)
  have p := p.alu (ns := [s,delta u 2]) (w := s+delta u 2) h rfl rfl rfl rfl rfl
    (by rw [a_add]; exact Nat.mod_eq_of_lt hs)
  obtain ⟨z,c,p⟩ := p.read4 h rfl rfl
    (show some (ofInt 64 (↑(s+delta u 2)+0)) = some (s+delta u 2) from
      congrArg some (ofInt_add (by omega) hs)) rs
  let v2 : VectorRead := ⟨z,c⟩
  have p := p.alu (ns := [d,delta u 2]) (w := d+delta u 2) h rfl rfl rfl rfl rfl
    (by rw [a_add]; exact Nat.mod_eq_of_lt hd)
  have p := p.put (xs := [v2.get 0,v2.get 1,v2.get 2,v2.get 3]) h rfl rfl
    (show some (ofInt 64 (↑(d+delta u 2)+0)) = some (d+delta u 2) from
      congrArg some (ofInt_add (by omega) hd)) rfl rd
  have p := p.alu (ns := [delta u 2,4096]) (w := delta u 3) h rfl rfl rfl rfl rfl
    (by rw [a_add]; unfold delta; omega)
  obtain ⟨hs,hd,rs,rd⟩ := locations H hk staged hx hu (a := 3) (by rw [ite_eq_left low]; decide)
  have p := p.alu (ns := [delta u 3]) (w := delta u 3) h rfl rfl rfl rfl rfl
    (by rw [a_cvt]; unfold delta; omega)
  have p := p.alu (ns := [s,delta u 3]) (w := s+delta u 3) h rfl rfl rfl rfl rfl
    (by rw [a_add]; exact Nat.mod_eq_of_lt hs)
  obtain ⟨z,c,p⟩ := p.read4 h rfl rfl
    (show some (ofInt 64 (↑(s+delta u 3)+0)) = some (s+delta u 3) from
      congrArg some (ofInt_add (by omega) hs)) rs
  let v3 : VectorRead := ⟨z,c⟩
  have p := p.alu (ns := [d,delta u 3]) (w := d+delta u 3) h rfl rfl rfl rfl rfl
    (by rw [a_add]; exact Nat.mod_eq_of_lt hd)
  have p := p.put (xs := [v3.get 0,v3.get 1,v3.get 2,v3.get 3]) h rfl rfl
    (show some (ofInt 64 (↑(d+delta u 3)+0)) = some (d+delta u 3) from
      congrArg some (ofInt_add (by omega) hd)) rfl rd
  have p := p.alu (ns := [delta u 3,4096]) (w := delta u 4) h rfl rfl rfl rfl rfl
    (by rw [a_add]; unfold delta; omega)
  have p := p.alu (ns := [delta u 4,rowBytes]) (w := 0) h rfl rfl rfl rfl rfl
    (by rw [a_lts,positive32 (by unfold delta; omega),positive32 (by decide)]
        exact ind_zero (by unfold delta rowBytes; omega))
  have p := p.branch (w := 0) h rfl rfl rfl
  have p := p.jump h rfl rfl
  let vs : Nat → VectorRead := fun a => match a with | 0 => v0 | 1 => v1 | 2 => v2 | _ => v3
  refine ⟨vs,?_⟩
  simp only [copies,copy,readAt,ite_eq_left low]
  exact p.keep _ trivial

end Lachesis.Dispatch.Stage
