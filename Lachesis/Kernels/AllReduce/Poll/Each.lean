import Kernels.AllReduce.Poll.Flags

/-! # Testing one word on the slow path -/

namespace Lachesis.AllReduce.Poll.Stage
open Front Flow
variable {A : Input} {pc target a p extra q w : Nat}

theorem flag (s : Stage A pc A.g.count (4*q+w)) (hq : q < A.g.count) (hw : w < 4)
    (hp : pc < A.N) (lo : A.g.tmp ≤ p) (hi : p < A.g.top)
    (hc : A.line pc = check p (A.g.data+4*q+w)) :
    ∃ t : Stage A (pc+1) A.g.count (4*q+w), t.b.lookup p = some (ind (t.V q w % 2^32 ≠ 2^31)) := by
  have t := compare (A:=A) s.walk hp hc (s.regs _ hq _ hw)
  exact ⟨s.move t (by omega) (fun _ _ => lookup_ne (by omega)),lookup_head⟩

theorem skip (s : Stage A pc A.g.count (4*q+w)) (hw : w < 4) (hp : pc < A.N) (ht : pc < target)
    (hc : A.line pc = jump p target)
    (test : s.b.lookup p = some (ind (s.V q w % 2^32 ≠ 2^31))) :
    Nonempty (Stage A target A.g.count (4*q+w+1)) ∨
    Nonempty (Stage A (pc+1) A.g.count (4*q+w)) := by
  have b := s.walk.branch A.text (Nat.blt_eq.mpr hp) hc test
  split at b
  next => exact .inr ⟨s.move b (by omega) (fun _ _ => rfl)⟩
  next pass =>
    left
    refine ⟨(s.move b (by omega) (fun _ _ => rfl)).checked ?_⟩
    intro u hu v hv le lt
    have eq : 4*u+v = 4*q+w := by omega
    have he : u = q := by omega
    have he' : v = w := by omega
    subst u v
    exact ind_ne.mp pass

theorem first (s : Stage A pc A.g.count (4*q))
    (test : s.b.lookup p = some (ind (s.V q 0 % 2^32 ≠ 2^31)))
    (hq : q < A.g.count) (hp : pc+extra+3 ≤ A.N)
    (lo : A.g.tmp ≤ p) (hi : p+9+extra ≤ A.g.top)
    (h : First A.line pc (A.g.data+4*q) (A.g.ptr q) p extra) :
    Nonempty (Stage A (pc+extra+3) A.g.count (4*q+1)) := by
  have go : ∃ a, A.line (pc+extra) = jump a (pc+extra+3) ∧
      ∃ t : Stage A (pc+extra) A.g.count (4*q),
        t.b.lookup a = some (ind (t.V q 0 % 2^32 ≠ 2^31)) := by
    rcases h.test with ⟨rfl,e⟩ | ⟨rfl,e,f⟩
    · exact ⟨p,e,s,test⟩
    · exact ⟨p+7,f,s.flag (w:=0) hq (by decide) (by omega) (by omega) (by omega) e⟩
  obtain ⟨a,line,t,flag⟩ := go
  rcases t.skip (w:=0) (by decide) (by omega) (by omega) line flag with hit|step
  · exact hit
  obtain ⟨next⟩ := step
  exact next.waitReload (w:=0) hq (by decide) (by omega) (by omega) (by omega) h.wait h.reload
    (disp (next.ptr hq))

theorem later (s : Stage A pc A.g.count (4*q+w)) (hq : q < A.g.count) (hw : w < 4)
    (hp : pc+5 ≤ A.N) (lo : A.g.tmp ≤ p) (hi : p+4 ≤ A.g.top)
    (h : Later A.line pc (A.g.data+4*q) (A.g.ptr q) p w) :
    Nonempty (Stage A (pc+5) A.g.count (4*q+w+1)) := by
  obtain ⟨t,flag⟩ := s.flag hq hw (by omega) lo (by omega) h.test
  rcases t.skip hw (by omega) (by omega) h.skip flag with hit|step
  · exact hit
  obtain ⟨next⟩ := step
  have add := next.walk.alu (ns:=[A.v q,4*w]) A.text (Nat.blt_eq.mpr (by omega)) h.addr
    (by simp only [vals,opd,next.ptr hq]) rfl rfl (a_add _ _)
  let u := next.move add (by omega) (fun _ _ => lookup_ne (by omega))
  have ptr : u.b.lookup (p+1) = some ((A.v q + 4*w)%2^64) := lookup_head
  apply u.waitReload hq hw (by omega) (by omega) (by omega) h.wait h.reload
  rw [disp ptr,Nat.mod_mod]

end Lachesis.AllReduce.Poll.Stage
