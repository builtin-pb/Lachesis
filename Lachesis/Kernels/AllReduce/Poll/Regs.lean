import Kernels.AllReduce.Poll.State

/-! # The registers returned to the surrounding walk -/

namespace Lachesis.AllReduce.Poll
open Front Flow

def outRegs (d n : Nat) (V : Values) : Regs :=
  (List.range (4*n)).map fun i => (d+i,V (i/4) (i%4))

def pushOutRegs (V : Values) := outRegs 136 8 V

def normOutRegs (V : Nat → Nat) := outRegs 68 1 (fun _ => V)

variable {V : Values} {saved : Regs} {x v d n q w : Nat}

private theorem lookup (hq : q < n) (hw : w < 4) :
    (outRegs d n V ++ saved).lookup (d+4*q+w) = some (V q w) := by
  unfold outRegs
  have mem : 4*q+w ∈ List.range (4*n) := List.mem_range.mpr (by omega)
  generalize List.range (4*n) = l at *
  induction l with
  | nil => contradiction
  | cons a l ih =>
    simp only [List.map_cons,List.cons_append,List.lookup_cons]
    split
    next eq =>
      have := beq_iff_eq.mp eq
      rw [show a/4 = q by omega, show a%4 = w by omega]
    next ne => exact ih ((List.mem_cons.mp mem).resolve_left fun e => Bool.eq_false_iff.mp ne (beq_iff_eq.mpr (by omega)))

private theorem kept (lo : x < d ∨ d+4*n ≤ x) (hit : saved.lookup x = some v) :
    (outRegs d n V ++ saved).lookup x = some v := by
  unfold outRegs
  have mem : ∀ a ∈ List.range (4*n), a < 4*n := fun _ h => List.mem_range.mp h
  generalize List.range (4*n) = l at *
  induction l with
  | nil => exact hit
  | cons a l ih =>
    have := mem a List.mem_cons_self
    rw [List.map_cons,List.cons_append,lookup_ne (by omega)]
    exact ih (fun _ h => mem _ (List.mem_cons_of_mem _ h))

theorem push_lookup (hq : q < 8) (hw : w < 4) :
    (pushOutRegs V ++ saved).lookup (136+4*q+w) = some (V q w) := lookup hq hw

theorem push_kept (lo : x < 136) (hit : saved.lookup x = some v) :
    (pushOutRegs V ++ saved).lookup x = some v := kept (.inl lo) hit

theorem norm_lookup {U : Nat → Nat} (hw : w < 4) :
    (normOutRegs U ++ saved).lookup (68+w) = some (U w) :=
  lookup (q:=0) (n:=1) (d:=68) (V:=fun _ => U) (by decide) hw

theorem norm_kept {U : Nat → Nat} (lo : x < 68) (hit : saved.lookup x = some v) :
    (normOutRegs U ++ saved).lookup x = some v := kept (.inl lo) hit

private theorem keeps {a b : Regs} :
    Keeps a b ↔ ∀ z ∈ b, a.lookup z.1 = some z.2 := by
  induction b with
  | nil => simp [Keeps]
  | cons h b ih =>
    change (_ ∧ Keeps a b) ↔ _
    simp only [List.forall_mem_cons,ih]

theorem Stage.out {A : Input} {pc k : Nat} (s : Stage A pc A.g.count k)
    (hs : Keeps A.bank saved)
    (safe : ∀ z ∈ saved, z.1 < A.g.data ∨ A.g.top ≤ z.1) :
    Keeps s.b (outRegs A.g.data A.g.count s.V ++ saved) := by
  apply keeps.mpr
  intro z hz
  rcases List.mem_append.mp hz with h|h
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp hi
    have p := s.regs (i/4) (by omega) (i%4) (by omega)
    rw [show A.g.data + 4*(i/4) + i%4 = A.g.data + i by omega] at p
    exact p
  · exact (s.saved _ (safe _ h)).trans (keeps.mp hs z h)

end Lachesis.AllReduce.Poll
