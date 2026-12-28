import Kernels.FA4Backward.Post.Permute
import Kernels.FA4Backward.Post.Actions

/-! # Scatter sixteen groups of eight converted elements

For Q the two halves have distinct address registers. K and V reuse
eight addresses with a displacement for the second half. Up to the
displacement the same five instructions write a vector. -/

namespace Lachesis.Backward.Post
open Front Setup Script Lachesis.Flow
namespace Scatter
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {x : Grad} {t : S.Thread} {A : Type}
  {p : Script A} {K : State → Prop} {f : List Act} {l : List Record} {line : Nat → Flow.Line}
  {N pc n j d a g k : Nat} {b b' tail : Regs} {r : Nat → Nat} {endLog : List Record → Prop}

def sources (d j : Nat) : List (Src Reg) :=
  [.reg (d+320-3*(4*j)),.reg (d+320-3*(4*j+1)),.reg (d+320-3*(4*j+2)),.reg (d+320-3*(4*j+3))]

structure Lines (line : Nat → Flow.Line) (N pc d a g k : Nat) : Prop where
  room : pc+5*k ≤ N
  range : k ≤ 16
  low : d+320 < g
  base : a < g
  addr : ∀ j < k, line (pc+5*j-1) =
    (none,.alu (.add 32) (g+4*j-1) [.reg a,.imm (16*(j%8)+16384*(j/8))]) ∨ j = 0
  perm : ∀ j < k, Permutes line (pc+5*j) (g+4*j) (if j = 0 then a else g+4*j-1)
  st : ∀ j < k, line (pc+5*j+3) =
    (none,.st .weak (.sp .shared) 4 (.disp (g+4*j+2) 32 0) (sources d j))

theorem query : Lines finishQ.line 602 260 42 31 363 16 := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,?_⟩
  · intro j hj
    cases j with
    | zero => exact .inr rfl
    | succ j => have jlt : j < 15 := by omega
                interval_cases j <;> exact .inl rfl
  · intro j hj; interval_cases j <;> exact ⟨rfl,rfl,rfl⟩
  intro j hj; interval_cases j <;> rfl

theorem key : Lines finishKV.line 558 253 33 355 356 8 := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,?_⟩
  · intro j hj
    cases j with
    | zero => exact .inr rfl
    | succ j => have jlt : j < 7 := by omega
                interval_cases j <;> exact .inl rfl
  · intro j hj; interval_cases j <;> exact ⟨rfl,rfl,rfl⟩
  intro j hj; interval_cases j <;> rfl

structure Held (t : S.Thread) (r : Nat → Nat) (d a g : Nat) (tail b : Regs) (k : Nat) : Prop where
  base : b.lookup a = some (base t)
  below : Below (d+321) (converted d r ++ tail) b
  ptr : ∀ i < k, b.lookup (g+4*i+2) = some (bank (tid t) i)

theorem Held.values (h : Held t r d a g tail b k) (hj : j < 16) :
    vals 0 b (sources d j) = some (quartet r j) := by
  have atWord (i : Nat) (hi : i < 4) : b.lookup (d+320-3*(4*j+i)) = some (r (4*j+i)) := by
    rw [h.below _ (by omega),converted_lookup d r tail (by omega : 4*j+i < 64)]
  have zero := atWord 0 (by decide)
  simp only [Nat.add_zero] at zero
  simp only [sources,vals,opd,zero,atWord 1 (by decide),atWord 2 (by decide),atWord 3 (by decide),quartet]

theorem Held.resume (h : Held t r d a g tail b k)
    (lo : ∀ z ∈ tail, z.1 < d)
    (cont : (script D x t endLog).Walk t (fun _ => True) n pc 1 tail f l) :
    (script D x t endLog).Walk t (fun _ => True) n pc 1 b f l := by
  apply Below.keep (d:=d) _ lo cont
  intro j hj
  rw [h.below _ (by omega),converted_below _ _ _ (by omega)]

theorem log_step (x : Grad) (t : S.Thread) (r : Nat → Nat) (j : Nat) :
    spillLog x t r (j+1) ++ l = spillRecord x t j r :: (spillLog x t r j ++ l) := by
  simp [spillLog,List.range_succ]

theorem Held.update (h : Held t r d a g tail b j) (lines : Lines line N pc d a g k)
    (lo : Below (g+4*j) b b')
    (this : b'.lookup (g+4*j+2) = some (bank (tid t) j)) :
    Held t r d a g tail b' (j+1) := by
  have ha := lines.base
  have hd := lines.low
  refine ⟨(lo a (by omega)).trans h.base,?_,?_⟩
  · intro v hv
    exact (lo v (by omega)).trans (h.below v hv)
  intro i hi
  rcases (Nat.le_of_lt_succ hi).lt_or_eq with lt|eq
  · exact (lo _ (by omega)).trans (h.ptr i lt)
  exact eq.symm ▸ this

theorem write (tx : OfText (S.prog.env t) line N 0) (h : Active D x t)
    (lineAt : line pc = (none,.st .weak (.sp .shared) 4 (.disp a 32 (k : Int)) (sources d j)))
    (lt : pc < N) (hj : j < 16)
    (ha : (b.lookup a).map (fun v => ofInt 32 ((v : Int)+(k : Int))) = some (scatter x t j))
    (hv : vals 0 b (sources d j) = some (quartet r j))
    (cont : (script D x t endLog).Walk t (fun _ => True) n (pc+1) 1 b f (spillLog x t r (j+1) ++ l)) :
    (script D x t endLog).Walk t (fun _ => True) (n+1) pc 1 b (.spill j :: f)
      (spillLog x t r j ++ l) := by
  rw [log_step] at cont
  exact Script.store tx (Nat.blt_eq.mpr lt) lineAt (addr:=scatter x t j) ha hv
    (h.scatter_elems hj) rfl ⟨hj,r,rfl⟩ cont

private theorem vector (h : Active D x t) (tx : OfText (S.prog.env t) line N 0)
    (code : Lines line N pc d a g k) (held : Held t r d a g tail b j)
    (hj : j < k)
    (ptr : b.lookup (if j = 0 then a else g+4*j-1) = some (plain (tid t) j))
    (cont : ∀ b', Held t r d a g tail b' (j+1) →
      (script D x t endLog).Walk t (fun _ => True) n (pc+5*j+4) 1 b' f
        (spillLog x t r (j+1) ++ l)) :
    (script D x t endLog).Walk t (fun _ => True) (n+4) (pc+5*j) 1 b (.spill j :: f)
      (spillLog x t r j ++ l) := by
  have bound := code.room
  have low := code.base
  have hi := hj.trans_le code.range
  refine permute tx (by omega) (code.perm j hj) (by split <;> omega) ptr
    h.bounds.1 hi ?_
  intro z hz eq
  have keep := held.update code hz eq
  refine write (k:=0) tx h (code.st j hj) (by omega) hi ?_ (keep.values hi) (cont _ keep)
  have lim := bank_range h.bounds.1 hi
  rw [eq,scatter_eq]
  change some (ofInt 32 ((bank (tid t) j : Int) + (0 : Nat))) = _
  exact congrArg some (ofInt_add (by simp) (by omega))

private theorem add (h : Active D x t) (tx : OfText (S.prog.env t) line N 0)
    (code : Lines line N pc d a g k) (held : Held t r d a g tail b j)
    (pos : 0 < j) (hj : j < k)
    (cont : ∀ b', Held t r d a g tail b' (j+1) →
      (script D x t endLog).Walk t (fun _ => True) n (pc+5*j+4) 1 b' f
        (spillLog x t r (j+1) ++ l)) :
    (script D x t endLog).Walk t (fun _ => True) (n+5) (pc+5*j-1) 1 b (.spill j :: f)
      (spillLog x t r j ++ l) := by
  have bound := code.room
  have low := code.base
  have top := code.low
  refine Go.alu tx (Nat.blt_eq.mpr (by omega)) ((code.addr j hj).resolve_right pos.ne')
    (ns:=[base t,16*(j%8)+16384*(j/8)]) (by simp [vals,opd,held.base])
    rfl rfl (h.scatter_add (hj.trans_le code.range)) ?_
  rw [Nat.sub_add_cancel (by omega)]
  refine vector h tx code ?_ hj ?_ cont
  · refine ⟨(lookup_low (by omega)).trans held.base,?_,?_⟩
    · intro i hi
      exact (lookup_low (by omega)).trans (held.below i hi)
    intro i hi
    exact (lookup_low (by omega)).trans (held.ptr i hi)
  simp [pos.ne']

theorem run (h : Active D x t) (tx : OfText (S.prog.env t) line N 0)
    (code : Lines line N pc d a g k) (held : Held t r d a g tail b 0)
    (hj : j ≤ k) (pos : 0 < j)
    (cont : ∀ b', Held t r d a g tail b' j →
      (script D x t endLog).Walk t (fun _ => True) n (pc+5*j-1) 1 b' f
        (spillLog x t r j ++ l)) :
    (script D x t endLog).Walk t (fun _ => True) (n+(5*j-1)) pc 1 b
      ((List.range j).map Act.spill ++ f) l := by
  induction j, pos using Nat.le_induction generalizing n f with
  | base =>
    have last : pc+5*1-1 = pc+4 := by omega
    rw [last] at cont
    exact vector (j:=0) (l:=l) h tx code held hj (by
      change b.lookup a = some (plain (tid t) 0)
      simpa [base,plain] using held.base) cont
  | succ j pos ih =>
    rw [List.range_succ,List.map_append,List.append_assoc,
      show n+(5*(j+1)-1) = n+5+(5*j-1) by omega]
    refine ih (n:=n+5) (f:=Act.spill j :: f) (by omega) ?_
    intro z hz
    rw [show pc+5*(j+1)-1 = pc+5*j+4 by omega] at cont
    exact add h tx code hz pos hj cont

end Scatter
end Lachesis.Backward.Post
#print axioms Lachesis.Backward.Post.Scatter.run
