import Kernels.FA4Backward.Post.Tail
import Kernels.FA4Backward.Post.Gather

/-! # The one shared load inside a row guard

The value for index zero is chosen here, after the other fifteen
indices have been gathered. -/

namespace Lachesis.Backward.Post
open Front Setup Script Lachesis.Flow

def beginPC (x : Grad) := outputReg x 441 397

structure Head (x : Grad) (line : Nat → Flow.Line) (pc d : Nat) : Prop where
  row : line pc = (none,.alu (.setp .ge 32 true) d
    [.reg (outputReg x 426 387),.reg (outputReg x 565 524)])
  skip : line (pc+1) = (some (d,true),.bra (pc+9))
  col : line (pc+2) = (none,.alu (.setp .ge 32 true) (d+1) [.reg (outputReg x 437 396),.reg 9])
  skipCol : line (pc+3) = (some (d+1,true),.bra (pc+9))
  ld : line (pc+4) = (none,.ld .weak (.sp .shared) 4 [d+2,d+3,d+4,d+5]
    (.disp (outputReg x 443 402) 32 0))
  mad : line (pc+5) = (none,.alu (.madLo 64) (d+6)
    [.reg (outputReg x 566 525),.reg 7,.reg (outputReg x 569 527)])
  shl : line (pc+6) = (none,.alu (.shl 64) (d+7) [.reg (d+6),.imm 1])
  addr : line (pc+7) = (none,.alu (.add 64) (d+8) [.reg 10,.reg (d+7)])
  st : line (pc+8) = (none,.st .weak (.sp .global) 4 (.disp (d+8) 64 0)
    (destinationSrc (d+2)))

theorem headQ : Head .q finishQ.line (beginPC .q) (stop .q) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem headKV {x : Grad} (hx : x ≠ .q) : Head x finishKV.line (beginPC x) (stop x) := by
  cases x <;> first | contradiction | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def setFirst {α : Type} (f : Nat → α) (w : α) : Nat → α
  | 0 => w
  | j+1 => f (j+1)

variable {S : Launches} {D : Setup S} {x : Grad} {t : S.Thread}
  {u : Nat → Told} {v : Nat → Pick} {b : Regs} {f : List Act} {l : List Record}
  {endLog : List Record → Prop} {line : Nat → Flow.Line} {N pc n j d m : Nat}

theorem Outputs.first (a : Outputs D x t u v b) (z : Told) (w : Pick) :
    Outputs D x t (setFirst u z) (setFirst v w) b := by
  refine ⟨a.keep,?_⟩
  intro j hj hi i h
  cases j with
  | zero => omega
  | succ => exact a.loaded _ hj hi _ h

set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

private theorem assigned (a : Outputs D x t u v b) (lt : stop x ≤ d)
    (z : Told) (w : Pick) :
    let b' := loaded b 4 [d+2,d+3,d+4,d+5] z w
    Outputs D x t (setFirst u z) (setFirst v w) b' ∧
      vals 0 b' (destinationSrc (d+2)) = some (vectorValues (setFirst u z) (setFirst v w) 0) := by
  obtain ⟨preserved,words⟩ := Gather.four b (d+2) z w
  refine ⟨(a.first z w).of_lower (fun i hi => preserved _ (by omega)),?_⟩
  have first := words 0 (by decide)
  rw [Nat.add_zero] at first
  simp only [destinationSrc,vals,opd,first,words 1 (by decide),words 2 (by decide),
    words 3 (by decide),vectorValues,pending,setFirst]

theorem Head.first_store (h : Active D x t) (tx : OfText (S.prog.env t) line N 0)
    (code : Head x line pc d) (room : pc+9 ≤ N) (lt : stop x ≤ d)
    (live : Post.row t 0 < left D x t) (a : Outputs D x t u v b)
    (values : vals 0 b (destinationSrc (d+2)) = some (vectorValues u v 0))
    (cont : ∀ b', Outputs D x t u v b' →
      (script D x t endLog).Walk t (fun _ => True) n (pc+9) m b' f
        (stored D x t 0 (vectorValues u v 0) :: l)) :
    (script D x t endLog).Walk t (fun _ => True) (n+4) (pc+5) m b (.store 0 :: f) l := by
  obtain ⟨bias',o,_,_,_,_,out,_,size⟩ := a.lookups
  have low : 10 < d := by cases x <;> simp only [stop,outputReg,reduceCtorEq,↓reduceIte] at lt <;> omega
  let e := AluOp.apply (.madLo 64) [origin D x t,width D.c x,bias D x t]
  let s := AluOp.apply (.shl 64) [e,1]
  refine Go.alu tx (Nat.blt_eq.mpr (by omega)) code.mad
    (ns:=[origin D x t,width D.c x,bias D x t]) (w:=e) (by simp [vals,opd,o,size,bias']) rfl rfl rfl ?_
  refine Go.alu tx (Nat.blt_eq.mpr (by omega)) code.shl (ns:=[e,1])
    (w:=s) (by simp [vals,opd]) rfl rfl rfl ?_
  refine Go.alu tx (Nat.blt_eq.mpr (by omega)) code.addr
    (ns:=[D.c.base (.result x),s]) ?_ rfl rfl (h.first_dest live) ?_
  · simp only [vals,opd,lookup_low (show 10 < d+7 by omega),lookup_low (show 10 < d+6 by omega),out]
    simp
  refine Script.store tx (Nat.blt_eq.mpr (by omega)) code.st (addr:=dest D x t 0) ?_
    (xs:=vectorValues u v 0) ?_ ((h.dest_access live).elems (w:=4) (n:=4) t (.inl rfl))
    rfl ⟨by decide,live,_,rfl⟩ (cont _ (((a.set (by omega)).set (by omega)).set (by omega)))
  · simp only [opd,List.lookup_cons,beq_self_eq_true,↓reduceIte,Option.map_some]
    exact congrArg some (ofInt_add (by simp) (h.dest_access live).lt)
  simpa only [destinationSrc,vals,opd,
    lookup_low (show d+2 < d+8 by omega),
    lookup_low (show d+2 < d+7 by omega),
    lookup_low (show d+2 < d+6 by omega),
    lookup_low (show d+2+1 < d+8 by omega),
    lookup_low (show d+2+1 < d+7 by omega),
    lookup_low (show d+2+1 < d+6 by omega),
    lookup_low (show d+2+2 < d+8 by omega),
    lookup_low (show d+2+2 < d+7 by omega),
    lookup_low (show d+2+2 < d+6 by omega),
    lookup_low (show d+2+3 < d+8 by omega),
    lookup_low (show d+2+3 < d+7 by omega),
    lookup_low (show d+2+3 < d+6 by omega)] using values

def leading (D : Setup S) (x : Grad) (t : S.Thread) (u : Nat → Told) (v : Nat → Pick) :=
  if Post.row t 0 < left D x t then [stored D x t 0 (vectorValues u v 0),reload t 0 (u 0)] else []

theorem Head.run (h : Active D x t) (tx : OfText (S.prog.env t) line N 0)
    (code : Head x line pc d) (room : pc+9 ≤ N) (lt : stop x ≤ d)
    (a : Outputs D x t u v b)
    (cont : ∀ (u' : Nat → Told) (v' : Nat → Pick) b', (∀ i, 0 < i → u' i = u i) →
      Outputs D x t u' v' b' →
      (script D x t endLog).Walk t (fun _ => True) n (pc+9) m b' f
        (leading D x t u' v' ++ l)) :
    (script D x t endLog).Walk t (fun _ => True) (n+9) pc m b (branch D x t 0 ++ f) l := by
  obtain ⟨_,_,rem,shared,col,y,_,cols,_⟩ := a.lookups
  have low : outputReg x 443 402 < d ∧ outputReg x 437 396 < d ∧ 9 < d := by
    cases x <;> simp only [stop,outputReg,reduceCtorEq,↓reduceIte] at lt ⊢ <;> omega
  have g := h.store_guard (by decide : 0 < 16)
  refine Go.alu tx (Nat.blt_eq.mpr (by omega)) code.row
    (ns:=[Post.row t 0,left D x t]) (by simp [vals,opd,y,rem,Post.row]) rfl rfl g.1 ?_
  by_cases live : Post.row t 0 < left D x t
  · simp only [branch,ite_eq_left live,ite_true,List.cons_append,List.nil_append]
    refine Go.past tx (Nat.blt_eq.mpr (by omega)) code.skip
      (w:=ind (left D x t ≤ Post.row t 0)) (by simp) (ind_zero (by omega)) ?_
    refine Go.alu tx (Nat.blt_eq.mpr (by omega)) code.col
      (ns:=[column t,128]) ?_ rfl rfl g.2 ?_
    · simp only [vals,opd,lookup_low low.2.1,lookup_low low.2.2,col,cols]
    refine Go.past tx (Nat.blt_eq.mpr (by omega)) code.skipCol (w:=0) (by simp) rfl ?_
    refine Script.load tx (Nat.blt_eq.mpr (by omega)) code.ld (addr:=gather t 0) ?_
      (h.gather_elems (by decide : 0 < 16)) rfl (fun z => ⟨by decide,z,rfl⟩) ?_
    · simp only [opd,lookup_low (show outputReg x 443 402 < d+1 by omega),
        lookup_low low.1,shared,Option.map_some]
      exact congrArg some (h.gather_disp (by decide : 0 < 16))
    intro z w _
    obtain ⟨a',val⟩ := assigned ((a.set (w:=ind (left D x t ≤ Post.row t 0)) lt).set
      (w:=0) (by omega : stop x ≤ d+1)) lt z w
    refine code.first_store h tx room lt live a' val ?_
    intro b' a''
    have endStep := cont _ _ _ (by intro i hi; cases i with | zero => omega | succ => rfl) a''
    rw [leading,ite_eq_left live] at endStep
    exact endStep
  rw [branch,ite_eq_right live,List.nil_append]
  refine Go.taken tx (Nat.blt_eq.mpr (by omega)) code.skip
    (w:=ind (left D x t ≤ Post.row t 0)) (by simp) (by rw [ind_one (by omega)]; decide) ?_
  have endStep := cont _ _ _ (fun _ _ => rfl) (a.set (w:=ind (left D x t ≤ Post.row t 0)) lt)
  rw [leading,ite_eq_right live,List.nil_append] at endStep
  exact endStep.mono (by omega)

end Lachesis.Backward.Post
#print axioms Lachesis.Backward.Post.Head.run
