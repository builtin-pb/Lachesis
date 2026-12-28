import Kernels.FA4Backward.Main.Segment

/-! # Reading back the data path

The integer and floating point instructions in these intervals have
register or immediate operands. The launch-specific shared-memory
window is immaterial to their values. -/

namespace Lachesis.Backward.Main.Segment
open Front Lachesis.Flow
open FA4Causal (look)

variable {z : State} {e : Env Nat Place} {p q r : Nat}

def word (z : State) (x : Nat) : Nat := (z.regs x).getD 0

theorem word_eq {b : Regs} {v : Nat} (hk : Knows z b) (h : b.lookup r = some v) :
    word z r = v := by rw [word,hk h]; rfl

private def direct : Src Nat → Bool
  | .shared _ => false
  | _ => true

private def normal : Instr Nat → Bool
  | .alu _ _ as | .approx _ _ _ as => as.all direct
  | .unpack _ _ a => direct a
  | _ => true

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
private theorem instructions :
    (List.range' 1701 (2674-1701)).all (fun p => normal (backward.line p).2) = true :=
  by decide +kernel

private theorem no_window (a : 1701 ≤ p) (b : p < 2674) :
    normal (backward.line p).2 = true :=
  List.all_eq_true.mp instructions p (List.mem_range'_1.mpr (by omega))

private theorem get {x : Src Nat} {v : Nat} (d : direct x = true)
    (h : z.val e x = some v) : look [] (word z) x = v := by
  cases x with
  | reg r => change z.regs r = some v at h; change word z r = v; rw [word,h]; rfl
  | imm n => exact Option.some.inj h
  | shared => cases d
  | disp r w j =>
    cases h' : z.regs r <;> simp [TState.val,h',look,word] at h ⊢
    exact h

private theorem getList : ∀ {xs : List (Src Nat)} {ns : List Nat}, xs.all direct = true →
    xs.mapM (z.val e) = some ns → xs.map (look [] (word z)) = ns
  | [],_,_,h => by cases h; rfl
  | a::xs,_,d,h => by
    simp only [List.all_cons,Bool.and_eq_true] at d
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨v,hv,vs,hvs,rfl⟩ := h
    rw [List.map_cons,get d.1 hv,getList d.2 hvs]

def Values (e : Env Nat Place) (z : State) (p q : Nat) : Prop :=
  ∀ i, p ≤ i → i < q → Left e z (backward.line i).2

theorem Values.alu (h : Values e z p q) (lo : 1701 ≤ p) (hi : q ≤ 2674)
    (i : Nat) (a : p ≤ i) (b : i < q) (o : AluOp) (d : Reg) (xs : List (Src Reg))
    (hc : backward.line i = (none,.alu o d xs)) :
    o.gives (xs.map (look [] (word z))) (word z d) = true := by
  have hn := no_window (p:=i) (by omega) (by omega)
  specialize h i a b
  rw [hc] at hn h
  obtain ⟨ns,v,hv,w,eq⟩ := h
  rw [getList (xs:=xs) hn hv,word,w]
  exact eq

theorem Values.unpack (h : Values e z p q)
    (i : Nat) (a : p ≤ i) (b : i < q) (x y r : Reg)
    (hc : backward.line i = (none,.unpack 32 [x,y] (.reg r))) :
    word z x = bits (word z r) 0 32 ∧ word z y = bits (word z r) 32 32 := by
  specialize h i a b
  rw [hc] at h
  obtain ⟨v,hv,hx,hy⟩ := h
  change z.regs r = some v at hv
  simp [word,hv,hx,hy]

theorem Values.ex2 (h : Values e z p q)
    (i : Nat) (a : p ≤ i) (b : i < q) (d r : Reg)
    (hc : backward.line i = (none,.approx .ex2 true d [.reg r])) :
    Float.Holds .ex2 true [word z r] (word z d) := by
  specialize h i a b
  rw [hc] at h
  obtain ⟨ns,v,hv,w,eq⟩ := h
  rw [← getList (xs:=[.reg r]) rfl hv] at eq
  rw [show word z d = v by rw [word,w]; rfl]
  exact eq

end Lachesis.Backward.Main.Segment
#print axioms Lachesis.Backward.Main.Segment.Values.ex2
