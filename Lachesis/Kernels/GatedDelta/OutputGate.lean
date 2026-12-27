import Kernels.GatedDelta.OutputScan
import Kernels.GatedDelta.HostBuffers

/-! # A lane's two gates of one chunk

The text tests each row against the prompt's end, except in a chunk that
another chunk with rows follows. -/

namespace Lachesis.GatedDelta
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m pc : Nat} {b : Regs}

/-- Registers from `bound` on, written since the registers were `b`. -/
inductive Above (bound : Nat) (b : Regs) : Regs → Prop
  | base : Above bound b b
  | cons {x : Nat × Nat} {l : Regs} (hx : Nat.ble bound x.1 = true) (hl : Above bound b l) : Above bound b (x::l)

theorem Walk.settle {e : Env Nat Loc} {bound : Nat} {keep L : Regs} {q : Tree} (cont : Walk e n pc m (keep ++ b) q)
    (low : b.all (fun z => z.1 < bound) = true) (up : Above bound b L) (saved : Keeps L keep) : Walk e n pc m L q := by
  suffices ∃ cut, (L.take cut).all (fun z => bound ≤ z.1) = true ∧ L.drop cut = b by
    obtain ⟨cut,high,tail⟩ := this
    exact Walk.select cut bound cont low high tail saved
  clear saved
  induction up with
  | base => exact ⟨0,rfl,rfl⟩
  | cons hx _ ih =>
    obtain ⟨cut,high,tail⟩ := ih
    exact ⟨cut+1,by rw [List.take_succ_cons,List.all_cons,high,Bool.and_true]; exact decide_eq_true (Nat.le_of_ble_eq_true hx),tail⟩

macro "above" : tactic => `(tactic| repeat first | exact .base | refine .cons rfl ?_)

private theorem digits {f : Nat → Nat} (h : ∀ j, f j < 256) (n : Nat) : ((List.range n).map fun j => f j * 256^j).sum < 256^n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,pow_succ]
    have := Nat.mul_le_mul_right (256^n) (Nat.le_of_lt_succ (h n))
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega

private theorem found {α : Type} {F : α → Nat} {C : Nat} (pos : 0 < C) (h : ∀ x, F x < C) (o : Option α) : (o.map F).getD 0 < C := by
  cases o <;> [exact pos; exact h _]

theorem word_lt (a : Nat) : k.word a < 2^32 := by
  rw [show 2^32 = 256^4 by norm_num]
  exact found (by positivity) (fun A => digits (fun j => found (by decide) (fun x : Fin 256 => x.isLt) _) 4) _

namespace Output

theorem lane (t : Thread k) : AluOp.apply (.and 32) [AluOp.apply .mov [t.2.val],31] = ln t := by
  rw [a_mov]; exact (a_low (x := t.2.val) (y := 31) (w := 32) (k := 5) rfl (by decide))

/-- A row's place, from the row's number times 32 or its two parts. -/
def Row (r x : Nat) : Prop :=
  x = AluOp.apply (.cvt 64 32 true) [AluOp.apply (.shl 32) [r,5]] ∨
  (∃ a j, r = a+j ∧ x = AluOp.apply (.mulWide 32 true) [AluOp.apply (.add 32) [a,j],32]) ∨
  ∃ a, r = a+256 ∧ x = AluOp.apply (.cvt 64 32 true) [AluOp.apply (.add 32) [32*a,8192]]

theorem Row.eq {r x : Nat} (h : Row r x) (lt : r < 2^26) : x = 32*r := by
  have cvt {y : Nat} (hy : y < 2^31) : AluOp.apply (.cvt 64 32 true) [y] = y := by
    change ofInt 64 (toInt 32 y) = _
    rw [signed_nat hy,ofInt_nat (hy.trans (Nat.pow_lt_pow_right (by decide) (by decide)))]
  rcases h with e | ⟨a,j,h,e⟩ | ⟨a,h,e⟩ <;> rw [e]
  · rw [a_shl (P := 32) rfl,Nat.mod_eq_of_lt (by omega),cvt (by omega),Nat.mul_comm]
  · rw [a_add,Nat.mod_eq_of_lt (by omega),mulWide32 true (by omega) (by decide),h,Nat.mul_comm]
  · rw [a_add,Nat.mod_eq_of_lt (by omega),cvt (by omega)]; omega

/-- A head's number, plain or put together from its halves. -/
def Head (h x : Nat) : Prop := x = h ∨ x = AluOp.apply (.add 32) [AluOp.apply (.shl 32) [h/2,1],h%2]

theorem Head.eq {h x : Nat} (hx : Head h x) (lt : h < 32) : x = h := by
  rcases hx with rfl | rfl
  · rfl
  · rw [a_shl (P := 2) rfl,a_add]; omega

/-- The address of one row's number for one head, as every copy of the text computes it. -/
def address (A H X L : Nat) : Nat :=
  AluOp.apply (.add 64) [AluOp.apply (.add 64) [A,AluOp.apply (.mulWide 32 true) [H,4]],
    AluOp.apply (.shl 64) [AluOp.apply (.add 64) [X,AluOp.apply (.mulWide 32 false) [L,32]],2]]

theorem addressed (h : Setup k d) {x : Arr} (hx : x = .gate ∨ x = .beta) {H X L r hd j : Nat} (hH : Head hd H) (hX : Row r X)
    (hL : L = ln t) (lt : hd < 32) (hr : r + ln t + j < T k) :
    ofInt 64 ((address (x.addr k) H X L : Int) + (128*j : Nat)) = x.addr k + 4*(32*(r+ln t+j)+hd) := by
  have big := h.below x
  have hs : x.size k = T k * 128 := by rcases hx with rfl | rfl <;> rfl
  have := h.total_le
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  rw [hs] at big
  unfold address
  rw [hX.eq (by omega),hH.eq lt,hL,mulWide32 true (by omega) (by decide),mulWide32 false (by omega) (by decide),a_add,a_add,a_add,
    a_shl (P := 4) rfl,← Nat.cast_add,ofInt_nat (by omega)]
  omega

theorem numbers (h : Setup k d) (t : Thread k) {x : Arr} (hx : x = .gate ∨ x = .beta) {r hd : Nat} (lt : hd < 32) (hr : r < T k) :
    (env k d t).elems (.sp .global) 4 1 (x.addr k + 4*(32*r+hd)) = some [gl k (x.addr k + 4*(32*r+hd)) 4] := by
  have ha : 4 ∣ x.addr k := (show 4 ∣ x.align by rcases hx with rfl | rfl <;> decide).trans (h.host.aligned x)
  have hs : x.size k = T k * 128 := by rcases hx with rfl | rfl <;> rfl
  rw [Env.elems_one,h.glBytes t (h.buffer x) (by omega) (by omega) (by decide) (by decide) (by omega)]
  rfl

theorem Row.first {a j : Nat} (h : 64*j = 0) : Row (a+64*j) (AluOp.apply (.cvt 64 32 true) [AluOp.apply (.shl 32) [a,5]]) :=
  .inl (by rw [h,Nat.add_zero])
theorem Row.early {a j b : Nat} (h : 64*j = b) : Row (a+64*j) (AluOp.apply (.mulWide 32 true) [AluOp.apply (.add 32) [a,b],32]) :=
  .inr (.inl ⟨a,b,by rw [h],rfl⟩)
theorem Row.late {a j : Nat} (h : 4 ≤ j) :
    Row (a+64*j) (AluOp.apply (.cvt 64 32 true) [AluOp.apply (.add 32) [32*(a+64*(j-4)),8192]]) :=
  .inr (.inr ⟨_,by omega,rfl⟩)

macro "row" : tactic => `(tactic| first
  | with_reducible refine .first ?_
  | with_reducible refine .early ?_
  | with_reducible refine .late ?_)

/-- What a copy reads for its gates: chunk `j` of the prompt's rows from `a` to `last`, `v` chunks having rows. -/
def places (t : Thread k) (c : Fin 5) (a j last v hd : Nat) : Regs :=
  match c with
  | 0 => [(7412,a+ln t),(7409,AluOp.apply (.add 64) [Arr.gate.addr k,AluOp.apply (.mulWide 32 true) [hd,4]])]
  | 1 => [(7583,a+64*j+ln t)] | 2 => [(7782,a+64*j+ln t)] | 3 => [(7965,a+64*j+ln t)]
  | 4 => [(8171,j),(8162,a+64*(j-4)+ln t),(8163,32*(a+64*(j-4)))]

def around (t : Thread k) (a last v hd : Nat) : Regs :=
  [(7361,a),(7363,last),(7402,v-1),(7405,hd/2),(7407,hd%2),(63,Arr.gate.addr k),(0,t.2)]

/-- The test for a full chunk, the second row's part, the whole chunk's part and the line after them. -/
def parts : Fin 5 → Nat × Nat × Nat × Nat := fun c =>
  [(6551,6568,6587,6598),(6713,6734,6756,6771),(6908,6929,6951,6966),(7082,7103,7125,7140),(7284,7306,7325,7340)][c.val]

def bound : Fin 5 → Nat := fun c => [7413,7584,7783,7966,8172][c.val]

theorem gated (h : Setup k d) (c : Fin 5) {a j last v hd : Nat} (hj : if c = 4 then 4 ≤ j else j = c.val) (lt : hd < 32) (hT : last ≤ T k)
    (hv : v = (last-a+63)/64) (hjv : j ≤ v) (ha : a < last)
    (low : b.all (fun z => z.1 < bound c) = true) (src : Keeps b (places t c a j last v hd ++ around t a last v hd))
    {next : Nat → Nat → Tree}
    (cont : ∀ g g' w m, bits w 0 32 = g → bits w 32 32 = g' → Walk (env k d t) n (parts c).2.2.2 m ((gates c,w)::b) (next g g')) (m : Nat) :
    Walk (env k d t) (n+60) (parts c).1 m b
      (scalar k .gate 0x3f800000 (a+64*j+ln t) last hd fun g => scalar k .gate 0x3f800000 (a+64*j+ln t+32) last hd (next g)) := by
  have ht := h.ofText t
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have hT' := h.total_le
  refine (Walk.shadow (out := []) src).mp ?_
  have low' : (places t c a j last v hd ++ around t a last v hd ++ b).all (fun z => z.1 < bound c) = true := by
    rw [List.all_append,low,Bool.and_true]; fin_cases c <;> rfl
  have cont {g g' w m} (h0 : bits w 0 32 = g) (h1 : bits w 32 32 = g') := (Walk.shadow (out := [(gates c,w)]) src).mpr (cont g g' w m h0 h1)
  have test {R R' : Nat} (e : R = R') (lt : R' < 2^31) : AluOp.apply (.setp .ge 32 true) [R,last] = ind (last ≤ R') := by
    rw [e,a_ges,signed_nat lt,signed_nat (by omega)]; norm_cast
  have here (r : Nat) : k.word r % 2^32 = k.word r := Nat.mod_eq_of_lt (word_lt r)
  have second {g w m : Nat} (h0 : bits w 0 32 = g) (h1 : bits w 32 32 = 0x3f800000) :
      Walk (env k d t) (n+30) (parts c).2.1 m ((gates c,w)::(places t c a j last v hd ++ around t a last v hd ++ b)) (scalar k .gate 0x3f800000 (a+64*j+ln t+32) last hd (next g)) := by
    unfold scalar
    split
    all_goals
      rename_i hr
      fin_cases c
      all_goals
        simp only [Fin.reduceFinMk,Fin.isValue,Fin.reduceEq,↓reduceIte] at hj
        repeat refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        first
        | refine Go.past ht rfl rfl rfl ((test (R' := a+64*j+ln t+32) ?_ (by omega)).trans (ind_zero (by omega))) ?_
          · simp only [lane,a_add]; omega
          repeat refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
          refine Walk.fixed h (xs := fun _ => k.word _) rfl rfl
            (congrArg some (addressed h (.inl rfl) (r := a+64*j) (j := 32) (hd := hd) ?_ ?_ (lane t) lt (by omega))) (numbers h t (.inl rfl) lt (by omega)) ?_
          · first | exact .inl rfl | exact .inr rfl
          · row <;> omega
          refine Go.unpack ht rfl rfl rfl (Go.alu ht rfl rfl rfl rfl rfl rfl (Go.jump ht rfl rfl ?_))
          exact Walk.settle (keep := [(gates _,_)]) (bound := bound _) (Go.mono (cont ((unpacked _ _).1.trans ((Nat.mod_mod _ _).trans h0))
            ((unpacked _ _).2.trans (here _))) (by omega)) low' (by above) ⟨rfl,trivial⟩
        | refine Go.taken ht rfl rfl rfl (ne_of_eq_of_ne ((test (R' := a+64*j+ln t+32) ?_ (by omega)).trans (ind_one (by omega))) (by decide)) ?_
          · simp only [lane,a_add]; omega
          exact Walk.settle (keep := [(gates _,_)]) (bound := bound _) (Go.mono (cont h0 h1) (by omega)) low' (by above) ⟨rfl,trivial⟩
  have first {x : Nat} (hx : x = j) (lt : j < 2^31) : AluOp.apply (.setp .gt 32 true) [v-1,x] = ind (j < v-1) := by
    rw [hx,a_gts,signed_nat lt,signed_nat (by omega)]; norm_cast
  have under : a+64*j+ln t+32 < 2^31 := by omega
  by_cases full : j < v-1
  · unfold scalar
    rw [ite_eq_left (show a+64*j+ln t < last by omega)]
    beta_reduce
    rw [ite_eq_left (show a+64*j+ln t+32 < last by omega)]
    fin_cases c
    all_goals
      simp only [Fin.reduceFinMk,Fin.isValue,Fin.reduceEq,↓reduceIte] at hj
      refine Go.alu ht rfl rfl rfl rfl rfl (first (by first | exact hj.symm | rfl) (by omega)) (Go.taken ht rfl rfl rfl (by rw [ind_one full]; decide) ?_)
      repeat refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
      refine Walk.fixed h (xs := fun _ => k.word _) rfl rfl
        (congrArg some (addressed h (.inl rfl) (r := a+64*j) (j := 0) (hd := hd) ?_ ?_ (lane t) lt (by omega))) (numbers h t (.inl rfl) lt (by omega)) ?_
      · first | exact .inl rfl | exact .inr rfl
      · row <;> omega
      refine Walk.fixed h (xs := fun _ => k.word _) rfl rfl
        (congrArg some (addressed h (.inl rfl) (r := a+64*j) (j := 32) (hd := hd) ?_ ?_ (lane t) lt (by omega))) (numbers h t (.inl rfl) lt (by omega)) ?_
      · first | exact .inl rfl | exact .inr rfl
      · row <;> omega
      refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
      exact Walk.settle (keep := [(gates _,_)]) (bound := bound _) (Go.mono (cont ((unpacked _ _).1.trans (here _))
        ((unpacked _ _).2.trans (here _))) (by omega)) low' (by above) ⟨rfl,trivial⟩
  · rw [show ∀ next, scalar k .gate 0x3f800000 (a+64*j+ln t) last hd next = if a+64*j+ln t < last then _ else _ from fun _ => rfl]
    split
    all_goals
      rename_i hr
      fin_cases c
      all_goals
        simp only [Fin.reduceFinMk,Fin.isValue,Fin.reduceEq,↓reduceIte] at hj
        refine Go.alu ht rfl rfl rfl rfl rfl (first (by first | exact hj.symm | rfl) (by omega)) (Go.past ht rfl rfl rfl (ind_zero full) ?_)
        repeat refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        first
        | refine Go.past ht rfl rfl rfl ((test (R' := a+64*j+ln t) ?_ (by omega)).trans (ind_zero (by omega))) ?_
          · first | rfl | (rw [a_add]; omega) | omega
          repeat refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
          refine Walk.fixed h (xs := fun _ => k.word _) rfl rfl
            (congrArg some (addressed h (.inl rfl) (r := a+64*j) (j := 0) (hd := hd) ?_ ?_ (lane t) lt (by omega))) (numbers h t (.inl rfl) lt (by omega)) ?_
          · first | exact .inl rfl | exact .inr rfl
          · row <;> omega
          refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) (Go.alu ht rfl rfl rfl rfl rfl rfl ?_)
          exact Walk.settle (keep := [(gates _,_)]) (bound := bound _) (Go.mono (second ((unpacked _ _).1.trans (here _))
            ((unpacked _ _).2.trans rfl)) (by omega)) low' (by above) ⟨rfl,trivial⟩
        | refine Go.taken ht rfl rfl rfl (ne_of_eq_of_ne ((test (R' := a+64*j+ln t) ?_ (by omega)).trans (ind_one (by omega))) (by decide)) ?_
          · first | rfl | (rw [a_add]; omega) | omega
          exact Walk.settle (keep := [(gates _,_)]) (bound := bound _) (Go.mono (second (unpacked _ _).1 (unpacked _ _).2) (by omega)) low' (by above) ⟨rfl,trivial⟩

end Output
end Lachesis.GatedDelta
