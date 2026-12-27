import Kernels.GatedDelta.NumPairMem

/-! # Loads and stores of the matrices of a pair -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {c : Fin k.nctas} {i n : Nat} {M : Nat → Nat} {F : Nat → Nat → Nat} {e : H.E}

/-- The two bytes of an entry of a stage. -/
def elem (z : Zone) (c : Fin k.nctas) (N i j : Nat) : List Loc := bytes c 2 (z.start N + Inverse.cell 0 i j)

namespace Inverse

/-- The operation of an access, `base` being the place of each chunk's stage. -/
def _root_.Lachesis.GatedDelta.Acc.op (a : Acc) (load : Bool) (base : Nat → Nat) (p : Nat) : Op := match a.kind, load with
  | none, true => .ld 4 (cell (base (a.u p)) (a.i p) (a.j p)) a.regs
  | none, false => .st 4 (cell (base (a.u p)) (a.i p) (a.j p)) a.regs
  | some tr, true => .ldm tr (cell (base (a.u p)) (a.i p) (a.j p)) a.regs
  | some tr, false => .stm tr (cell (base (a.u p)) (a.i p) (a.j p)) a.regs

/-- The access names whole eights of columns, all lanes of a warp in one chunk. -/
def _root_.Lachesis.GatedDelta.Acc.fine (a : Acc) : Bool := (Nat.beq a.regs.length 1 || Nat.beq a.regs.length 4) && ((List.range 128).all fun p => Nat.blt (a.i p) 64 && Nat.beq (a.j p % 8) 0 && Nat.blt (a.j p) 64 && Nat.blt (a.u p) 2 && Nat.beq (a.u (32*(p/32))) (a.u p))

theorem _root_.Lachesis.GatedDelta.Acc.fine_at {a : Acc} (h : a.fine = true) {p : Nat} (hp : p < 128) : a.i p < 64 ∧ a.j p % 8 = 0 ∧ a.j p < 64 ∧ a.u p < 2 ∧ (∀ q < 32, a.u (32*(p/32)+q) = a.u p) ∧ a.regs.length ≤ 4 := by
  unfold Acc.fine at h
  simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,List.all_eq_true,List.mem_range,Nat.blt_eq] at h
  have g := h.2 p hp
  refine ⟨g.1.1.1.1,g.1.1.1.2,g.1.1.2,g.1.2,fun q hq => ?_,by omega⟩
  have := (h.2 (32*(p/32)+q) (by omega)).2
  rw [show (32*(p/32)+q)/32 = p/32 by omega] at this
  rw [← this,g.2]

/-- What is done at a line, at what count of the warp's meetings. -/
theorem Crew.does (C : Crew σ c i n M F) {p pc : Nat} (hp : p < 128) {o : Op} (h : Code.op pc o ∈ pair p i n) :
    ∃ (t : Thread k) (a : Nat) (x : Tree.Item), t.1 = c ∧ t.2.val = p ∧ σ.Does t a pc o (F p) x ∧ x.m = M (p/32) + ahead_ pc (marks 0) := by
  obtain ⟨t,F₀,at_,hc,ht,B,L,-⟩ := C.2 p hp
  have up : rising ((pair p i n).map Code.mark) = true := by rw [marks_eq]; exact List.all_eq_true.mp up_ok p (List.mem_range.mpr hp)
  obtain ⟨q,e⟩ := List.mem_iff_getElem?.mp h
  obtain ⟨x,D,m⟩ := B.does e
  rw [Scene.ahead_meets up e,marks_eq,ahead_eq] at m
  exact ⟨t,_,x,hc,ht,D,m⟩

/-- What an item is told of a lane is what that lane's register or address is. -/
theorem Crew.told (C : Crew σ c i n M F) {t : Thread k} {p pc b : Nat} {x : Tree.Item} (hp : p < 128) (hc : t.1 = c) (ht : t.2.val = p) {o : Nat → Op} (h : ∀ p < 128, Code.op pc (o p) ∈ pair p i n)
    (D : σ.Does t b pc (o p) (F p) x) (m : x.m = M (p/32) + ahead_ pc (marks 0)) {arg : Nat → Nat} (ho : ∀ p < 128, (o p).offers (F p) = some (arg p)) (q : Fin 32) : x.told.ins q = some ⟨pc,arg (32*(p/32)+q)⟩ := by
  have hp' : 32*(p/32)+q < 128 := by omega
  obtain ⟨t',a',x',hc',ht',D',m'⟩ := C.does hp' (h _ hp')
  have := D.hears D' (hc'.trans hc.symm) (by unfold wp; omega) (by rw [m,m',show (32*(p/32)+q.val)/32 = p/32 by omega]) (ho p hp) (ho _ hp')
  rwa [show (⟨ln t',Nat.mod_lt _ (by decide)⟩ : Fin 32) = q from Fin.ext (by change ln t' = q; unfold ln; omega)] at this

theorem role_at {t : Thread k} {p : Nat} (ht : t.2.val = p) (hp : p < 128) : GatedDelta.role (wp t) = .inverse := by
  have : wp t = 0 ∨ wp t = 1 ∨ wp t = 2 ∨ wp t = 3 := by unfold wp; omega
  rcases this with h | h | h | h <;> rw [h] <;> rfl

theorem cell_fit : ∀ i < 64, ∀ j < 64, j % 8 = 0 → cell 0 i j % 16 = 0 ∧ cell 0 i j + 16 ≤ 8192 := by decide +kernel
theorem cell_two : ∀ i < 64, ∀ j < 64, cell 0 i j % 2 = 0 ∧ cell 0 i j + 2 ≤ 8192 ∧ entry (cell 0 i j / 2) = (i,j) := by decide +kernel

theorem stage_ok {z : Zone} (hz : z = .inverse ∨ z = .weights) (N : Nat) : z.start N % 1024 = 0 ∧ z.start N + 8192 ≤ 226048 ∧ z.size = 8192 ∧ z.tensor = false := by
  rcases hz with rfl | rfl <;> refine ⟨?_,?_,rfl,rfl⟩ <;> simp only [Zone.start,Zone.base,Zone.size,Zone.depth,Zone.place] <;> omega

/-- The place of a word's or a tile's entry. -/
theorem word_at {b I J x h : Nat} (hb : b % 1024 = 0) (hJ : J % 8 = 0) (hx : x < 4) (hh : h < 2) : cell b I J + x*4 + 2*h = b + cell 0 I (J + 2*x + h) := by
  rw [cell_add hb]
  have := State.cell_step (i := I) (j := J) (x := 2*x+h) hJ (by omega)
  rw [show J + (2*x+h) = J + 2*x + h by omega] at this
  omega

theorem tile_at {a : Acc} {z : Zone} {tr : Bool} {N p x h : Nat} {l : Fin 32} (hk : a.kind = some tr) (hb : z.start N % 1024 = 0) (hp : p < 128) (hl : l.val = p%32) (fine : a.fine = true) (hx : x < a.regs.length) (hh : h < 2) :
    Scene.half c (fun q => cell (z.start N) (a.i (32*(p/32)+q)) (a.j (32*(p/32)+q))) l tr x h = elem z c N (a.at_ p x h).1 (a.at_ p x h).2 := by
  have len := (Acc.fine_at fine hp).2.2.2.2.2
  have step {q y : Nat} (hq : 32*(p/32)+q < 128) (hy : y < 8) : cell (z.start N) (a.i (32*(p/32)+q)) (a.j (32*(p/32)+q)) + 2*y = z.start N + cell 0 (a.i (32*(p/32)+q)) (a.j (32*(p/32)+q) + y) := by
    rw [cell_add hb,Nat.add_assoc,State.cell_step (Acc.fine_at fine hq).2.1 hy]
  unfold Scene.half elem bytes Acc.at_
  rw [hk]
  refine List.map_congr_left fun b _ => ?_
  congr 2
  unfold matrixCoord
  cases tr
  · simp only [Bool.false_eq_true,ite_false,hl]
    rw [show 8*x + (p%32/4 + 8*(h/2)) = 8*x + p%32/4 by omega,show 2*(2*(p%32%4) + h%2) = 2*(2*(p%4)+h) by omega,show 32*(p/32) + 8*x + p%32/4 = 32*(p/32) + (8*x + p%32/4) by omega]
    exact step (by omega) (by omega)
  · simp only [ite_true,hl]
    rw [show 8*x + (2*(p%32%4) + h%2) = 8*x + (2*(p%4)+h) by omega,show 2*(p%32/4 + 8*(h/2)) = 2*(p%32/4) by omega,show 32*(p/32) + 8*x + (2*(p%4)+h) = 32*(p/32) + (8*x + (2*(p%4)+h)) by omega]
    exact step (by omega) (by omega)

/-- What is read or written at an access lies in the matrix. -/
theorem _root_.Lachesis.GatedDelta.Acc.at_lt {a : Acc} (fine : a.fine = true) {p x h : Nat} (hp : p < 128) (hx : x < a.regs.length) (hh : h < 2) : (a.at_ p x h).1 < 64 ∧ (a.at_ p x h).2 < 64 := by
  have g := Acc.fine_at fine hp
  unfold Acc.at_
  split
  · exact ⟨g.1,by dsimp only; omega⟩
  · next tr _ =>
    have g' := Acc.fine_at fine (p := 32*(p/32) + 8*x + if tr then 2*(p%4)+h else p%32/4) (by cases tr <;> simp <;> omega)
    cases tr <;> simp only [Bool.false_eq_true,ite_true,ite_false] at g' ⊢ <;> exact ⟨g'.1,by omega⟩

theorem elem_lies {z : Zone} (hz : z = .inverse ∨ z = .weights) {N i j : Nat} (hi : i < 64) (hj : j < 64) : Lies z c N ((0,32),0,z.size) (elem z c N i j) := by
  obtain ⟨-,-,z3,z4⟩ := stage_ok hz N
  have := cell_two i hi j hj
  exact lies_bytes z4 (Nat.le_add_right _ _) (by omega)

/-- **A load of a pair's matrix** gives what is kept there. -/
theorem Crew.load (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) (flow : σ.Flow) {z : Zone} (hz : z = .inverse ∨ z = .weights) {a : Acc} (fine : a.fine = true) (nd : a.regs.Nodup) {base : Nat → Nat} (hb : ∀ u < 2, base u = z.start (n+u))
    (mem : ∀ p < 128, Code.op a.pc (a.op true base p) ∈ pair p i n) {lo hi : Nat} (h0 : lo ∈ posts) (h1 : hi ∈ posts) (l₀ : lo < a.pc) (l₁ : a.pc < hi)
    (ok : ∀ u < 2, (∃ p < 128, a.u p = u) → (spots .inverse z none ((0,32),0,z.size) (lo+1) (hi-1) u (lo+1) (hi-1) && quiet z ((0,32),0,z.size) (lo+1) (hi-1)) = true) (le : hi ≤ 10000) {V : Nat → Mat}
    (K : ∀ p < 128, ∀ x < a.regs.length, ∀ h < 2, σ.Kept (elem z c (n+a.u p) (a.at_ p x h).1 (a.at_ p x h).2) (10000*(n+a.u p)+(lo+1)) (V (a.u p) (a.at_ p x h).1 (a.at_ p x h).2)) : a.Held V F := by
  intro p hp x hx h hh
  obtain ⟨g1,g2,g3,g4,g5,g6⟩ := Acc.fine_at fine hp
  obtain ⟨t,b,y,hc,ht,D,W,m⟩ := C.act hp (mem p hp) h0 h1 l₀ l₁
  have ok := ok _ g4 ⟨p,hp,rfl⟩
  rw [Bool.and_eq_true] at ok
  obtain ⟨z1,z2,z3,z4⟩ := stage_ok hz (n+a.u p)
  have hb' := hb _ g4
  cases hk : a.kind with
  | none =>
    have o : a.op true base p = .ld 4 (cell (base (a.u p)) (a.i p) (a.j p)) a.regs := by unfold Acc.op; rw [hk]
    rw [o,hb'] at D
    subst hc
    have at_ (h : Nat) : a.at_ p x h = (a.i p,a.j p + 2*x + h) := by unfold Acc.at_; rw [hk]
    have w (h : Nat) (hh : h < 2) := word_at (b := z.start (n+a.u p)) (I := a.i p) (J := a.j p) (x := x) (h := h) z1 g2 (by omega) hh
    have K0 := K p hp x hx 0 (by decide)
    have K1 := K p hp x hx 1 (by decide)
    rw [at_] at K0 K1
    dsimp only at K0 K1
    unfold elem at K0 K1
    rw [← w _ (by decide)] at K0 K1
    have l0 := K0.1
    have l1 := K1.1
    rw [bytes_span] at l0 l1
    have fit := (cell_two _ g1 (a.j p + 2*x) (by omega)).2.1
    have := (D.ld nd (by decide) hx).kept hσ flow W (role_at ht hp) (j := a.u p) ok.1 (by
      have w0 := w 0 (by decide)
      refine lies_bytes z4 (by omega) ?_
      have := (cell_two _ g1 (a.j p + 2*x + 1) (by omega)).2.1
      have w1 := w 1 (by decide)
      omega) ok.2 (by omega) (K0.pair K1)
    rw [this,at_ h]
    dsimp only
    obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
    · unfold bits; omega
    · unfold bits; omega
  | some tr =>
    have o : ∀ p, a.op true base p = .ldm tr (cell (base (a.u p)) (a.i p) (a.j p)) a.regs := fun p => by unfold Acc.op; rw [hk]
    have T := C.told hp hc ht mem D m (arg := fun p => adr (cell (base (a.u p)) (a.i p) (a.j p))) (fun p _ => by rw [o]; rfl)
    rw [o] at D
    subst hc
    have T' := D.ldm nd (A := fun q => cell (z.start (n+a.u p)) (a.i (32*(p/32)+q)) (a.j (32*(p/32)+q))) (fun q hq => by
      have g := Acc.fine_at fine (p := 32*(p/32)+q) (by omega)
      have f := cell_fit _ g.1 _ g.2.2.1 g.2.1
      have : 226048 ≤ smBytes := by decide
      rw [cell_add z1]; omega) (fun q o' hq => by
      rw [T q,Option.some.injEq] at hq
      subst hq
      dsimp only
      rw [g5 q q.isLt,hb']) hx hh
    rw [tile_at hk z1 hp (by change ln t = _; unfold ln; omega) fine hx hh] at T'
    have lt := Acc.at_lt fine hp hx hh
    exact T'.kept hσ flow W (role_at ht hp) (j := a.u p) ok.1 (elem_lies hz lt.1 lt.2) ok.2 (by omega) (K p hp x hx h hh)

/-- **A store of a pair's matrix** is kept to the next time of the entry. -/
theorem Crew.save (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) {z : Zone} (hz : z = .inverse ∨ z = .weights) {a : Acc} (fine : a.fine = true) {base : Nat → Nat} (hb : ∀ u < 2, base u = z.start (n+u))
    (mem : ∀ p < 128, Code.op a.pc (a.op false base p) ∈ pair p i n) (h0 : a.pc ∈ posts) (ok : ∀ u < 2, (∃ p < 128, a.u p = u) → spots .inverse z none ((0,32),0,z.size) a.pc a.pc u a.pc a.pc = true) {hi : Nat → Nat}
    (le : ∀ p < 128, hi p ≤ 10000) (clear : ∀ p < 128, ∀ x < a.regs.length, ∀ h < 2, ∀ L ∈ times z (a.u p) (a.at_ p x h).1 (a.at_ p x h).2, L = a.pc ∨ L < a.pc ∨ hi p ≤ L) :
    ∀ p < 128, ∀ x < a.regs.length, ∀ h < 2, ∀ {T}, 10000*(n+a.u p)+a.pc < T → T ≤ 10000*(n+a.u p)+hi p → σ.Kept (elem z c (n+a.u p) (a.at_ p x h).1 (a.at_ p x h).2) T (bits (F p (a.regs.getD x 0)) (16*h) 16) := by
  intro p hp x hx h hh T t0 t1
  obtain ⟨g1,g2,g3,g4,g5,g6⟩ := Acc.fine_at fine hp
  obtain ⟨t,b,y,hc,ht,D,W,m⟩ := C.put hp (mem p hp) h0
  have ok := ok _ g4 ⟨p,hp,rfl⟩
  obtain ⟨z1,z2,z3,z4⟩ := stage_ok hz (n+a.u p)
  have hb' := hb _ g4
  have even := C.1
  have hl := le p hp
  -- each byte of the entry has this time and no other before the next
  have one (h : Nat) (hh : h < 2) : ∀ l ∈ elem z c (n+a.u p) (a.at_ p x h).1 (a.at_ p x h).2, ∃ S₀, ∀ {y : H.E} {S : Nat}, σ.Timed y l S → H.X.Writes y → 10000*(n+a.u p)+a.pc ≤ S → S < T → S = S₀ := by
    intro l hl'
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl'
    rw [List.mem_range] at hr
    have lt := Acc.at_lt fine hp hx hh
    have q := cell_two _ lt.1 _ lt.2
    refine ⟨10000*(n+a.u p)+a.pc,fun {e S} g w s0 s1 => ?_⟩
    obtain ⟨L,hL,rfl⟩ := entry_time (c := c) (N := n+a.u p) (o := cell 0 (a.at_ p x h).1 (a.at_ p x h).2 + r) hσ hz (by omega) (by
      unfold Zone.loc; rw [z4]; simpa [Nat.add_assoc] using g) w (by omega) (by omega)
    rw [show (cell 0 (a.at_ p x h).1 (a.at_ p x h).2 + r)/2 = cell 0 (a.at_ p x h).1 (a.at_ p x h).2/2 by omega,q.2.2,show (n+a.u p)%2 = a.u p by omega] at hL
    rcases clear p hp x hx h hh L hL with g | g | g <;> omega
  cases hk : a.kind with
  | none =>
    have o : a.op false base p = .st 4 (cell (base (a.u p)) (a.i p) (a.j p)) a.regs := by unfold Acc.op; rw [hk]
    rw [o,hb'] at D
    have at_ (h : Nat) : a.at_ p x h = (a.i p,a.j p + 2*x + h) := by unfold Acc.at_; rw [hk]
    have w (h : Nat) (hh : h < 2) := word_at (b := z.start (n+a.u p)) (I := a.i p) (J := a.j p) (x := x) (h := h) z1 g2 (by omega) hh
    have w0 := w 0 (by decide)
    have w1 := w 1 (by decide)
    have f0 := (cell_two _ g1 (a.j p + 2*x + 0) (by omega)).2.1
    have f1 := (cell_two _ g1 (a.j p + 2*x + 1) (by omega)).2.1
    subst hc
    have := (D.st hx).only hσ W (role_at ht hp) (j := a.u p) ok (lies_bytes z4 (by omega) (by omega)) t0 (by
      intro l hl'
      have hl' : l ∈ bytes t.1 4 (cell (z.start (n+a.u p)) (a.i p) (a.j p) + x*4) := hl'
      rw [show 4 = 2+2 from rfl,bytes_add,List.mem_append] at hl'
      rcases hl' with g | g
      · exact one 0 (by decide) l (by rw [at_]; dsimp only; unfold elem; rw [← w0]; exact g)
      · exact one 1 (by decide) l (by rw [at_]; dsimp only; unfold elem; rw [← w1]; exact g))
    have := Scene.Kept.half this hh
    rw [w h hh] at this
    rw [at_ h]
    unfold elem
    convert this using 1
    rw [bits_mod (b := 16) (by omega)]
  | some tr =>
    have o : ∀ p, a.op false base p = .stm tr (cell (base (a.u p)) (a.i p) (a.j p)) a.regs := fun p => by unfold Acc.op; rw [hk]
    have T0 := C.told hp hc ht mem D m (arg := fun p => adr (cell (base (a.u p)) (a.i p) (a.j p))) (fun p _ => by rw [o]; rfl)
    rw [o] at D
    subst hc
    have T' := D.stm (A := fun q => cell (z.start (n+a.u p)) (a.i (32*(p/32)+q)) (a.j (32*(p/32)+q))) (fun q hq => by
      have g := Acc.fine_at fine (p := 32*(p/32)+q) (by omega)
      have f := cell_fit _ g.1 _ g.2.2.1 g.2.1
      have : 226048 ≤ smBytes := by decide
      rw [cell_add z1]; omega) (fun q o' hq => by
      rw [T0 q,Option.some.injEq] at hq
      subst hq
      dsimp only
      rw [g5 q q.isLt,hb']) hx hh
    rw [tile_at hk z1 hp (by change ln t = _; unfold ln; omega) fine hx hh] at T'
    have lt := Acc.at_lt fine hp hx hh
    exact T'.only hσ W (role_at ht hp) (j := a.u p) ok (elem_lies hz lt.1 lt.2) t0 (one h hh)

end Inverse
end Lachesis.GatedDelta
