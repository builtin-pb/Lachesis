import Proofs.Snapshot.Fp8Gemm.Output.Orders

/-! # The epilogue's arithmetic

Behind each load of a strip, 32 numbers are multiplied by their columns' scales, then by the row's scale, rounded two by
two to `bf16` pairs, and stored. The code is one straight line, so at the store every register still holds what its line
gave it, and each half of a stored word is the element's three rounding steps. -/
namespace Lachesis.Gemm.Result
open Front Project Flow Output

theorem bf16_round_lt {x : Float.Ex} {r : Nat} (h : Float.bf16.round .rn false false x = some r) : r < 2^16 := by
  have hs : ∀ s, Float.bf16.sign s ≤ 2^15 := by intro s; cases s <;> decide
  have hi : ∀ s, Float.bf16.inf s = some (Float.bf16.sign s + 0x7f80) := by intro s; cases s <;> rfl
  have hl : Float.bf16.low = 0 := rfl
  cases x with
  | nan c => cases c <;> simp [Float.Fmt.round,hl] at h; rw [← h]; decide
  | inf s => simp [Float.Fmt.round,hi,hl] at h; have := hs s; omega
  | num s n d q =>
    have := hs s
    simp only [Float.Fmt.round,hi,show Float.bf16.maxFin = 0x7f7f from rfl,hl,pow_zero,mul_one,Option.map_id'] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> omega

/-- One strip: the first line of its arithmetic, the first registers of the loaded numbers, of the two products and of
the pairs, and the first of its four stores. -/
structure Sheet where
  line : Nat
  sum : Nat
  one : Nat
  two : Nat
  pair : Nat
  store : Nat

def sheet : Nat → Sheet
  | 0 => ⟨1404,1135,1167,1199,1231,1484⟩
  | 1 => ⟨1514,1256,1288,1320,1352,1594⟩
  | 2 => ⟨1625,1378,1410,1442,1474,1705⟩
  | _ => ⟨1742,1500,1536,1568,1600,1822⟩

/-- The registers of the row's scale and of the columns'. -/
def rowScale : Nat := 1051
def colScale (k : Nat) : Nat := if k = 31 then 1085 else 1127-k

def times : AluOp := .flt .mul Float.f32 1 .rn false false
def round2 : AluOp := .fcvt (.flt Float.f32) Float.bf16 2 1 .rn false false false
def round1 : AluOp := .fcvt (.flt Float.f32) Float.bf16 1 1 .rn false false false

def Sheet.formed (s : Sheet) (code : List Flow.Line) : Bool :=
  (List.range 32).all (fun k => code[s.line+k]? == some (none,.alu times (s.one+k) [.reg (colScale k),.reg (s.sum+k)]) &&
    code[s.line+32+k]? == some (none,.alu times (s.two+k) [.reg rowScale,.reg (s.one+k)])) &&
  (List.range 16).all (fun k => code[s.line+64+k]? == some (none,.alu round2 (s.pair+k) [.reg (s.two+2*k+1),.reg (s.two+2*k)])) &&
  s.line+80 == s.store && descends code s.line 83

set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
theorem formed : (List.range 4).all (fun s => (sheet s).formed program.body) = true := by by_reduction

/-- The register that line `m` of a strip's arithmetic writes. -/
def Sheet.target (s : Sheet) (m : Nat) : Nat :=
  if m < 32 then s.one+m else if m < 64 then s.two+(m-32) else s.pair+(m-64)

/-- No line writes a register again, nor one that the strip's loads gave. -/
theorem apart : ∀ s < 4, ∀ m < 80, (∀ m' < m, (sheet s).target m' ≠ (sheet s).target m) ∧
    ∀ k < 32, (sheet s).target m ≠ (sheet s).sum+k ∧ (sheet s).target m ≠ colScale k ∧ (sheet s).target m ≠ rowScale := by
  decide +kernel

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} (w : Whole v) {t : Thread ℓ} {k : Nat}
local notation "X" => v.run t
local notation "Eₜ" => Prog.env (ℓ.prog program) t
include w

/-- A register computation leaves in its register a value that its operation gives. -/
theorem gave {op : AluOp} {d : Nat} {args : List (Src Nat)} {xs : List Nat} (lt : k < (runs t).length)
    (site : program.body[((X).st k).pc]? = some (none,.alu op d args)) (vals : args.mapM (((X).st k).val Eₜ) = some xs) :
    ∃ n, op.gives xs n = true ∧ ((X).st (k+1)).regs d = some n := by
  have valid := w.real t (List.getElem?_eq_getElem lt)
  obtain ⟨n,step⟩ := took site rfl valid.fault valid
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some',Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,hxs,_,⟨_,ok⟩,_,eq⟩ := step
  cases vals.symm.trans hxs
  exact ⟨n,ok,by rw [← eq]; simp [TState.set,TState.adv]⟩

omit w in
/-- What a conversion to `bf16` gives, by its elements. -/
theorem converts {s : CvtSrc} {n k : Nat} {xs : List Nat} {v : Nat} {es : List (Option Nat)}
    (eq : (AluOp.fcvt s Float.bf16 n k .rn false false false).lanes xs = some (Float.bf16,es)) :
    (AluOp.fcvt s Float.bf16 n k .rn false false false).gives xs v = if es.all (·.isSome) then
      v == es.foldr (fun e acc => e.getD (Float.bf16.canon * 2 ^ Float.bf16.low) + 2 ^ 16 * acc) 0
    else decide (v < 2 ^ (16 * es.length)) && es.zipIdx.all fun (e,i) =>
      match e with | some u => bits v (i*16) 16 == u | none => (Float.bf16.model (bits v (i*16) 16)).isNaN := by
  unfold AluOp.gives AluOp.unspec AluOp.apply
  simp only [eq]
  by_cases all : es.all (·.isSome) <;> simp only [all] <;> rfl

omit w in
/-- Each half of a pair rounds its own number. -/
theorem halves {y₀ y₁ v : Nat} (g : round2.gives [y₁,y₀] v = true) :
    round1.gives [y₀] (bits v 0 16) = true ∧ round1.gives [y₁] (bits v 16 16) = true := by
  let r (y : Nat) : Option Nat := Float.bf16.round .rn (cvtFtz false Float.bf16) false ((CvtSrc.flt Float.f32).ex false (y / 2^(0*(CvtSrc.flt Float.f32).bits)))
  have small {y e : Nat} (eq : r y = some e) : e < 2^16 := bf16_round_lt eq
  have two : round2.lanes [y₁,y₀] = some (Float.bf16,[r y₀,r y₁]) := rfl
  have one (y : Nat) : round1.lanes [y] = some (Float.bf16,[r y]) := rfl
  unfold round2 at g two
  unfold round1 at one ⊢
  rw [converts two] at g
  rw [converts (one y₀),converts (one y₁)]
  generalize e₀ : r y₀ = r₀ at g ⊢
  generalize e₁ : r y₁ = r₁ at g ⊢
  have cut (n : Nat) : bits (bits v n 16) 0 16 = bits v n 16 := by unfold bits; simp
  have lim (n : Nat) : bits v n 16 < 65536 := Nat.mod_lt _ (by decide)
  cases r₀ with
  | none => cases r₁ <;> simp [cut] at g ⊢ <;> simp_all
  | some a =>
    have ha := small e₀
    cases r₁ with
    | none => simp [cut] at g ⊢; simp_all
    | some b =>
      have hb := small e₁
      simp [bits] at g ⊢
      omega

/-- Records `0 … 83` of a strip's arithmetic, up from its last. -/
theorem lined {s q : Nat} (hs : s < 4) (hq : q < 4) (lt : k < (runs t).length) (pc : ((X).st k).pc = (sheet s).store+q) :
    80+q ≤ k ∧ ∀ m ≤ 80+q, ((X).st (k-(80+q)+m)).pc = (sheet s).line+m := by
  have ok := List.all_eq_true.mp formed s (List.mem_range.mpr hs)
  simp only [Sheet.formed,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨_,eq⟩,down⟩ := ok
  have down' : descends program.body (sheet s).line (80+q) = true := by
    simp only [descends,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at down ⊢
    intro l hl p hp
    have := down l hl p hp
    omega
  have at_ : ((X).st k).pc = (sheet s).line+(80+q) := by omega
  have all := fun m hm => (X).descend (by rw [v.start]; rfl) (w.real t) down' lt at_ (m := m) hm
  have big := (all _ le_rfl).1
  refine ⟨big,fun m hm => ?_⟩
  have := (all (80+q-m) (by omega)).2
  rw [show k-(80+q)+m = k-(80+q-m) by omega,this]
  omega

/-- A line's operation and operands. -/
def opOf (m : Nat) : AluOp := if m < 64 then times else round2
def Sheet.args (s : Sheet) (m : Nat) : List (Src Nat) :=
  if m < 32 then [.reg (colScale m),.reg (s.sum+m)]
  else if m < 64 then [.reg rowScale,.reg (s.one+(m-32))]
  else [.reg (s.two+2*(m-64)+1),.reg (s.two+2*(m-64))]

omit w in
/-- The computation at each line. -/
theorem lines {s m : Nat} (hs : s < 4) (hm : m < 80) : program.body[(sheet s).line+m]? =
    some (none,.alu (opOf m) ((sheet s).target m) ((sheet s).args m)) := by
  have ok := List.all_eq_true.mp formed s (List.mem_range.mpr hs)
  simp only [Sheet.formed,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨⟨muls,rounds⟩,_⟩,_⟩ := ok
  unfold Sheet.target Sheet.args opOf
  rcases Nat.lt_or_ge m 32 with a|a
  · simpa [a,show m < 64 by omega] using (muls m a).1
  rcases Nat.lt_or_ge m 64 with b|b
  · have := (muls (m-32) (by omega)).2
    rw [show (sheet s).line+32+(m-32) = (sheet s).line+m by omega] at this
    simpa [a,b,Nat.not_lt.mpr a] using this
  have := rounds (m-64) (by omega)
  rw [show (sheet s).line+64+(m-64) = (sheet s).line+m by omega] at this
  simpa [Nat.not_lt.mpr a,Nat.not_lt.mpr b] using this

/-- A register keeps its value up to the store from the line after which none writes it. -/
theorem kept {s q m d : Nat} (hs : s < 4) (hq : q < 4) (lt : k < (runs t).length) (pc : ((X).st k).pc = (sheet s).store+q)
    (hm : m ≤ 80) (free : ∀ n, m ≤ n → n < 80 → (sheet s).target n ≠ d) :
    ((X).st k).regs d = ((X).st (k-(80+q)+m)).regs d := by
  obtain ⟨big,pcs⟩ := lined w hs hq lt pc
  have go : ∀ n, m ≤ n → n ≤ 80+q → ((X).st (k-(80+q)+n)).regs d = ((X).st (k-(80+q)+m)).regs d := by
    intro n lo hi
    induction n,lo using Nat.le_induction with
    | base => rfl
    | succ n lo ih =>
      refine Eq.trans ?_ (ih (by omega))
      have here := pcs n (by omega)
      rcases Nat.lt_or_ge n 80 with a|a
      · refine w.frame (t := t) (k := k-(80+q)+n) (by omega) (by rw [here]; exact lines hs a) ?_
        simpa [Instr.dsts] using (free n lo a).symm
      have mem : (sheet s).line+n ∈ [1347,1484,1485,1486,1487,1594,1595,1596,1597,1705,1706,1707,1708,1822,1823,1824,1825] := by
        have : ∀ s < 4, ∀ n < 4, (sheet s).line+(80+n) ∈ [1347,1484,1485,1486,1487,1594,1595,1596,1597,1705,1706,1707,1708,1822,1823,1824,1825] := by decide
        have := this s hs (n-80) (by omega)
        rwa [show 80+(n-80) = n by omega] at this
      obtain ⟨l,site,form⟩ := (Option.any_eq_true _ _).mp (List.all_eq_true.mp stores_at _ mem)
      split at form <;> try contradiction
      exact w.frame (t := t) (k := k-(80+q)+n) (by omega) (by rw [here]; exact site) (by simp [Instr.dsts])
  have := go (80+q) (by omega) le_rfl
  rwa [Nat.sub_add_cancel big] at this

/-- A computation had its operands and left a value its operation gives. -/
theorem did {op : AluOp} {d : Nat} {args : List (Src Nat)} (lt : k < (runs t).length)
    (site : program.body[((X).st k).pc]? = some (none,.alu op d args)) :
    ∃ xs n, args.mapM (((X).st k).val Eₜ) = some xs ∧ op.gives xs n = true ∧ ((X).st (k+1)).regs d = some n := by
  have valid := w.real t (List.getElem?_eq_getElem lt)
  obtain ⟨m,step⟩ := took site rfl valid.fault valid
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some'] at step
  obtain ⟨xs,hxs,_⟩ := step
  obtain ⟨n,ok,out⟩ := gave w lt site hxs
  exact ⟨xs,n,hxs,ok,out⟩

/-- **Each half of a stored word** is the strip's loaded number times its column's scale, times the row's, rounded. -/
theorem word_half {s q j i : Nat} (hs : s < 4) (hq : q < 4) (hj : j < 4) (hi : i < 2) (lt : k < (runs t).length)
    (pc : ((X).st k).pc = (sheet s).store+q) : ∃ x y z v m n, ((X).st k).regs ((sheet s).sum+(2*(4*q+j)+i)) = some x ∧
      ((X).st k).regs rowScale = some y ∧ ((X).st k).regs (colScale (2*(4*q+j)+i)) = some z ∧
      ((X).st k).regs ((sheet s).pair+(4*q+j)) = some v ∧
      times.gives [z,x] m = true ∧ times.gives [y,m] n = true ∧ round1.gives [n] (bits v (16*i) 16) = true := by
  obtain ⟨big,pcs⟩ := lined w hs hq lt pc
  have part := apart s hs
  have tgt : ∀ m, (sheet s).target m = if m < 32 then (sheet s).one+m else if m < 64 then (sheet s).two+(m-32) else (sheet s).pair+(m-64) := fun _ => rfl
  -- what a line leaves is there at the store
  have out {m : Nat} (hm : m < 80) := kept w hs hq lt pc (m := m+1) (d := (sheet s).target m) (by omega)
    (fun n lo hn => ((part n hn).1 m (by omega)).symm)
  -- what a line leaves is there at a later line
  have at_ {m m' : Nat} (lo : m < m') (hm : m' < 80) : ((X).st (k-(80+q)+m')).regs ((sheet s).target m) = ((X).st k).regs ((sheet s).target m) :=
    (kept w hs hq lt pc (m := m') (by omega) (fun n l hn => ((part n hn).1 m (by omega)).symm)).symm
  have given {m d : Nat} (hm : m < 80) (free : ∀ n < 80, (sheet s).target n ≠ d) : ((X).st (k-(80+q)+m)).regs d = ((X).st k).regs d :=
    (kept w hs hq lt pc (m := m) (by omega) (fun n _ hn => free n hn)).symm
  have ran {m : Nat} (hm : m < 80) := did w (t := t) (k := k-(80+q)+m) (by omega) (by rw [pcs m (by omega)]; exact lines hs hm)
  have L (m : Nat) (hm : m < 80) (e : Nat) (he : e < 32) := (part m hm).2 e he
  let K := 4*q+j
  let e := 2*K+i
  have hK : K < 16 := by omega
  have he : e < 32 := by omega
  -- the two products of an element
  have product (e : Nat) (he : e < 32) : ∃ x y z m n, ((X).st k).regs ((sheet s).sum+e) = some x ∧ ((X).st k).regs rowScale = some y ∧
      ((X).st k).regs (colScale e) = some z ∧ ((X).st k).regs ((sheet s).two+e) = some n ∧ times.gives [z,x] m = true ∧ times.gives [y,m] n = true := by
    obtain ⟨xs,m,hxs,gm,om⟩ := by simpa only [opOf,Sheet.args,ite_eq_left he,ite_eq_left (show e < 64 by omega)] using ran (m := e) (by omega)
    obtain ⟨z,x,hz,hx,rfl⟩ := Warp.mapM_two hxs
    have a₁ : ¬32+e < 32 := by omega
    have a₂ : 32+e < 64 := by omega
    obtain ⟨ys,n,hys,gn,on⟩ := by simpa only [opOf,Sheet.args,ite_eq_right a₁,ite_eq_left a₂,Nat.add_sub_cancel_left] using ran (m := 32+e) (by omega)
    obtain ⟨y,m',hy,hm',rfl⟩ := Warp.mapM_two hys
    have t₁ : (sheet s).target e = (sheet s).one+e := by rw [tgt,ite_eq_left he]
    have t₂ : (sheet s).target (32+e) = (sheet s).two+e := by rw [tgt,ite_eq_right a₁,ite_eq_left a₂,Nat.add_sub_cancel_left]
    have o₁ := out (m := e) (by omega)
    rw [show k-(80+q)+(e+1) = k-(80+q)+e+1 by omega,om] at o₁
    have o₂ := out (m := 32+e) (by omega)
    rw [show k-(80+q)+(32+e+1) = k-(80+q)+(32+e)+1 by omega,on,t₂] at o₂
    have mid := at_ (m := e) (m' := 32+e) (by omega) (by omega)
    rw [o₁,t₁] at mid
    simp only [TState.val] at hz hx hy hm'
    obtain rfl := Option.some.inj (hm'.symm.trans mid)
    exact ⟨x,y,z,_,n,(given (m := e) (by omega) (fun n hn => (L n hn e he).1)).symm.trans hx,
      (given (m := 32+e) (by omega) (fun n hn => (L n hn e he).2.2)).symm.trans hy,
      (given (m := e) (by omega) (fun n hn => (L n hn e he).2.1)).symm.trans hz,o₂,gm,gn⟩
  have b₀ : 4*q+j = K := rfl
  have b₁ : ¬64+K < 32 := by omega
  have b₂ : ¬64+K < 64 := by omega
  obtain ⟨xs,r,hxs,gr,ro⟩ := by simpa only [opOf,Sheet.args,ite_eq_right b₁,ite_eq_right b₂,Nat.add_sub_cancel_left] using ran (m := 64+K) (by omega)
  obtain ⟨n₁,n₀,h₁,h₀,rfl⟩ := Warp.mapM_two hxs
  have t₃ : (sheet s).target (64+K) = (sheet s).pair+K := by rw [tgt,ite_eq_right b₁,ite_eq_right b₂,Nat.add_sub_cancel_left]
  have o₃ := out (m := 64+K) (by omega)
  rw [show k-(80+q)+(64+K+1) = k-(80+q)+(64+K)+1 by omega,ro,t₃] at o₃
  have two_ (e : Nat) (he : e < 32) : ((X).st (k-(80+q)+(64+K))).regs ((sheet s).two+e) = ((X).st k).regs ((sheet s).two+e) := by
    have := at_ (m := 32+e) (m' := 64+K) (by omega) (by omega)
    rwa [show (sheet s).target (32+e) = (sheet s).two+e by rw [tgt,ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]] at this
  simp only [TState.val] at h₁ h₀
  rw [show (sheet s).two+2*K+1 = (sheet s).two+(2*K+1) by omega,two_ _ (by omega)] at h₁
  rw [show (sheet s).two+2*K = (sheet s).two+(2*K) by omega,two_ _ (by omega)] at h₀
  have both := halves gr
  obtain ⟨x,y,z,m,n,hx,hy,hz,hn,gm,gn⟩ := product e he
  refine ⟨x,y,z,r,m,n,hx,hy,hz,o₃,gm,gn,?_⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · cases h₀.symm.trans hn; exact both.1
  cases h₁.symm.trans hn; exact both.2

end Lachesis.Gemm.Result
