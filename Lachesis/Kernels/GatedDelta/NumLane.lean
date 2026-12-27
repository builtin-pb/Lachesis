import Kernels.GatedDelta.Spec
import Kernels.GatedDelta.Block
import Proofs.Kit.Value.Packed
import Proofs.Kit.Step

/-! # The text's lines, one number at a time, in the words of `Spec`

A register holds one number, or several side by side. `Num` names one of them, and `Edge` is one scalar operation of a
line on such numbers. In a file that has the line's equation, each of its edges holds (`eqAt.edge`). -/

namespace Lachesis.GatedDelta
open Front Flow
open Lachesis.Float (bf16 f32 Arith)


/-! ## One element of a packed result -/

/-- `w` is an element that comes to `e`: the number, or any NaN where the model leaves it open. -/
def Lane (g : Float.Fmt) (e : Option Nat) (w : Nat) : Prop :=
  w < 2^g.bits ∧ match e with | some v => w = v | none => (g.model w).isNaN = true

theorem round_lt {g : Float.Fmt} (hg : g = f32 ∨ g = bf16) {x : Float.Ex} {w : Nat} (h : g.round .rn false false x = some w) : w < 2^g.bits := by
  rcases hg with rfl | rfl
  · exact Float.f32_round_lt h
  have hi : ∀ s, bf16.inf s = some (bf16.sign s + 0x7f80) := by intro s; cases s <;> rfl
  have hs : ∀ s, bf16.sign s ≤ 2^15 := by intro s; cases s <;> decide
  have hl : bf16.low = 0 := rfl
  change w < 2^16
  cases x with
  | nan c => cases c <;> simp [Float.Fmt.round,hl] at h; rw [← h]; decide
  | inf s => simp [Float.Fmt.round,hi,hl] at h; have := hs s; omega
  | num s n d q =>
    have := hs s
    simp only [Float.Fmt.round,hi,show bf16.maxFin = 32639 from rfl,hl,pow_zero,mul_one,Option.map_id'] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> omega

theorem ex_mod {f : Float.Fmt} (hf : f = f32 ∨ f = bf16) (w : Nat) : f.ex false (w % 2^f.bits) = f.ex false w := by
  rcases hf with rfl | rfl
  · exact Float.f32_ex_mod ..
  have h : bf16.model (w % 2^16) = bf16.model w := by
    simp only [Float.Fmt.model,show bf16.low = 0 from rfl,pow_zero,Nat.div_one]
    exact FloatLib.Floats.Formats.BinaryInterchange.Model.ofNatBits_toNatBits (FloatLib.Floats.Formats.BinaryInterchange.Model.ofNatBits (fmt := bf16.toFloatFormat) w)
  change bf16.ex false (w % 2^16) = _
  simp only [Float.Fmt.ex,Float.Fmt.decode,h]

/-- A number of a list packed in one. -/
theorem packed {K : Nat} : ∀ {ws : List Nat}, (∀ w ∈ ws, w < 2^K) → ∀ {i w : Nat}, ws[i]? = some w →
    bits (ws.foldr (fun w acc => w + 2^K * acc) 0) (K*i) K = w
  | [], _, _, _, h => by simp at h
  | w0 :: ws, hb, 0, w, h => by
    cases h
    simp only [List.foldr_cons,bits,Nat.mul_zero,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (hb _ (.head _))
  | w0 :: ws, hb, i+1, w, h => by
    have := packed (fun w hw => hb w (.tail _ hw)) (i := i) (w := w) h
    unfold bits at this ⊢
    rw [List.foldr_cons,show K*(i+1) = K+K*i by ring,pow_add,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (Nat.two_pow_pos K),
      Nat.div_eq_of_lt (hb w0 (.head _)),Nat.zero_add]
    exact this

/-- The answers of an operation with elements, if none has a rule of its own. -/
theorem lane_of {o : AluOp} {xs : List Nat} {w i : Nat} {g : Float.Fmt} {es : List (Option Nat)} {e : Option Nat}
    (hu : o.unspec xs = if es.all (·.isSome) then none else some fun n => decide (n < 2^(g.bits*es.length)) && es.zipIdx.all fun (e,i) =>
      let b := bits n (i*g.bits) g.bits
      match e with | some v => b == v | none => (g.model b).isNaN)
    (ha : o.apply xs = es.foldr (fun e acc => e.getD (g.canon * 2^g.low) + 2^g.bits * acc) 0)
    (lt : ∀ v, some v ∈ es → v < 2^g.bits) (h : o.gives xs w = true) (he : es[i]? = some e) : Lane g e (bits w (g.bits*i) g.bits) := by
  refine ⟨Nat.mod_lt _ (Nat.two_pow_pos _),?_⟩
  unfold AluOp.gives at h
  rw [hu] at h
  by_cases all : es.all (·.isSome) = true
  · rw [ite_eq_left all] at h
    obtain ⟨n,rfl⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp all e (List.mem_of_getElem? he))
    have hw := packed (K := g.bits) (ws := es.map (·.getD (g.canon * 2^g.low))) (by
      intro v hv
      obtain ⟨e,he',rfl⟩ := List.mem_map.mp hv
      obtain ⟨r,rfl⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp all e he')
      exact lt r he') (i := i) (w := n) (by simp [he])
    rw [List.foldr_map] at hw
    rw [beq_iff_eq.mp h,ha]
    exact hw
  · rw [ite_eq_right all] at h
    simp only [Bool.and_eq_true,List.all_eq_true] at h
    have := h.2 (e,i) (List.mem_zipIdx_iff_getElem?.mpr he)
    rw [Nat.mul_comm] at this
    cases e with
    | some v => exact beq_iff_eq.mp this
    | none => exact this

/-- An operation with one element. -/
theorem lane_one {o : AluOp} {xs : List Nat} {w : Nat} {g : Float.Fmt} {e : Option Nat}
    (hu : o.unspec xs = if [e].all (·.isSome) then none else some fun n => decide (n < 2^(g.bits*[e].length)) && [e].zipIdx.all fun (e,i) =>
      let b := bits n (i*g.bits) g.bits
      match e with | some v => b == v | none => (g.model b).isNaN)
    (ha : o.apply xs = [e].foldr (fun e acc => e.getD (g.canon * 2^g.low) + 2^g.bits * acc) 0) (h : Lane g e w) : o.gives xs w = true := by
  obtain ⟨h1,h2⟩ := h
  unfold AluOp.gives
  rw [hu]
  cases e with
  | some v => simpa [ha] using h2
  | none => simpa [h1,bits,Nat.mod_eq_of_lt h1] using h2

theorem flt_lane {o : Arith} {f : Float.Fmt} (hf : f = f32 ∨ f = bf16) {k i : Nat} {xs : List Nat} {w : Nat}
    (h : (AluOp.flt o f k .rn false false).gives xs w = true) (hi : i < k) :
    Lane f (f.round .rn false false (o.eval .rn (xs.map fun x => f.ex false (bits x (f.bits*i) f.bits)))) (bits w (f.bits*i) f.bits) := by
  refine lane_of (es := (List.range k).map fun i => f.round .rn false false (o.eval .rn (xs.map fun x => f.ex false (x / 2^(i*f.bits))))) rfl rfl ?_ h ?_
  · intro v hv
    obtain ⟨_,_,e⟩ := List.mem_map.mp hv
    exact round_lt hf e
  · simp only [List.getElem?_map,List.getElem?_range hi,Option.map_some,bits,ex_mod hf,Nat.mul_comm]

theorem flt_iff {o : Arith} {f : Float.Fmt} (hf : f = f32 ∨ f = bf16) {xs : List Nat} {w : Nat} :
    Calc f o xs w ↔ Lane f (f.round .rn false false (o.eval .rn (xs.map (f.ex false)))) w := by
  have lt := fun v => round_lt (w := v) hf (x := o.eval .rn (xs.map (f.ex false)))
  unfold Calc Lane
  cases e : f.round .rn false false (o.eval .rn (xs.map (f.ex false))) with
  | none => rw [AluOp.gives_flt_none (by simpa using e)]
  | some r => rw [AluOp.gives_flt_some (by simpa using e)]; exact ⟨fun h => ⟨h ▸ lt r e,h⟩,And.right⟩

/-- **An element of a packed operation** is the operation on the elements. -/
theorem Calc.lane {o : Arith} {f : Float.Fmt} (hf : f = f32 ∨ f = bf16) {k i : Nat} {xs : List Nat} {w : Nat}
    (h : (AluOp.flt o f k .rn false false).gives xs w = true) (hi : i < k) : Calc f o (xs.map fun x => bits x (f.bits*i) f.bits) (bits w (f.bits*i) f.bits) := by
  rw [flt_iff hf,List.map_map]; exact flt_lane hf h hi

theorem Calc.lt {o : Arith} {f : Float.Fmt} (hf : f = f32 ∨ f = bf16) {xs : List Nat} {w : Nat} (h : Calc f o xs w) : w < 2^f.bits := ((flt_iff hf).mp h).1

/-- A conversion of `n` words, the first the highest. -/
theorem Cast.lane {f g : Float.Fmt} (hf : f = f32 ∨ f = bf16) (hg : g = f32 ∨ g = bf16) {n i : Nat} {xs : List Nat} {w x : Nat}
    (h : (AluOp.fcvt (.flt f) g n 1 .rn false false false).gives xs w = true) (hx : xs.reverse[i]? = some x) :
    Cast f g (bits x 0 f.bits) (bits w (g.bits*i) g.bits) := by
  have one (n : Nat) (xs : List Nat) : (AluOp.fcvt (.flt f) g n 1 .rn false false false).lanes xs = some (g,xs.reverse.map fun x => g.round .rn false false (f.ex false x)) := by
    simp [AluOp.lanes,CvtSrc.ex,CvtSrc.bits,cvtFtz,List.map_eq_flatMap]
  have lt (l : List Nat) : ∀ v, some v ∈ (l.map fun x => g.round .rn false false (f.ex false x)) → v < 2^g.bits := fun v hv => by
    obtain ⟨_,_,e⟩ := List.mem_map.mp hv
    exact round_lt hg e
  have L := lane_of (es := xs.reverse.map fun x => g.round .rn false false (f.ex false x)) (i := i) (e := g.round .rn false false (f.ex false x))
    (by simp only [AluOp.unspec,one]; rfl) (by simp only [AluOp.apply,one]) (lt _) h (by rw [List.getElem?_map,hx]; rfl)
  have o1 := one 1 [bits x 0 f.bits]
  simp only [List.reverse_singleton,List.map_singleton] at o1
  rw [show bits x 0 f.bits = x % 2^f.bits by simp [bits],ex_mod hf] at o1
  rw [show bits x 0 f.bits = x % 2^f.bits by simp [bits]]
  exact lane_one (by simp only [AluOp.unspec,o1]; rfl) (by simp only [AluOp.apply,o1]) L

/-! ## The edges of a line -/

/-- Element `i` of `w` bits of a register, or a number of the text. -/
inductive Num
  | reg (r i w : Nat)
  | imm (n : Nat)
  deriving DecidableEq

def Num.val (F : Nat → Nat) : Num → Nat
  | .reg r i w => bits (F r) (w*i) w
  | .imm n => n

/-- One scalar operation of a line, or no operation: the same number. -/
inductive Edge
  | flt (f : Float.Fmt) (o : Arith) (xs : List Num) (y : Num)
  | cast (f g : Float.Fmt) (x y : Num)
  | approx (g : Float.Fn) (x y : Num)
  | same (x y : Num)
  deriving DecidableEq

def Edge.Holds (F : Nat → Nat) : Edge → Prop
  | .flt f o xs y => Calc f o (xs.map (·.val F)) (y.val F)
  | .cast f g x y => Cast f g (x.val F) (y.val F)
  | .approx g x y => Float.Holds g true [x.val F] (y.val F)
  | .same x y => y.val F = x.val F

def lot (i w : Nat) : Src Nat → Num
  | .reg r => .reg r i w
  | .imm n => .imm (bits n (w*i) w)
  | _ => .imm 0

def isNum : Src Nat → Bool
  | .reg _ | .imm _ => true
  | _ => false

/-- The scalar operations of a line, on whole elements. -/
def wholes : Instr Nat → List Edge
  | .alu (.flt o f k .rn false false) x as => if (decide (f = f32) || decide (f = bf16)) && as.all isNum then
      (List.range k).map fun i => .flt f o (as.map (lot i f.bits)) (.reg x i f.bits) else []
  | .alu (.fcvt (.flt f) g _ 1 .rn false false false) x as => if (decide (f = f32) || decide (f = bf16)) && (decide (g = f32) || decide (g = bf16)) && as.all isNum then
      as.reverse.zipIdx.map fun (a,i) => .cast f g (lot 0 f.bits a) (.reg x i g.bits) else []
  | .alu (.pack w) x [a,b] => if isNum a && isNum b then [.same (lot 0 w a) (.reg x 0 w),.same (lot 0 w b) (.reg x 1 w)] else []
  | .unpack w [x,y] (.reg a) => [.same (.reg a 0 w) (.reg x 0 w),.same (.reg a 1 w) (.reg y 0 w)]
  | .approx g true x [.reg a] => [.approx g (.reg a 0 32) (.reg x 0 32)]
  | .alu .mov x [a] => if isNum a then [.same (lot 0 32 a) (.reg x 0 32)] else []
  | _ => []

theorem lot_val {F : Nat → Nat} {a : Src Nat} (h : isNum a = true) (i w : Nat) : (lot i w a).val F = bits (look F a) (w*i) w := by
  cases a <;> first | rfl | cases h

theorem reg_val {F : Nat → Nat} {r i w : Nat} : (Num.reg r i w).val F = bits (F r) (w*i) w := rfl

theorem either {f : Float.Fmt} (h : (decide (f = f32) || decide (f = bf16)) = true) : f = f32 ∨ f = bf16 := by simpa using h

theorem Holds.low {g : Float.Fn} {x y : Nat} (h : Float.Holds g true [x] y) : Float.Holds g true [bits x (32*0) 32] (bits y (32*0) 32) := by
  have := h.1
  unfold bits
  rw [Nat.mul_zero,pow_zero,Nat.div_one,Nat.div_one,Nat.mod_eq_of_lt this]
  unfold Float.Holds at h ⊢
  simpa only [List.map_cons,List.map_nil,Float.f32_ex_mod] using h

/-- Each of them holds in a file that has the line's equation. -/
theorem eqAt.whole {F : Nat → Nat} {p : Nat} (h : eqAt F p) {e : Edge} (he : e ∈ wholes (line p).2) : e.Holds F := by
  unfold eqAt at h
  generalize (line p).2 = i at h he
  unfold wholes at he
  split at he
  · split_ifs at he with c
    swap
    · cases he
    rw [Bool.and_eq_true] at c
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    have := Calc.lane (either c.1) h (List.mem_range.mp hi)
    simp only [Edge.Holds,reg_val]
    rw [List.map_map] at this ⊢
    refine (congrArg (fun l => Calc _ _ l _) (List.map_congr_left fun a ha => ?_)).mpr this
    exact lot_val (List.all_eq_true.mp c.2 a ha) _ _
  · split_ifs at he with c
    swap
    · cases he
    rw [Bool.and_eq_true,Bool.and_eq_true] at c
    obtain ⟨⟨a,i⟩,hi,rfl⟩ := List.mem_map.mp he
    have hi := List.mem_zipIdx_iff_getElem?.mp hi
    have ha : a ∈ _ := List.mem_reverse.mp (List.mem_of_getElem? hi)
    have := Cast.lane (either c.1.1) (either c.1.2) h (i := i) (x := look F a) (by rw [← List.map_reverse,List.getElem?_map,hi]; rfl)
    simp only [Edge.Holds,reg_val]
    rwa [lot_val (List.all_eq_true.mp c.2 a ha),Nat.mul_zero]
  · split_ifs at he with c
    swap
    · cases he
    rw [Bool.and_eq_true] at c
    have e := gives_apply (o := .pack _) rfl |>.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    simp only [List.map_cons,List.map_nil,AluOp.apply,cat] at e
    rcases he with rfl | rfl <;> simp only [Edge.Holds,reg_val,lot_val c.1,lot_val c.2,e,bits,Nat.mul_zero,Nat.mul_one,pow_zero,Nat.div_one,Nat.mod_mod]
    · rw [Nat.add_mul_mod_self_left,Nat.mod_mod]
    · rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)),Nat.zero_add,Nat.mod_mod]
  · obtain ⟨e1,e2⟩ := h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl <;> simp only [Edge.Holds,reg_val,e1,e2,look,bits,Nat.mul_zero,Nat.mul_one,pow_zero,Nat.div_one,Nat.mod_mod]
  · simp only [List.mem_singleton] at he
    subst he
    exact Holds.low h
  · split_ifs at he with c
    swap
    · cases he
    rw [List.mem_singleton.mp he]
    have e := gives_apply (o := .mov) rfl |>.mp h
    simp only [Edge.Holds,reg_val,lot_val c,e]
    rfl
  · cases he

/-- The same 32 bits are the same halves. -/
def halves : Edge → List Edge
  | .same (.reg a i 32) (.reg x j 32) => (List.range 2).map fun h => .same (.reg a (2*i+h) 16) (.reg x (2*j+h) 16)
  | _ => []

/-- The scalar operations of a line. -/
def edges (i : Instr Nat) : List Edge := wholes i ++ (wholes i).flatMap halves

theorem bits_half {x a h : Nat} (hh : h < 2) : bits x (a+16*h) 16 = bits (bits x a 32) (16*h) 16 := by
  unfold bits
  rw [pow_add,← Nat.div_div_eq_div_mul]
  generalize x / 2^a = y
  rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl <;> omega

/-- **Each edge of a line holds** in a file that has the line's equation. -/
theorem eqAt.edge {F : Nat → Nat} {p : Nat} (h : eqAt F p) {e : Edge} (he : e ∈ edges (line p).2) : e.Holds F := by
  rcases List.mem_append.mp he with he | he
  · exact h.whole he
  obtain ⟨f,hf,he⟩ := List.mem_flatMap.mp he
  have := h.whole hf
  unfold halves at he
  split at he
  · obtain ⟨h,hh,rfl⟩ := List.mem_map.mp he
    have hh := List.mem_range.mp hh
    simp only [Edge.Holds,reg_val] at this ⊢
    rw [show ∀ i, 16*(2*i+h) = 32*i+16*h by intro i; ring,show ∀ i, 16*(2*i+h) = 32*i+16*h by intro i; ring,bits_half hh,bits_half hh,this]
  · cases he

/-! ## What a number is made of -/

/-- How some lines make a number from numbers that they do not make. -/
inductive Term
  | leaf (x : Num)
  | one (f : Float.Fmt) (o : Arith) (a : Term)
  | two (f : Float.Fmt) (o : Arith) (a b : Term)
  | cast (f g : Float.Fmt) (a : Term)
  | approx (g : Float.Fn) (a : Term)
  deriving DecidableEq

/-- `v` is a value of the term. -/
def Term.Has (F : Nat → Nat) : Term → Nat → Prop
  | .leaf x, v => v = x.val F
  | .one f o a, v => ∃ u, a.Has F u ∧ Calc f o [u] v
  | .two f o a b, v => ∃ u u', a.Has F u ∧ b.Has F u' ∧ Calc f o [u,u'] v
  | .cast f g a, v => ∃ u, a.Has F u ∧ Cast f g u v
  | .approx g a, v => ∃ u, a.Has F u ∧ Float.Holds g true [u] v

def Edge.out : Edge → Num
  | .flt _ _ _ y | .cast _ _ _ y | .approx _ _ y | .same _ y => y

/-- The term of a number, by at most `n` edges on a way. -/
def term (E : List Edge) : Nat → Num → Term
  | 0, x => .leaf x
  | n+1, x => match E.find? fun e => decide (e.out = x) with
    | some (.same a _) => term E n a
    | some (.flt f o [a] _) => .one f o (term E n a)
    | some (.flt f o [a,b] _) => .two f o (term E n a) (term E n b)
    | some (.cast f g a _) => .cast f g (term E n a)
    | some (.approx g a _) => .approx g (term E n a)
    | _ => .leaf x

theorem term_has {F : Nat → Nat} {E : List Edge} (h : ∀ e ∈ E, e.Holds F) : ∀ (n : Nat) (x : Num), (term E n x).Has F (x.val F)
  | 0, _ => rfl
  | n+1, x => by
    unfold term
    have ih := term_has h n
    cases hf : E.find? fun e => decide (e.out = x) with
    | none => rfl
    | some e =>
      have hx : e.out = x := of_decide_eq_true (List.find?_some (p := fun e : Edge => decide (e.out = x)) hf)
      have he := h e (List.mem_of_find?_eq_some hf)
      cases e with
      | same a y => cases hx; exact (show y.val F = _ from he) ▸ ih a
      | cast f g a y => cases hx; exact ⟨_,ih a,he⟩
      | approx g a y => cases hx; exact ⟨_,ih a,he⟩
      | flt f o xs y =>
        cases hx
        match xs with
        | [] => rfl
        | [a] => exact ⟨_,ih a,he⟩
        | [a,b] => exact ⟨_,_,ih a,ih b,he⟩
        | _ :: _ :: _ :: _ => rfl

/-- The edges of some lines. -/
noncomputable def edgesAt (ps : List Nat) : List Edge := ps.flatMap fun p => edges (line p).2

/-- **A number is what the lines make it.** -/
theorem made {F : Nat → Nat} {ps : List Nat} (h : ∀ p ∈ ps, eqAt F p) {n : Nat} {x : Num} {T : Term} (e : term (edgesAt ps) n x = T) : T.Has F (x.val F) :=
  e ▸ term_has (fun e he => by obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp he; exact (h p hp).edge he) n x

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.made
