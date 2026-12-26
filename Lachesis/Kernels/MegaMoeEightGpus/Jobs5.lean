import Kernels.MegaMoeEightGpus.Jobs4
import Kernels.MegaMoeEightGpus.ToldB
import Kernels.MegaMoeEightGpus.Sole

/-!
# Drawing a ticket

One lane of the warp, always the same, adds 1 to a counter (eight lines), and all lanes hear at the next line, a shuffle, what it has read. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Arith Look

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- A draw: the election, the jump past the atomic, the atomic; the head's number that the shuffle behind it sends; the loop, the matrix, and whether it asks at home. -/
structure Pull_ where
  K : Nat
  b : Nat
  p : Nat
  v : Nat
  m : Nat
  two : Bool
  own : Bool
def pulls : List Pull_ := [⟨1143, 1147, 1149, 115616, 0, false, true⟩, ⟨1167, 1171, 1173, 116128, 0, false, false⟩, ⟨2800, 2804, 2807, 137376, 1, false, true⟩, ⟨2827, 2831, 2833, 137888, 1, false, false⟩, ⟨2946, 2950, 2952, 139168, 1, true, true⟩, ⟨2973, 2977, 2979, 139680, 1, true, false⟩,
  ⟨3138, 3142, 3144, 141728, 2, true, true⟩, ⟨3166, 3170, 3172, 142240, 2, true, false⟩]
/-- The side that a draw asks, of a pair at home on side `h`. -/
def Pull_.side (d : Pull_) (h : Nat) : Nat := if d.own then h else 1 - h
/-- The counter of a loop, a matrix and a side, in bytes from the buffer's first: 28 to 40 the experts', 44 to 56 the shared one's. -/
def ctrOf (m : Nat) (two : Bool) (q : Nat) : Nat := (if m = 1 then 28 else 44) + (if two then 8 else 0) + 4 * q

def offT_ : Term := .binary (.and 64) (.unary (.cvt 64 32 false) (.binary (.shl 32) (.var 3) (.lit 1))) (.lit 4)
def Pull_.addr (d : Pull_) : Term := .disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (if d.own then offT_ else .binary (.xor 64) offT_ (.lit 4))) (.lit (ctrOf d.m d.two 0))) 64 0
/-- What the text says of a draw. -/
def Pull_.ok (d : Pull_) : Bool := soleOk d.K d.p &&
  (match line d.p with | (none, .atom (.strong (.relaxed, .relaxed) .gpu) (.sp .global) 4 (.alu (.add 32)) _ a [.reg r]) => srcAt d.p a d.addr && srcAt d.p (.reg r) (.lit 1) | _ => false) &&
  (match line (d.p + 1) with | (none, .shfl .idx x q a e (.imm 31) _) => !Nat.beq x q && srcAt (d.p + 1) a (.var d.v) && srcAt (d.p + 1) e (.var (ans d.K 0)) | _ => false) &&
  brOk d.b (d.p + 1) (.binary (.setp .eq 32 false) (.var (ans (d.K + 1) 0)) (.lit 0)) && decide (predT (d.p + 1) = [d.b, d.p]) && (cutOf (d.p + 1)).isSome && decide ((d.v, some (.var (ans d.p 0))) ∈ edge d.p (d.p + 1)) &&
  domOk d.K [(d.K + 1, d.p + 2)] && Nat.beq (headOf d.b) (headOf d.p) && Nat.ble (headOf d.p) d.K && Nat.blt (d.K + 1) d.b && Nat.blt d.b d.p && Nat.blt 118 d.K && Nat.blt (d.p + 1) tlen && Nat.ble 100000 d.v
theorem pulls_ok : ∀ d ∈ pulls, d.ok = true := by decide +kernel
theorem pulls_hear : ∀ d ∈ pulls, ∀ h, hears h (d.p + 1) = some (d.m, d.two, d.side h) := by
  intro d hd h
  simp only [pulls, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
theorem pulls_all : ∀ s ∈ shuffles, s ≠ 2652 → s ≠ 2677 → ∃ d ∈ pulls, d.p + 1 = s := by decide
theorem pulls_low : ∀ d ∈ pulls, d.m < 3 ∧ (d.p = 1149 ∨ d.p = 1173 ∨ d.p = 2807 ∨ d.p = 2833 ∨ d.p = 2952 ∨ d.p = 2979 ∨ d.p = 3144 ∨ d.p = 3172) := by decide
theorem ctr_low : ∀ m < 3, ∀ two : Bool, ∀ q < 2, 28 ≤ ctrOf m two q ∧ ctrOf m two q + 4 ≤ 60 ∧ ctrOf m two q % 4 = 0 := by decide
theorem off_num_ : ∀ c < 148, offT_.eval (fun _ => c) = 4 * (c / 2 % 2) ∧ (Term.binary (.xor 64) offT_ (.lit 4)).eval (fun _ => c) = 4 * (1 - c / 2 % 2) := by decide +kernel

structure Pull_.Text (d : Pull_) : Prop where
  sole : soleOk d.K d.p = true
  atom : ∃ x a r ta tr, line d.p = (none, .atom (.strong (.relaxed, .relaxed) .gpu) (.sp .global) 4 (.alu (.add 32)) x a [.reg r]) ∧ rd (bankAt d.p) a = some ta ∧ rd (bankAt d.p) (.reg r) = some tr ∧ (∀ ρ, ta.eval ρ = d.addr.eval ρ) ∧ ∀ ρ, tr.eval ρ = 1
  hear : ∃ x q a e m ta te, line (d.p + 1) = (none, .shfl .idx x q a e (.imm 31) m) ∧ x ≠ q ∧ rd (bankAt (d.p + 1)) a = some ta ∧ rd (bankAt (d.p + 1)) e = some te ∧ (∀ ρ, ta.eval ρ = ρ d.v) ∧ ∀ ρ, te.eval ρ = ρ (ans d.K 0)
  past : brOk d.b (d.p + 1) (.binary (.setp .eq 32 false) (.var (ans (d.K + 1) 0)) (.lit 0)) = true
  preds : predT (d.p + 1) = [d.b, d.p] ∧ (cutOf (d.p + 1)).isSome = true ∧ (d.v, some (.var (ans d.p 0))) ∈ edge d.p (d.p + 1)
  dom : domOk d.K [(d.K + 1, d.p + 2)] = true
  ord : headOf d.b = headOf d.p ∧ headOf d.p ≤ d.K ∧ d.K + 1 < d.b ∧ d.b < d.p ∧ 118 < d.K ∧ d.p + 1 < tlen ∧ 100000 ≤ d.v
theorem draw_text {d : Pull_} (h : d ∈ pulls) : d.Text := by
  have h0 := pulls_ok d h
  unfold Pull_.ok at h0
  simp only [Bool.and_eq_true, decide_eq_true_eq, ble_dec, blt_dec, beq_dec] at h0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩ := h0
  refine ⟨h1, ?_, ?_, h4, ⟨h5, h6, h7⟩, h8, h9, h10, h11, h12, h13, h14, h15⟩
  · split at h2
    · rename_i x a r hl
      rw [Bool.and_eq_true] at h2
      obtain ⟨ta, a1, a2⟩ := srcAt_is h2.1
      obtain ⟨tr, b1, b2⟩ := srcAt_is h2.2
      exact ⟨x, a, r, ta, tr, hl, a1, b1, a2, b2⟩
    · cases h2
  · split at h3
    · rename_i x q a e m hl
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_dec, decide_eq_false_iff_not] at h3
      obtain ⟨ta, a1, a2⟩ := srcAt_is h3.1.2
      obtain ⟨te, b1, b2⟩ := srcAt_is h3.2
      exact ⟨x, q, a, e, m, ta, te, hl, h3.1.1, a1, b1, a2, b2⟩
    · cases h3

/-- What a draw does: it adds one to the counter and gives its number. -/
abbrev addOne (k : Job) (o : Nat) (v : Val) : Ev Loc := .acc ⟨bytesOf k k.r o 4, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [1] 4) (some .ret) v⟩

namespace World
variable {d : Pull_}
theorem side_lt (d : Pull_) (t : Thread k) : d.side (home t) < 2 := by have := home_lt t; unfold Pull_.side; split <;> omega

theorem pull_rec (hd : d ∈ pulls) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = d.p) :
    ∃ u q, (W.runs t)[i] = ⟨[[addOne k (ctrOf d.m d.two (d.side (home t))) u]], []⟩ ∧ W.ρ t (i + 1) (ans d.p 0) = u.loaded 4 q := by
  have X := draw_text hd
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := X.ord
  obtain ⟨x, a, r, ta, tr, l1, l2, l3, l4, l5⟩ := X.atom
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hln := (congrArg line hpc).trans l1
  have hb := buf_at hi.le hp (by omega) (by omega)
  have h64 := (W.set.buf_low W.set.gpu).1
  have hc := W.set.cta t
  have h3 : W.ρ t i 3 = t.1.val := cta_num hi.le
  obtain ⟨m1, m2, m3⟩ := ctr_low d.m (pulls_low d hd).1 d.two _ (side_lt d t)
  have hoff : (if d.own then offT_ else .binary (.xor 64) offT_ (.lit 4)).eval (W.ρ t i) = 4 * d.side (home t) := by
    have := off_num_ _ hc
    unfold Pull_.side home
    split
    · refine Eq.trans ?_ this.1; simp only [offT_, Term.eval, h3]
    · refine Eq.trans ?_ this.2; simp only [offT_, Term.eval, h3]
  have hva : (W.st t i).val (env k t) a = some (C.buffer k.r k.r + ctrOf d.m d.two (d.side (home t))) := by
    rw [rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t i).pc) a = some ta by rw [show (W.st t i).pc = d.p from hpc]; exact l2), l4]
    unfold Pull_.addr
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
    simp only [Term.eval, op_add]
    rw [show Term.eval (W.ρ t i) (if d.own = true then offT_ else Term.binary (AluOp.xor 64) offT_ (Term.lit 4)) = _ from hoff, hb]
    have : ctrOf d.m d.two (d.side (home t)) = ctrOf d.m d.two 0 + 4 * d.side (home t) := by unfold ctrOf; omega
    unfold At.size at h64
    rw [this] at m2 ⊢
    congr 1; omega
  have hvr : [Src.reg r].mapM ((W.st t i).val (env k t)) = some [1] := by
    have := rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t i).pc) (.reg r) = some tr by rw [show (W.st t i).pc = d.p from hpc]; exact l3)
    rw [l5] at this
    simp [this]
  obtain ⟨u, q, h1, h2⟩ := N.rec_atom hln hva (W.set.bytes_buf t W.set.gpu (by unfold At.size; omega) (by decide) (by decide) m3) hvr rfl
  refine ⟨u, q, h1, ?_⟩
  have g := (W.way t).gave hi (k := 0) (r := x) (by rw [hln]; rfl) (by decide)
  rw [show (W.st t i).pc = d.p from hpc, h2] at g
  exact g

/-- **A draw done**: event `e` is thread `t`'s at record `i`, and it read `x`. -/
structure Tix (W : World k C) (d : Pull_) (t : Thread k) (i : Nat) (e : W.E) (x : Nat) : Prop where
  mem : d ∈ pulls
  ev : W.H.ev e = .own t (t, i) 0 (addOne k (ctrOf d.m d.two (d.side (home t))) (.num x))
  pc : W.pc t i = d.p
  lt : i < (W.runs t).length
  past : W.Past t i
end World
end Lachesis.MegaMoeEightGpus
