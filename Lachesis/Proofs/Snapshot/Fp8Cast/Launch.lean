import Proofs.Snapshot.Fp8Cast.Place
import Proofs.Snapshot.Fp8Cast.Compiled
import Proofs.Snapshot.Fp8Cast.Pipeline.Bars
import Proofs.Kit.Warp.Slots
import Proofs.Kit.Warp.Inputs

/-! # A launch of the cast

What the contract gives, the thread's addresses, and the values its lines' names take. -/

namespace Lachesis.Cast
open Front Flow Pipeline

variable {ℓ : KLaunch}

/-- The contract, read off its conjunction. -/
structure Host (ℓ : KLaunch) : Prop where
  admits : ℓ.Admits program
  block : ℓ.block = (128,1,1)
  cluster : ℓ.cluster = (1,1,1)
  some_ : 0 < N ℓ
  whole : N ℓ % 16384 = 0
  grid : ℓ.grid = (N ℓ / 16384,1,1)
  input_al : input ℓ % 16 = 0
  output_al : output ℓ % 16 = 0
  float_al : ∀ p ∈ [amax ℓ,scaleInv ℓ,scale ℓ,noop ℓ], p % 4 = 0
  inv : scaleInv ℓ ≠ 0
  flag : ∀ p ∈ float? (noop ℓ), Held ℓ program p
  held : ¬Skipped ℓ program → ∀ p ∈ read ℓ, Held ℓ program p
  room : ∀ p ∈ written ℓ, ∀ j < p.2, (ℓ.allocLoc 1 (p.1 + j)).isSome
  apart : (written ℓ).Pairwise Apart
  clear : ∀ p ∈ written ℓ, ∀ q ∈ (input ℓ, 2 * N ℓ) :: float? (scale ℓ) ++ float? (noop ℓ), Apart p q

theorem host (h : Contract ℓ program) : Host ℓ := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := h
  exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩

namespace Host
variable (h : Host ℓ) {t : Thread ℓ}
include h

theorem threads : ℓ.nthreads = 128 := by rw [KLaunch.nthreads,h.block]; rfl
theorem blocks : ℓ.nctas = N ℓ / 16384 := by rw [KLaunch.nctas,h.grid]; simp [PTX.vol]
theorem tid (t : Thread ℓ) : t.2.val < 128 := h.threads ▸ t.2.isLt
theorem cta (t : Thread ℓ) : t.1.val * 16384 + 16384 ≤ N ℓ := by
  have := t.1.isLt; have := h.blocks; have := h.whole; omega

theorem window (t : Thread ℓ) : ((ℓ.prog program).env t).window = 0 := by
  change (ℓ.clusters).rank t.1 * PTX.ctaSharedWindow = 0
  rw [KLaunch.clusters,h.cluster,Clusters.rank_one,Nat.zero_mul]

theorem locate_shared (t : Thread ℓ) {al a : Nat} (lt : a < 25648) :
    ((ℓ.prog program).env t).locate (.sp .shared) al a = program.V.locate t.1 t.2 .shared al a := by
  change ℓ.locate program t.1 t.2 (.sp .shared) al a = _
  have dyn : program.vars ℓ.dyn = program.V := by
    unfold KDecoded.vars; rw [no_ext]; simp
  simp only [KLaunch.locate,Vars.locateIn,dyn]
  have w : PTX.ctaSharedWindow = 2^24 := rfl
  rw [KLaunch.clusters,h.cluster,Clusters.rank_one,w,ite_eq_left (by omega),Nat.mod_eq_of_lt (by omega)]

omit h in
theorem bytes_each {L : Type} {e : Env Nat L} {w : Win} {al k a : Nat} {fp : List L} {f : Nat → L} (hb : e.bytes w al k a = some fp)
    (each : ∀ j < k, ∀ l, e.locate w 1 (a+j) = some l → l = f (a+j)) :
    fp = (List.range k).map (fun j => f (a+j)) ∧ ∀ j < k, e.locate w 1 (a+j) = some (f (a+j)) := by
  obtain ⟨_,-,hb⟩ := Option.bind_eq_some_iff.mp hb
  have len := Warp.mapM_length hb
  rw [List.length_range] at len
  have at_ (j : Nat) (lt : j < k) : e.locate w 1 (a+j) = some (f (a+j)) ∧ fp[j]? = some (f (a+j)) := by
    have := Warp.mapM_getElem hb j
    rw [List.getElem?_range lt,Option.bind_some,List.getElem?_eq_getElem (by omega)] at this
    have eq := each j lt _ this.symm
    rw [eq] at this
    exact ⟨this.symm,by rw [List.getElem?_eq_getElem (by omega),eq]⟩
  refine ⟨List.ext_getElem? fun j => ?_,fun j lt => (at_ j lt).1⟩
  rcases Nat.lt_or_ge j k with lt|ge
  · rw [(at_ j lt).2]; simp [lt]
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simpa using ge)]

/-- A shared access's bytes are the block's, from its address on. -/
theorem bytes_shared {t : Thread ℓ} {al k a : Nat} {fp : List Loc} (hb : ((ℓ.prog program).env t).bytes (.sp .shared) al k a = some fp)
    (hi : a + k ≤ 25648) : fp = (List.range k).map (fun j => sh t.1 (a+j)) :=
  (bytes_each hb fun j lt l hl => by
    rw [h.locate_shared t (by omega)] at hl; exact (Cast.locate_shared hl).2).1

theorem bytes_shared_some (t : Thread ℓ) {al k a : Nat} (ok : Aligned al a) (lo : 1024 ≤ a) (hi : a + k ≤ 25648) :
    ((ℓ.prog program).env t).bytes (.sp .shared) al k a = some ((List.range k).map fun j => sh t.1 (a+j)) := by
  unfold Env.bytes
  rw [h.locate_shared t (by rcases ok with h|h|h <;> omega),Option.bind_eq_bind]
  simp only [locate_aligned ok,guard,ite_true]
  exact Front.mapM_some fun j hj => by
    have := List.mem_range.mp hj
    rw [h.locate_shared t (by omega),locate_sh (by omega)]

omit h in
theorem locate_global (t : Thread ℓ) (al a : Nat) : ((ℓ.prog program).env t).locate (.sp .global) al a = ℓ.allocLoc al a := by
  have none : (program.vars ℓ.dyn).locateIn (ℓ.clusters) t.1 t.2 (.sp .global) al a = none := by
    simp only [Vars.locateIn,program.vars_locate _ (sp := .global) (by decide),
      KDecoded.locate_none others (fun q hq => by simpa using (List.mem_filter.mp hq).2) (sp := .global) (by decide) (by decide)]
  change ℓ.locate program t.1 t.2 (.sp .global) al a = _
  simp only [KLaunch.locate,none]

omit h in
theorem bytes_global {t : Thread ℓ} {al k a : Nat} {fp : List Loc} (hb : ((ℓ.prog program).env t).bytes (.sp .global) al k a = some fp) :
    fp = (List.range k).map (fun j => gl ℓ (a+j)) ∧ ∀ j < k, ℓ.allocLoc 1 (a+j) = some (gl ℓ (a+j)) := by
  obtain ⟨eq,all⟩ := bytes_each (f := gl ℓ) hb fun j _ l hl => by rw [locate_global] at hl; rw [gl,hl]; rfl
  exact ⟨eq,fun j lt => locate_global t 1 (a+j) ▸ all j lt⟩

omit h in
theorem bytes_global_some (t : Thread ℓ) {al k a : Nat} (ok : a % al = 0) (pos : 0 < k) (all : ∀ j < k, (ℓ.allocLoc 1 (a+j)).isSome) :
    ((ℓ.prog program).env t).bytes (.sp .global) al k a = some ((List.range k).map fun j => gl ℓ (a+j)) := by
  unfold Env.bytes
  have first : ℓ.allocLoc al a = ℓ.allocLoc 1 a := by unfold KLaunch.allocLoc; rw [ite_eq_left ok,ite_eq_left (Nat.mod_one a)]
  rw [locate_global,Option.bind_eq_bind,first]
  have := all 0 pos
  rw [Nat.add_zero] at this
  simp only [this,guard,ite_true]
  refine Front.mapM_some fun j hj => ?_
  obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp (all j (List.mem_range.mp hj))
  rw [locate_global,gl,hl]; rfl

end Host

/-! ## Names -/

/-- The number at `noop` when the kernel starts. -/
noncomputable def asked (ℓ : KLaunch) : Nat := bytesNum ((List.range 4).map fun j => ℓ.init program (gl ℓ (noop ℓ + j)))

/-- What the launch names, the lines that load an argument or the number at `noop` among it. -/
noncomputable def given (ℓ : KLaunch) (t : Thread ℓ) : Valuation
  | 0 => input ℓ | 1 => output ℓ | 2 => amax ℓ | 3 => scaleInv ℓ | 4 => scale ℓ | 5 => noop ℓ | 9 => asked ℓ
  | 2000 => t.2 | 2001 => t.1
  | 2002 => (input ℓ + 32768 * t.1) % 2^64 | 2003 => (output ℓ + 16384 * t.1) % 2^64
  | 2004 => 1024 + 2 * t.2 | 2005 => 17408 + t.2
  | _ => 0

variable {runs : Thread ℓ → List (StepOut Loc)}

/-- The value of each name in a thread's run. -/
noncomputable def value {t : Thread ℓ} (x : Tape ((ℓ.prog program).env t) (runs t)) : Valuation := fun v =>
  if v = SCALE then (if scale ℓ = 0 then one else Script.names x 2000 (given ℓ t) 18) else Script.names x 2000 (given ℓ t) v

/-- `noop`'s test: whether the number read there is 1. -/
def isOne (y : Nat) : Bool := (AluOp.fsetp ⟨false,true,false,false⟩ Float.f32 false 1).apply [y,one] == 1

def kindOf (ℓ : KLaunch) (t : Thread ℓ) (y : Nat) : Kind where
  noop := if noop ℓ = 0 then .absent else if isOne y then .skip else .cast
  scale := scale ℓ != 0
  amax := amax ℓ != 0
  lead := t.2.val == 0
  head := t.2.val % 32 == 0
  first := t.2.val < 32
  four := t.2.val ≤ 3
  home := t.2.val == 0 && t.1.val == 0

theorem kind_mem (ℓ : KLaunch) (t : Thread ℓ) (y : Nat) : kindOf ℓ t y ∈ kinds := by
  have all : ∀ (n : Noop) (s a : Bool) (z : Bool × Bool × Bool × Bool × Bool), z ∈ [(true,true,true,true,true),(true,true,true,true,false),(false,false,true,true,false),(false,false,true,false,false),
      (false,true,false,false,false),(false,false,false,false,false)] → (⟨n,s,a,z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2⟩ : Kind) ∈ kinds := by
    intro n s a z hz
    cases n <;> cases s <;> cases a <;> revert z <;> decide
  refine all _ _ _ (t.2.val == 0,t.2.val % 32 == 0,decide (t.2.val < 32),decide (t.2.val ≤ 3),t.2.val == 0 && t.1.val == 0) ?_
  generalize t.2.val = τ
  generalize t.1.val = u
  rcases (by omega : τ = 0 ∨ 0 < τ ∧ τ ≤ 3 ∨ 3 < τ ∧ τ < 32 ∨ 32 ≤ τ) with rfl|h|h|h
  · cases u <;> simp
  · have h1 : ¬τ = 0 := by omega
    have h2 : ¬τ % 32 = 0 := by omega
    have h3 : τ < 32 := by omega
    simp [h1,h2,h3,h.2]
  · have h1 : ¬τ = 0 := by omega
    have h2 : ¬τ % 32 = 0 := by omega
    have h3 : ¬τ ≤ 3 := by omega
    simp [h1,h2,h3,h.2]
  · have h1 : ¬τ = 0 := by omega
    have h2 : ¬τ < 32 := by omega
    have h3 : ¬τ ≤ 3 := by omega
    by_cases h4 : τ % 32 = 0 <;> simp [h1,h2,h3,h4]

/-! ## The rules hold -/

def allRules (k : Kind) : Rules := places ++ opening k.noop k.scale ++ leading k.lead ++ closing k ++ scaling k.scale

theorem legs_rules (k : Kind) : ∀ l ∈ legs k, ∀ z ∈ l.rules, z ∈ allRules k := by
  intro l hl z hz
  unfold legs at hl
  unfold allRules
  simp only [List.mem_append]
  rcases List.mem_cons.mp hl with rfl|hl
  · exact .inl (.inl (.inl (.inr hz)))
  split at hl
  · simp at hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [readyLeg,castLeg,turnLeg,endLeg,List.mem_append] at hz
  all_goals tauto

private theorem test0 (c : Cmp) (w x y : Nat) (hx : x < 2^w) (hy : y < 2^w) :
    (AluOp.setp c w false).apply [x,y] = if c.test x y then 1 else 0 := by
  simp only [AluOp.apply,Cmp.on,Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]

private theorem ne0 (x : Nat) (b : Bool) (h : x < 2^32) (hb : b = true ↔ x = 0) :
    (AluOp.setp .ne 32 false).apply [x,0] = (!b).toNat := by
  rw [test0 _ _ _ _ h (by decide)]
  cases b <;> simp_all [Cmp.test]

private theorem eq0 (w x : Nat) (b : Bool) (h : x < 2^w) (hb : b = true ↔ x = 0) :
    (AluOp.setp .eq w false).apply [x,0] = b.toNat := by
  rw [test0 _ _ _ _ h (Nat.two_pow_pos w)]
  cases b <;> simp_all [Cmp.test]

theorem arg_lt (h : Host ℓ) (i : Nat) : ℓ.args.getD i 0 < 2^64 := by
  obtain ⟨-,-,len,all,-⟩ := h.admits
  rcases Nat.lt_or_ge i ℓ.args.length with lt|ge
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt,Option.getD_some]
    have lt' : i < program.params.length := len ▸ lt
    have mem : (program.params[i],ℓ.args[i]) ∈ program.params.zip ℓ.args :=
      List.mem_iff_getElem.mpr ⟨i,by rw [List.length_zip]; omega,by rw [List.getElem_zip]⟩
    have size : program.params[i].size = 8 := by
      have := List.mem_map_of_mem (f := fun v : Var => (v.base,v.size,v.align)) (List.getElem_mem lt')
      rw [param_layout] at this
      simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at this
      omega
    have := all _ _ mem
    rwa [size] at this
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none ge]; decide

theorem Host.cta_lt (h : Host ℓ) (t : Thread ℓ) : t.1.val < 2^31 := by
  have := h.admits.1.1
  rw [h.grid] at this
  have := t.1.isLt
  have := h.blocks
  dsimp only at *
  omega

private theorem mul16384 {c : Nat} (h : c < 2^31) : (AluOp.mulWide 32 false).apply [c,16384] = c * 16384 := by
  simp only [AluOp.apply,product,ofInt,Bool.false_eq_true,ite_false]
  rw [Nat.mod_eq_of_lt (show c < 2^32 by omega),show 16384 % 2^32 = 16384 from rfl]
  omega

theorem rules_ok (h : Host ℓ) {t : Thread ℓ} {x : Tape ((ℓ.prog program).env t) (runs t)}
    (args : ∀ v < 6, value x v = given ℓ t v) :
    ∀ z ∈ allRules (kindOf ℓ t (value x 9)), z.1.eval (value x) = z.2.eval (value x) := by
  have τ := h.tid t
  have far (v : Nat) (hv : 2000 ≤ v) (ne : v ≠ SCALE) : value x v = given ℓ t v := by
    unfold value Script.names
    simp only [ne,ite_false,show ¬v < 2000 by omega]
  have a0 := args 0 (by decide); have a1 := args 1 (by decide); have a2 := args 2 (by decide)
  have a3 := args 3 (by decide); have a4 := args 4 (by decide); have a5 := args 5 (by decide)
  have ht := far TID (by decide) (by decide); have hc := far CTA (by decide) (by decide)
  have hs := far SRC (by decide) (by decide); have hd := far DST (by decide) (by decide)
  have hi := far IN (by decide) (by decide); have ho := far OUT (by decide) (by decide)
  simp only [given] at a0 a1 a2 a3 a4 a5 ht hc hs hd hi ho
  have u := h.cta_lt t
  intro z hz
  simp only [allRules,places,opening,leading,closing,scaling,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at hz
  rcases hz with rfl|rfl|rfl|rfl|hz|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  case inr.inr.inr.inr.inl =>
    split at hz
    · cases hz
    rename_i pass
    obtain rfl := List.mem_singleton.mp hz
    simp only [Term.eval,bit]
    have two : (AluOp.fsetp ⟨false,true,false,false⟩ Float.f32 false 1).apply [value x 9,one] = (isOne (value x 9)).toNat := by
      simp only [isOne,AluOp.apply]
      split <;> rfl
    rw [two]
    congr 1
    unfold kindOf at pass ⊢
    split at pass
    · exact (pass rfl).elim
    · split <;> simp_all
  all_goals simp only [Term.eval,bit,a0,a1,a2,a3,a4,a5,ht,hc,hs,hd,hi,ho]
  · rw [mul16384 u]; simp only [AluOp.apply]; rw [show Nat.min (1 % 2^32) 64 = 1 from rfl,Nat.shiftLeft_eq]; omega
  · rw [mul16384 u]; simp only [AluOp.apply]; congr 1; omega
  · simp only [AluOp.apply]; rw [show Nat.min (1 % 2^32) 32 = 1 from rfl,Nat.shiftLeft_eq]; omega
  · simp only [AluOp.apply]; omega
  · refine eq0 _ _ _ (arg_lt h 6) ?_
    unfold kindOf
    split <;> simp_all
    split <;> simp
  · exact eq0 _ _ _ (arg_lt h 4) (by simp [kindOf])
  · exact ne0 _ _ (by omega) (by simp [kindOf])
  · exact eq0 _ _ _ (by omega) (by simp [kindOf])
  · exact eq0 _ _ _ (arg_lt h 2) (by simp [kindOf])
  · have : (AluOp.and 32).apply [t.2.val,31] = t.2.val % 32 := by
      simp only [AluOp.apply]
      rw [show 31 = 2^5 - 1 from rfl,Nat.and_two_pow_sub_one_eq_mod]; omega
    rw [this]
    exact ne0 _ _ (by omega) (by simp [kindOf])
  · have : (AluOp.shr 32 false).apply [t.2.val,5] = t.2.val / 32 := by
      simp only [AluOp.apply,Bool.false_eq_true,ite_false]
      rw [show Nat.min (5 % 2^32) 32 = 5 from rfl,Nat.shiftRight_eq_div_pow]; omega
    rw [this]
    exact ne0 _ _ (by omega) (by simp [kindOf])
  · rw [test0 _ _ _ _ (by omega) (by decide)]
    simp only [Cmp.test,kindOf]
    by_cases h3 : t.2.val ≤ 3
    · simp [h3]
    · simp [h3]
  · have : (AluOp.or 32).apply [t.2.val,t.1.val] = t.2.val ||| t.1.val := by
      simp only [AluOp.apply]
      exact Nat.mod_eq_of_lt (Nat.or_lt_two_pow (by omega) (by omega))
    rw [this]
    exact eq0 _ _ _ (Nat.or_lt_two_pow (by omega) (by omega)) (by simp [kindOf,Nat.or_eq_zero_iff])
  · exact eq0 _ _ _ (arg_lt h 3) (by simpa using h.inv)
  · have sc : value x SCALE = if scale ℓ = 0 then one else value x 18 := by
      unfold value; simp only [ite_true,show (18 : Nat) ≠ SCALE by decide,ite_false]
    rw [sc]
    by_cases hs : scale ℓ = 0 <;> simp [kindOf,hs,Term.eval]

/-! ## Every thread follows its script -/

/-- The parameter each of the first six lines loads. -/
def slot (p : Nat) : Nat := [262144,524288,786432,1048576,1310720,1835008].getD p 0

theorem param_lines : ∀ p < 6, ∃ d, program.body[p]? = some (none,.ld .weak (.sp .param) 8 [d] (.imm (slot p))) ∧
    Warp.slotAt 262144 program 8 1 (slot p) := by
  have go (p d : Nat) (h : program.body[p]? = some (none,.ld .weak (.sp .param) 8 [d] (.imm (slot p))))
      (h' : Warp.slotAt 262144 program 8 1 (slot p) = true) : ∃ d, program.body[p]? = some (none,.ld .weak (.sp .param) 8 [d] (.imm (slot p))) ∧
        Warp.slotAt 262144 program 8 1 (slot p) := ⟨d,h,h'⟩
  intro p hp
  match p, hp with
  | 0, _ => exact go 0 2 (by by_reduction) (by by_reduction)
  | 1, _ => exact go 1 3 (by by_reduction) (by by_reduction)
  | 2, _ => exact go 2 4 (by by_reduction) (by by_reduction)
  | 3, _ => exact go 3 5 (by by_reduction) (by by_reduction)
  | 4, _ => exact go 4 6 (by by_reduction) (by by_reduction)
  | 5, _ => exact go 5 7 (by by_reduction) (by by_reduction)

theorem value_named {t : Thread ℓ} (x : Tape ((ℓ.prog program).env t) (runs t)) : Script.Named x (value x) := by
  intro i g z d v lt site dest val
  have small : ((x.st i).pc) < 1115 := by rw [← lines]; exact (List.getElem?_eq_some_iff.mp site).1
  have ne : (x.st i).pc ≠ SCALE := by unfold SCALE; omega
  unfold value
  rw [ite_eq_right ne]
  exact Script.named x goes_forward (size := 2000) (by rw [show ((ℓ.prog program).env t).code = program.body from rfl,lines]; decide) _ lt site dest val

theorem value_args (h : Host ℓ) (inputs : Warp.Inputs ℓ program runs) {t : Thread ℓ} (x : Tape ((ℓ.prog program).env t) (runs t)) :
    ∀ v < 6, value x v = given ℓ t v := by
  intro v hv
  have ne : v ≠ SCALE := by unfold SCALE; omega
  rcases Script.names_cases x 2000 (given ℓ t) v with eq|⟨i,lt,rfl⟩
  · unfold value; rw [ite_eq_right ne,eq]
  obtain ⟨d,site,slot_ok⟩ := param_lines _ hv
  have row := List.getElem?_eq_getElem lt
  have step := x.step row
  obtain ⟨cs,hc⟩ := took (g := none) site rfl step.fault step
  obtain ⟨len,all⟩ := Warp.slotAt.load (sem := .weak) (ds := [d]) slot_ok h.admits all_names (inputs row step (x.prior lt.le)) site rfl hc
  obtain ⟨⟨z,n⟩,rfl⟩ := List.length_eq_one_iff.mp len
  have hn := all 0 _ rfl
  have regs : (x.st (i+1)).regs d = some n := by
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hc
    obtain ⟨_,_,_,_,_,_,-,hc⟩ := hc
    rw [← hc]; simp [TState.set,TState.adv]
  rw [value_named x lt site rfl regs]
  dsimp only at hn
  rw [hn]
  have big (i : Nat) : ℓ.args.getD i 0 / 256^0 % 256^8 = ℓ.args.getD i 0 := by
    rw [pow_zero,Nat.div_one]; exact Nat.mod_eq_of_lt (arg_lt h i)
  generalize (x.st i).pc = p at hv
  match p, hv with
  | 0, _ => exact big 0
  | 1, _ => exact big 1
  | 2, _ => exact big 2
  | 3, _ => exact big 3
  | 4, _ => exact big 4
  | 5, _ => exact big 6

theorem begins (h : Host ℓ) {t : Thread ℓ} (x : Tape ((ℓ.prog program).env t) (runs t)) : Script.Meets x (value x) start 0 := by
  have far (v : Nat) (hv : 2000 ≤ v) (ne : v ≠ SCALE) : value x v = given ℓ t v := by
    unfold value Script.names
    simp only [ne,ite_false,show ¬v < 2000 by omega]
  have regs := (ℓ.kenv program t.1 t.2).initial
  refine ⟨by rw [x.start]; rfl,fun d v hv => ?_⟩
  rw [x.start]
  rcases Script.leave_mem hv with mem|none
  · simp only [start,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    have hu : t.1.val < ℓ.grid.1 := by
      have := t.1.isLt; have := h.blocks; have := h.grid; rw [this]; dsimp only; omega
    have hτ : t.2.val < ℓ.block.1 := by rw [h.block]; exact h.tid t
    rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨t.1.val,?_,by rw [Option.map_some,fits_term]; exact far CTA (by decide) (by decide)⟩
      change ((ℓ.prog program).env t).initial 0 = _
      refine (regs 0).trans ?_
      rw [sregs]
      exact congrArg some (Nat.mod_eq_of_lt hu)
    · refine ⟨t.2.val,?_,by rw [Option.map_some,fits_term]; exact far TID (by decide) (by decide)⟩
      change ((ℓ.prog program).env t).initial 1 = _
      refine (regs 1).trans ?_
      rw [sregs]
      exact congrArg some (Nat.mod_eq_of_lt hτ)
  · simp at none

/-- **Every thread of a launch follows its script.** -/
theorem follows (h : Host ℓ) (inputs : Warp.Inputs ℓ program runs) {t : Thread ℓ} (x : Tape ((ℓ.prog program).env t) (runs t)) :
    Script.Follows x (value x) (script (kindOf ℓ t (value x 9))) := by
  have code := Warp.env_code (d := program) t
  refine Script.follows (by rw [code]; exact goes_forward) (h.window t) (value_named x)
    (fun l hl z hz => rules_ok h (value_args h inputs x) z (legs_rules _ l hl z hz)) (by rw [code]; exact compiled (kind_mem _ _ _))
    (begins h x) (by rw [code]; exact finishes _)

noncomputable def story (h : Host ℓ) (inputs : Warp.Inputs ℓ program runs) (tape : ∀ t, Tape ((ℓ.prog program).env t) (runs t)) :
    Story ℓ program runs where
  fw := goes_forward
  tape := tape
  ρ t := value (tape t)
  w t := script (kindOf ℓ t (value (tape t) 9))
  follows t := follows h inputs (tape t)

end Lachesis.Cast
