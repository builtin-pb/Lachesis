import Kernels.Cast.Events
import Kernels.Cast.Pipeline.Once

/-! # A launch that casts, and its mbarriers

`Scene` is an execution of such a launch's runs, or the part of one a stall or a cut leaves. In it a wait at an mbarrier
that returned has seen the copy and every arrival. -/

namespace Lachesis.Cast
open Front Flow Pipeline Exec text
set_option maxRecDepth 8192

/-! ## Lines every thread runs -/

section Lines
variable {k : Kind} {q i : Nat} {z : Nat × Act Term} {l : Leg}

/-- The proxy fence before the bar that ends stage `q`, and that bar. -/
def guardLine (q : Nat) : Nat := [294,545,801,1042].getD q 0
def meetLine (q : Nat) : Nat := [295,546,802,1043].getD q 0

private theorem in_script (hl : l ∈ legs k) (hz : z ∈ l.acts) : z ∈ script k := List.mem_flatMap.mpr ⟨l,hl,hz⟩

private theorem cast_leg (go : k.noop ≠ .skip) (hq : q < 4) : castLeg q ∈ legs k := by
  simp only [legs,ite_eq_right go]
  interval_cases q <;> simp

private theorem ready_leg (go : k.noop ≠ .skip) : readyLeg k.lead k.scale ∈ legs k := by simp [legs,ite_eq_right go]
private theorem turn_leg (go : k.noop ≠ .skip) (hq : q < 3) : turnLeg k.lead q ∈ legs k := by
  simp only [legs,ite_eq_right go]
  interval_cases q <;> simp
private theorem end_leg (go : k.noop ≠ .skip) : endLeg k ∈ legs k := by simp [legs,ite_eq_right go]

variable (go : k.noop ≠ .skip) (hq : q < 4)
include go hq

theorem has_await : (awaitLine q,.wait (.lit (25600 + 8*q))) ∈ script k :=
  in_script (cast_leg go hq) (by simp [castLeg,awaitLine])
theorem has_guard : (guardLine q,flush) ∈ script k := in_script (cast_leg go hq) (by simp [castLeg,guardLine])
theorem has_cast (hi : i < 32) (hz : z ∈ cast q i) : z ∈ script k :=
  in_script (cast_leg go hq) (by
    simp only [castLeg,stage,List.mem_append,List.mem_flatMap,List.mem_range]; exact .inl (.inr ⟨i,hi,hz⟩))

omit hq in
theorem has_factor (sc : k.scale = true) : (18,.load (.sp .global) 4 (.disp (.var 4) 64 0)) ∈ script k :=
  in_script (l := openLeg k.noop k.scale) (by simp [legs]) (by simp [openLeg,go,sc])
omit hq in
theorem has_raise (am : k.amax = true) (lead : k.lead = true) : (1093,.raise (.max 32 true) (.disp (.var 2) 64 0) (.var 1088)) ∈ script k :=
  in_script (end_leg go) (by simp [endLeg,conclude,am,combine,lead])
omit hq in
theorem has_publish (lead : k.lead = true) (home : k.home = true) : (1100,.alu inverse [.lit one,.var SCALE]) ∈ script k ∧
    (1102,.store (.sp .global) 4 (.disp (.var 3) 64 0) (.var 1100)) ∈ script k :=
  ⟨in_script (end_leg go) (by simp [endLeg,conclude,lead,home]),in_script (end_leg go) (by simp [endLeg,conclude,lead,home])⟩
omit hq in
theorem has_save (am : k.amax = true) (hd : k.head = true) : (1073,.store (.sp .shared) 4 (.disp (.binary (.add 32) (.lit 25632)
    (.binary (.shl 32) (.binary (.shr 32 false) (.var TID) (.lit 5)) (.lit 2))) 32 0) (.var 1066)) ∈ script k :=
  in_script (end_leg go) (by simp [endLeg,conclude,am,combine,hd])

omit hq in
/-- The proxy fence before a half of `out_sh` is stored to again. -/
theorem has_shield (hq : q < 2) : ([570,811].getD q 0,flush) ∈ script k := by
  interval_cases q
  · exact in_script (turn_leg go (q := 1) (by decide)) (by simp [turnLeg])
  · exact in_script (turn_leg go (q := 2) (by decide)) (by simp [turnLeg])

variable (lead : k.lead = true)
include lead

theorem has_make : (24 + 2*q,.init (.lit (25600 + 8*q)) (.lit 128)) ∈ script k :=
  in_script (ready_leg go) (by interval_cases q <;> simp [readyLeg,prepare,lead])
theorem has_fill : (fillLine q,.fill (.lit (1024 + 8192*(q%2))) (past SRC (8192*q)) (.lit 8192) (.lit (25600 + 8*q))) ∈ script k := by
  interval_cases q
  · exact in_script (ready_leg go) (by simp [readyLeg,refill,lead,fillLine])
  · exact in_script (ready_leg go) (by simp [readyLeg,refill,lead,fillLine])
  · exact in_script (turn_leg go (q := 0) (by decide)) (by simp [turnLeg,refill,lead,fillLine])
  · exact in_script (turn_leg go (q := 1) (by decide)) (by simp [turnLeg,refill,lead,fillLine])
theorem has_ship : (shipLine q,.drain (past DST (4096*q)) (.lit (17408 + 4096*(q%2))) (.lit 4096)) ∈ script k ∧
    (shipLine q + 1,Act.commit) ∈ script k ∧ (shipLine q + 2,.settle (.groupRead 1)) ∈ script k := by
  interval_cases q
  · exact ⟨in_script (turn_leg go (q := 0) (by decide)) (by simp [turnLeg,ship,lead,shipLine]),
      in_script (turn_leg go (q := 0) (by decide)) (by simp [turnLeg,ship,lead,shipLine]),in_script (turn_leg go (q := 0) (by decide)) (by simp [turnLeg,ship,lead,shipLine])⟩
  · exact ⟨in_script (turn_leg go (q := 1) (by decide)) (by simp [turnLeg,ship,lead,shipLine]),
      in_script (turn_leg go (q := 1) (by decide)) (by simp [turnLeg,ship,lead,shipLine]),in_script (turn_leg go (q := 1) (by decide)) (by simp [turnLeg,ship,lead,shipLine])⟩
  · exact ⟨in_script (turn_leg go (q := 2) (by decide)) (by simp [turnLeg,ship,lead,shipLine]),
      in_script (turn_leg go (q := 2) (by decide)) (by simp [turnLeg,ship,lead,shipLine]),in_script (turn_leg go (q := 2) (by decide)) (by simp [turnLeg,ship,lead,shipLine])⟩
  · exact ⟨in_script (end_leg go) (by simp [endLeg,ship,lead,shipLine]),
      in_script (end_leg go) (by simp [endLeg,ship,lead,shipLine]),in_script (end_leg go) (by simp [endLeg,ship,lead,shipLine])⟩

end Lines

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {name : E → Name (Thread ℓ) Loc}

/-- No line is of `tcgen05`. -/
theorem no_tc (h : Host ℓ) (inputs : Warp.Inputs ℓ program runs) (tape : ∀ t, Tape ((ℓ.prog program).env t) (runs t)) :
    (story h inputs tape).Plain := fun t p a mem => by
  cases sort (kind_mem ℓ t (value (tape t) 9)) mem <;> rfl

/-- The bars of a launch that casts. -/
abbrev meetsAt (ℓ : KLaunch) : List Nat := bars (amax ℓ != 0)

structure Scene (h : Host ℓ) (inputs : Warp.Inputs ℓ program runs) (tape : ∀ t, Tape ((ℓ.prog program).env t) (runs t))
    (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (name : E → Name (Thread ℓ) Loc) : Prop where
  part : Part program runs G name
  ad : G.Admitted
  keeps : ∀ u, (story h inputs tape).Kept G name u
  casts : ¬Skipped ℓ program
  go : ∀ t, (kindOf ℓ t (value (tape t) 9)).noop ≠ .skip
  meets : ∀ u, (story h inputs tape).Meets u (meetsAt ℓ)

namespace Scene
variable {h : Host ℓ} {inputs : Warp.Inputs ℓ program runs} {tape : ∀ t, Tape ((ℓ.prog program).env t) (runs t)}
  (sc : Scene h inputs tape G name) {t t' : Thread ℓ} {p q j k : Nat} {x y : Ev Loc} {e f : E}
include sc

/-- **Lines apart are ordered**, within a block. -/
theorem path (he : (story h inputs tape).Own G name t p k x e) (hf : (story h inputs tape).Own G name t' q j y f) (one : t.1 = t'.1)
    (sep : Story.Sooner (meetsAt ℓ) t t' p q) : G.BasePath e f :=
  (sc.meets t.1).path sc.part (sc.keeps _) (no_tc h inputs tape) sc.ad he hf rfl (congrArg Fin.val one.symm) sep

theorem seen (real : ¬G.IsInit e) (some_ : G.fp e ≠ [] ∨ G.IsMemOp e) :
    (∃ l, G.fp e = [l] ∧ ((∃ c w m, l = .meet c w full m) ∨ ∃ c, l = .bar c 0)) ∨ Seen (story h inputs tape) G name e :=
  Cast.seen (fun _ _ => sc.casts) sc.part real some_

omit sc in
theorem lead_kind (ht : t.2.val = 0) : (kindOf ℓ t (value (tape t) 9)).lead = true := by simp [kindOf,ht]

end Scene

end Lachesis.Cast
