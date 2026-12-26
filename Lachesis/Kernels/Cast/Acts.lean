import Kernels.Cast.Launch

/-! # The kernel's lines, sorted

One table says what every line of every script is: which stage and element it belongs to, which bytes it touches, and
which threads run it. All that follows reads the scripts through it. -/

namespace Lachesis.Cast
open Front Flow Pipeline text

/-- Where stage `q`'s copies start, thread 0's arrival being the line after; the others' arrival; the wait; the copy out. -/
def fillLine (q : Nat) : Nat := [40,53,308,568].getD q 0
def joinLine (q : Nat) : Nat := [44,58,313,560].getD q 0
def awaitLine (q : Nat) : Nat := [62,318,574,815].getD q 0
def shipLine (q : Nat) : Nat := [300,552,807,1049].getD q 0

/-- The barrier's lines. -/
def bars (amax : Bool) : List Nat := [35,295,546,556,802,810,1043,1053] ++ if amax then [1074] else []

def stages (P : Nat → Bool) : Bool := (List.range 4).any P
/-- The stage a line lies in, and the element an offset names. -/
def element (p n : Nat) (P : Nat → Nat → Bool) : Bool :=
  P (if p < 298 then 0 else if p < 548 then 1 else if p < 804 then 2 else 3) (n % 32)

/-- What a line of a script may be, by its act. -/
def sorted (k : Kind) (z : Nat × Act Term) : Bool :=
  match z with
  | (p,.load (.sp .param) 8 (.lit a)) => decide (p < 6) && a == slot p
  | (9,.load (.sp .global) 4 (.disp (.var 5) 64 0)) => k.noop != .absent
  | (18,.load (.sp .global) 4 (.disp (.var 4) 64 0)) => k.scale && k.noop != .skip
  | (p,.load (.sp .shared) 2 (.disp (.var 2004) 32 n)) =>
    k.noop != .skip && element p (n.toNat / 256) fun q i => p == fetch q i && n == ((8192*(q%2) + 256*i : Nat) : Int)
  | (p,.store (.sp .shared) 1 (.disp (.var 2005) 32 n) (.var m)) =>
    k.noop != .skip && element p (n.toNat / 128) fun q i => p == keep q i && n == ((4096*(q%2) + 128*i : Nat) : Int) && m == round q i
  | (p,.init (.lit a) (.lit 128)) => k.noop != .skip && k.lead && stages fun q => p == 24 + 2*q && a == 25600 + 8*q
  | (p,.fill (.lit a) s (.lit 8192) (.lit m)) => k.noop != .skip && k.lead && stages fun q =>
      p == fillLine q && a == 1024 + 8192*(q%2) && s == past SRC (8192*q) && m == 25600 + 8*q
  | (p,.arrive (.lit a) (.lit x)) => k.noop != .skip && stages fun q => a == 25600 + 8*q &&
      if k.lead then p == fillLine q + 1 && x == 8192 else p == joinLine q && x == 0
  | (p,.wait (.lit a)) => k.noop != .skip && stages fun q => p == awaitLine q && a == 25600 + 8*q
  | (p,.inval (.lit a)) => k.noop != .skip && k.lead && stages fun q => p == 1106 + 2*q && a == 25600 + 8*q
  | (p,.drain s (.lit a) (.lit 4096)) => k.noop != .skip && k.lead && stages fun q =>
      p == shipLine q && s == past DST (4096*q) && a == 17408 + 4096*(q%2)
  | (p,.bar) => k.noop != .skip && (bars k.amax).contains p
  | (1073,.store (.sp .shared) 4 a (.var 1066)) => k.noop != .skip && k.amax && k.head && a == .disp (.binary (.add 32) (.lit 25632)
      (.binary (.shl 32) (.binary (.shr 32 false) (.var TID) (.lit 5)) (.lit 2))) 32 0
  | (1084,.load (.sp .shared) 4 a) => k.noop != .skip && k.amax && k.four && a == .disp (.binary (.add 32) (.lit 25632) (.binary (.shl 32) (.var TID) (.lit 2))) 32 0
  | (p,.shuffle ..) => k.noop != .skip && k.amax && decide (1057 ≤ p) && decide (p ≤ 1087)
  | (1093,.raise (.max 32 true) (.disp (.var 2) 64 0) (.var 1088)) => k.noop != .skip && k.amax && k.lead
  | (1102,.store (.sp .global) 4 (.disp (.var 3) 64 0) (.var 1100)) => k.noop != .skip && k.lead && k.home
  | (_,.fence (.proxy (.sp .shared))) => k.noop != .skip
  | (p,.commit) => k.noop != .skip && k.lead && stages fun q => p == shipLine q + 1
  | (p,.settle (.groupRead 1)) => k.noop != .skip && k.lead && stages fun q => p == shipLine q + 2
  | (1052,.settle (.group true 0)) => k.noop != .skip && k.lead
  | (_,.alu ..) => k.noop != .skip
  | (1113,.exit) => true
  | _ => false

set_option maxRecDepth 100000 in
private theorem sorted_all : (kinds.all fun k => (script k).all (sorted k)) = true := by decide +kernel

private theorem stages_iff {P : Nat → Bool} : stages P = true ↔ ∃ q < 4, P q = true := by simp [stages]

/-- **What each line of a script is.** -/
inductive Is (k : Kind) : Nat → Act Term → Prop
  | arg {i} : i < 6 → Is k i (.load (.sp .param) 8 (.lit (slot i)))
  | flag : k.noop ≠ .absent → Is k 9 (.load (.sp .global) 4 (.disp (.var 5) 64 0))
  | factor : k.scale → k.noop ≠ .skip → Is k 18 (.load (.sp .global) 4 (.disp (.var 4) 64 0))
  /-- Thread 0 makes stage `q`'s mbarrier. -/
  | make {q} : k.noop ≠ .skip → k.lead → q < 4 → Is k (24 + 2*q) (.init (.lit (25600 + 8*q)) (.lit 128))
  /-- It starts the copy in. -/
  | fill {q} : k.noop ≠ .skip → k.lead → q < 4 →
      Is k (fillLine q) (.fill (.lit (1024 + 8192*(q%2))) (past SRC (8192*q)) (.lit 8192) (.lit (25600 + 8*q)))
  /-- It arrives, expecting the copy's bytes. -/
  | expect {q} : k.noop ≠ .skip → k.lead → q < 4 → Is k (fillLine q + 1) (.arrive (.lit (25600 + 8*q)) (.lit 8192))
  /-- Any other thread arrives. -/
  | join {q} : k.noop ≠ .skip → k.lead = false → q < 4 → Is k (joinLine q) (.arrive (.lit (25600 + 8*q)) (.lit 0))
  | await {q} : k.noop ≠ .skip → q < 4 → Is k (awaitLine q) (.wait (.lit (25600 + 8*q)))
  | fetch {q i} : k.noop ≠ .skip → q < 4 → i < 32 →
      Is k (fetch q i) (.load (.sp .shared) 2 (.disp (.var IN) 32 ((8192*(q%2) + 256*i : Nat) : Int)))
  | keep {q i} : k.noop ≠ .skip → q < 4 → i < 32 →
      Is k (keep q i) (.store (.sp .shared) 1 (.disp (.var OUT) 32 ((4096*(q%2) + 128*i : Nat) : Int)) (.var (round q i)))
  | bar {p} : k.noop ≠ .skip → p ∈ bars k.amax → Is k p .bar
  | ship {q} : k.noop ≠ .skip → k.lead → q < 4 → Is k (shipLine q) (.drain (past DST (4096*q)) (.lit (17408 + 4096*(q%2))) (.lit 4096))
  | commit {q} : k.noop ≠ .skip → k.lead → q < 4 → Is k (shipLine q + 1) .commit
  | settle {q} : k.noop ≠ .skip → k.lead → q < 4 → Is k (shipLine q + 2) (.settle (.groupRead 1))
  | finish : k.noop ≠ .skip → k.lead → Is k 1052 (.settle (.group true 0))
  | pass {p n a} : k.noop ≠ .skip → k.amax → 1057 ≤ p → p ≤ 1087 → Is k p (.shuffle n a)
  /-- The warp's first thread keeps its maximum in `staging`, and one of the first four reads it. -/
  | save : k.noop ≠ .skip → k.amax → k.head → Is k 1073 (.store (.sp .shared) 4 (.disp (.binary (.add 32) (.lit 25632)
      (.binary (.shl 32) (.binary (.shr 32 false) (.var TID) (.lit 5)) (.lit 2))) 32 0) (.var 1066))
  | peek : k.noop ≠ .skip → k.amax → k.four → Is k 1084 (.load (.sp .shared) 4 (.disp (.binary (.add 32) (.lit 25632) (.binary (.shl 32) (.var TID) (.lit 2))) 32 0))
  | raise : k.noop ≠ .skip → k.amax → k.lead → Is k 1093 (.raise (.max 32 true) (.disp (.var 2) 64 0) (.var 1088))
  | publish : k.noop ≠ .skip → k.lead → k.home → Is k 1102 (.store (.sp .global) 4 (.disp (.var 3) 64 0) (.var 1100))
  | drop {q} : k.noop ≠ .skip → k.lead → q < 4 → Is k (1106 + 2*q) (.inval (.lit (25600 + 8*q)))
  | guard {p} : k.noop ≠ .skip → Is k p (.fence (.proxy (.sp .shared)))
  | sum {p o xs} : k.noop ≠ .skip → Is k p (.alu o xs)
  | exit : Is k 1113 .exit

private theorem stage_lt (p : Nat) : (if p < 298 then 0 else if p < 548 then 1 else if p < 804 then 2 else 3) < 4 := by
  split_ifs <;> decide

private theorem sort' {k : Kind} (hk : k ∈ kinds) {z : Nat × Act Term} (hz : z ∈ script k) : Is k z.1 z.2 := by
  have s := List.all_eq_true.mp (List.all_eq_true.mp sorted_all k hk) _ hz
  unfold sorted at s
  split at s
  all_goals try simp only [Bool.and_eq_true,bne_iff_ne,ne_eq,beq_iff_eq,decide_eq_true_eq,stages_iff,element,List.contains_iff_mem,and_assoc] at s
  case h_8 =>
    obtain ⟨go,q,hq,rfl,s⟩ := s
    split at s
    · rename_i lead; simp only [Bool.and_eq_true,beq_iff_eq] at s; obtain ⟨rfl,rfl⟩ := s; exact .expect go lead hq
    · rename_i lead; simp only [Bool.and_eq_true,beq_iff_eq] at s; obtain ⟨rfl,rfl⟩ := s; exact .join go (by simpa using lead) hq
  case h_1 => obtain ⟨lt,rfl⟩ := s; exact .arg lt
  case h_2 => exact .flag s
  case h_3 => exact .factor s.1 s.2
  case h_4 p n =>
    obtain ⟨go,hp,hn⟩ := s
    have := Is.fetch (k := k) go (stage_lt p) (Nat.mod_lt (n.toNat / 256) (show 0 < 32 by decide))
    rwa [← hp,← hn] at this
  case h_5 p n m =>
    obtain ⟨go,hp,hn,hm⟩ := s
    have := Is.keep (k := k) go (stage_lt p) (Nat.mod_lt (n.toNat / 128) (show 0 < 32 by decide))
    rwa [← hp,← hn,← hm] at this
  case h_6 => obtain ⟨go,lead,q,hq,rfl,rfl⟩ := s; exact .make go lead hq
  case h_7 => obtain ⟨go,lead,q,hq,rfl,rfl,rfl,rfl⟩ := s; exact .fill go lead hq
  case h_9 => obtain ⟨go,q,hq,rfl,rfl⟩ := s; exact .await go hq
  case h_10 => obtain ⟨go,lead,q,hq,rfl,rfl⟩ := s; exact .drop go lead hq
  case h_11 => obtain ⟨go,lead,q,hq,rfl,rfl,rfl⟩ := s; exact .ship go lead hq
  case h_12 => exact .bar s.1 s.2
  case h_13 => obtain ⟨go,am,hd,rfl⟩ := s; exact .save go am hd
  case h_14 => obtain ⟨go,am,hd,rfl⟩ := s; exact .peek go am hd
  case h_15 => exact .pass s.1 s.2.1 s.2.2.1 s.2.2.2
  case h_16 => exact .raise s.1 s.2.1 s.2.2
  case h_17 => exact .publish s.1 s.2.1 s.2.2
  case h_18 => exact .guard s
  case h_19 => obtain ⟨go,lead,q,hq,rfl⟩ := s; exact .commit go lead hq
  case h_20 => obtain ⟨go,lead,q,hq,rfl⟩ := s; exact .settle go lead hq
  case h_21 => exact .finish s.1 s.2
  case h_22 => exact .sum s
  case h_23 => exact .exit
  case h_24 => exact (Bool.false_ne_true s).elim

theorem sort {k : Kind} (hk : k ∈ kinds) {p : Nat} {a : Act Term} (hz : (p,a) ∈ script k) : Is k p a := sort' hk hz

/-! ## Addresses -/

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)}

section Values
variable (h : Host ℓ) {t : Thread ℓ} (x : Tape ((ℓ.prog program).env t) (runs t))

theorem value_given {v : Nat} (hv : 2000 ≤ v) (ne : v ≠ SCALE) : value x v = given ℓ t v := by
  unfold value Script.names
  simp only [ne,ite_false,show ¬v < 2000 by omega]

include h in
theorem heap_lt {a : Nat} (ha : (ℓ.allocLoc 1 a).isSome) : a < 2^64 := by
  obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨k,A,hA,-,lt,-⟩ := allocLoc_byte hl
  have := h.admits.below A (List.mem_of_getElem? hA)
  omega

theorem disp_eval (v n : Nat) (lt : value x v + n < 2^32) : (Term.disp (.var v) 32 (n : Int)).eval (value x) = value x v + n := by
  simp only [Term.eval,ofInt]; omega

include h in
theorem in_eval {n : Nat} (hn : n < 16384) : (Term.disp (.var IN) 32 (n : Int)).eval (value x) = 1024 + 2*t.2 + n := by
  have v : value x IN = 1024 + 2*t.2 := value_given x (by decide) (by decide)
  have := h.tid t
  rw [disp_eval x _ _ (by omega),v]

include h in
theorem out_eval {n : Nat} (hn : n < 8192) : (Term.disp (.var OUT) 32 (n : Int)).eval (value x) = 17408 + t.2 + n := by
  have v : value x OUT = 17408 + t.2 := value_given x (by decide) (by decide)
  have := h.tid t
  rw [disp_eval x _ _ (by omega),v]

theorem past_eval (v n : Nat) (lt : value x v + n < 2^64) : (past v n).eval (value x) = value x v + n := by
  unfold past
  split
  · subst n; simp only [Term.eval,ofInt]; omega
  · simp only [Term.eval,AluOp.apply,ofInt]; omega

theorem float_eval (v : Nat) (lt : value x v < 2^64) : (Term.disp (.var v) 64 0).eval (value x) = value x v := by
  simp only [Term.eval,ofInt]; omega

include h in
theorem save_eval : (Term.disp (.binary (.add 32) (.lit 25632) (.binary (.shl 32) (.binary (.shr 32 false) (.var TID) (.lit 5)) (.lit 2))) 32 0).eval (value x) =
    25632 + 4*(t.2/32) := by
  have v : value x TID = t.2 := value_given x (by decide) (by decide)
  have := h.tid t
  simp only [Term.eval,v,AluOp.apply,Bool.false_eq_true,ite_false,ofInt]
  rw [show Nat.min (5 % 2^32) 32 = 5 from rfl,show Nat.min (2 % 2^32) 32 = 2 from rfl,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  omega

include h in
theorem peek_eval : (Term.disp (.binary (.add 32) (.lit 25632) (.binary (.shl 32) (.var TID) (.lit 2))) 32 0).eval (value x) =
    25632 + 4*t.2 := by
  have v : value x TID = t.2 := value_given x (by decide) (by decide)
  have := h.tid t
  simp only [Term.eval,v,AluOp.apply,ofInt]
  rw [show Nat.min (2 % 2^32) 32 = 2 from rfl,Nat.shiftLeft_eq]
  omega

/-- What the block reads lies in `input`, what it writes in `output`. -/
theorem _root_.Lachesis.Cast.Host.source (h : Host ℓ) (cast : ¬Skipped ℓ program) (t : Thread ℓ) {j : Nat} (hj : j < 32768) :
    (ℓ.allocLoc 1 (input ℓ + 32768*t.1 + j)).isSome := by
  have := h.cta t
  have := h.held cast _ (.head _) (32768*t.1 + j) (by dsimp only; omega)
  rw [← Nat.add_assoc] at this
  obtain ⟨l,hl,-⟩ := Option.any_eq_true .. |>.mp this
  exact Option.isSome_iff_exists.mpr ⟨l,hl⟩

theorem _root_.Lachesis.Cast.Host.target (h : Host ℓ) (t : Thread ℓ) {j : Nat} (hj : j < 16384) :
    (ℓ.allocLoc 1 (output ℓ + 16384*t.1 + j)).isSome := by
  have := h.cta t
  have := h.room _ (.head _) (16384*t.1 + j) (by dsimp only; omega)
  rwa [← Nat.add_assoc] at this

include h in
theorem src_eval (cast : ¬Skipped ℓ program) {n : Nat} (hn : n < 32768) :
    (past SRC n).eval (value x) = input ℓ + 32768*t.1 + n := by
  have v : value x SRC = (input ℓ + 32768*t.1) % 2^64 := value_given x (by decide) (by decide)
  have := heap_lt h (h.source cast t hn)
  rw [past_eval x _ _ (by omega),v]; omega

include h in
theorem dst_eval {n : Nat} (hn : n < 16384) : (past DST n).eval (value x) = output ℓ + 16384*t.1 + n := by
  have v : value x DST = (output ℓ + 16384*t.1) % 2^64 := value_given x (by decide) (by decide)
  have := heap_lt h (h.target t hn)
  rw [past_eval x _ _ (by omega),v]; omega

end Values

/-- A buffer of one float that holds a value or is written is allocated. -/
theorem Host.float (h : Host ℓ) {a : Nat} (held : Held ℓ program (a,4) ∨ (a,4) ∈ written ℓ) : ∀ j < 4, (ℓ.allocLoc 1 (a+j)).isSome := by
  intro j hj
  rcases held with held|mem
  · obtain ⟨l,hl,-⟩ := Option.any_eq_true .. |>.mp (held j hj)
    exact Option.isSome_iff_exists.mpr ⟨l,hl⟩
  · exact h.room _ mem j hj

set_option maxRecDepth 100000 in
private theorem param_bytes : ∀ p < 6, (program.bytes 8 8 (slot p)).isSome = true
  | 0, _ => by decide +kernel
  | 1, _ => by decide +kernel
  | 2, _ => by decide +kernel
  | 3, _ => by decide +kernel
  | 4, _ => by decide +kernel
  | 5, _ => by decide +kernel

/-- **Every line a thread comes to has a step**, once a launch asked for no cast is not cast. -/
theorem legal (h : Host ℓ) (inputs : Warp.Inputs ℓ program runs) {t : Thread ℓ} (x : Tape ((ℓ.prog program).env t) (runs t))
    (go : (kindOf ℓ t (value x 9)).noop ≠ .skip → ¬Skipped ℓ program) {p : Nat} {a : Act Term}
    (hz : Is (kindOf ℓ t (value x 9)) p a) : (a.map (Term.eval (value x))).Legal ((ℓ.prog program).env t) := by
  have τ := h.tid t
  have args := value_args h inputs x
  have mb (q : Nat) (hq : q < 4) : ((ℓ.prog program).env t).mbar (.sp .shared) (25600 + 8*q) =
      some ((List.range 8).map fun j => sh t.1 (25600 + 8*q + j)) :=
    h.bytes_shared_some t (.inr (.inl ⟨by omega,by omega,rfl,by omega⟩)) (by omega) (by omega)
  have fl {v a : Nat} (hv : v < 6) (e : given ℓ t v = a) (al : a % 4 = 0) (room : ∀ j < 4, (ℓ.allocLoc 1 (a+j)).isSome) (lt : a < 2^64) :
      (((ℓ.prog program).env t).bytes (.sp .global) 4 4 ((Term.disp (.var v) 64 0).eval (value x))).isSome := by
    rw [float_eval x v (by rw [args v hv,e]; exact lt),args v hv,e,Host.bytes_global_some t al (by decide) room]; rfl
  have al := h.float_al
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at al
  cases hz <;> simp only [Act.map,Act.Legal]
  case arg hi =>
    obtain ⟨fp,hb⟩ := Option.isSome_iff_exists.mp (param_bytes _ hi)
    exact Option.isSome_iff_exists.mpr ⟨fp,(ℓ.kenv program t.1 t.2).bytes _ _ _ _ hb⟩
  case flag pass =>
    have : noop ℓ ≠ 0 := by intro e; apply pass; simp [kindOf,e]
    exact fl (v := 5) (a := noop ℓ) (by decide) rfl al.2.2.2 (h.float (.inl (h.flag _ (by simp [float?,this])))) (arg_lt h 6)
  case factor pass skip =>
    have : scale ℓ ≠ 0 := by simpa [kindOf] using pass
    exact fl (v := 4) (a := scale ℓ) (by decide) rfl al.2.2.1 (h.float (.inl (h.held (go skip) _ (by simp [read,float?,this])))) (arg_lt h 4)
  case raise skip pass lead =>
    have : amax ℓ ≠ 0 := by simpa [kindOf] using pass
    exact fl (v := 2) (a := amax ℓ) (by decide) rfl al.1 (h.float (.inr (by simp [written,float?,this]))) (arg_lt h 2)
  case publish => exact fl (v := 3) (a := scaleInv ℓ) (by decide) rfl al.2.1 (h.float (.inr (by simp [written]))) (arg_lt h 3)
  case make q _ _ hq => exact ⟨by rw [show (Term.lit (25600+8*q)).eval (value x) = 25600+8*q from rfl,mb q hq]; rfl,rfl⟩
  case expect q _ _ hq => rw [show (Term.lit (25600+8*q)).eval (value x) = 25600+8*q from rfl,mb q hq]; rfl
  case join q _ _ hq => rw [show (Term.lit (25600+8*q)).eval (value x) = 25600+8*q from rfl,mb q hq]; rfl
  case await q _ hq => rw [show (Term.lit (25600+8*q)).eval (value x) = 25600+8*q from rfl,mb q hq]; rfl
  case drop q _ _ hq => rw [show (Term.lit (25600+8*q)).eval (value x) = 25600+8*q from rfl,mb q hq]; rfl
  case fetch q i _ hq hi =>
    rw [in_eval h x (by omega),h.bytes_shared_some t (.inl ⟨by omega,by omega,by simp,by omega⟩) (by omega) (by omega)]; rfl
  case keep q i _ hq hi =>
    rw [out_eval h x (by omega),h.bytes_shared_some t (.inl ⟨by omega,by omega,by simp,by omega⟩) (by omega) (by omega)]; rfl
  case save => rw [save_eval h x,h.bytes_shared_some t (.inr (.inr ⟨by omega,by omega,rfl,by omega⟩)) (by omega) (by omega)]; rfl
  case peek _ _ four =>
    have : t.2.val ≤ 3 := by simpa [kindOf] using four
    rw [peek_eval h x,h.bytes_shared_some t (.inr (.inr ⟨by omega,by omega,rfl,by omega⟩)) (by omega) (by omega)]; rfl
  case fill q skip _ hq =>
    have cast := go skip
    refine ⟨by simp [Term.eval],?_,?_,?_⟩
    · have al := h.input_al
      rw [src_eval h x cast (by omega),show (Term.lit 8192).eval (value x) % 2^32 = 8192 from rfl,
        Host.bytes_global_some t (by omega) (by decide) fun j hj => by
          rw [Nat.add_assoc]; exact h.source cast t (by omega)]
      rfl
    · rw [show (Term.lit 8192).eval (value x) % 2^32 = 8192 from rfl,show (Term.lit (1024 + 8192*(q%2))).eval (value x) = 1024 + 8192*(q%2) from rfl,
        h.bytes_shared_some t (.inl ⟨by omega,by omega,by simp,by omega⟩) (by omega) (by omega)]
      rfl
    · exact (congrArg Option.isSome (mb q hq)).trans rfl
  case ship q _ _ hq =>
    refine ⟨by simp [Term.eval],?_,?_⟩
    · rw [show (Term.lit 4096).eval (value x) % 2^32 = 4096 from rfl,show (Term.lit (17408 + 4096*(q%2))).eval (value x) = 17408 + 4096*(q%2) from rfl,
        h.bytes_shared_some t (.inl ⟨by omega,by omega,by simp,by omega⟩) (by omega) (by omega)]
      rfl
    · have al := h.output_al
      rw [dst_eval h x (by omega),show (Term.lit 4096).eval (value x) % 2^32 = 4096 from rfl,
        Host.bytes_global_some t (by omega) (by decide) fun j hj => by
          rw [Nat.add_assoc]; exact h.target t (by omega)]
      rfl

end Lachesis.Cast
