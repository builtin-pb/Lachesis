import Kernels.Cast.Scene

/-! # The mbarriers

Stage `q`'s mbarrier of a block is one gate: 128 arrivals and the copy's 8192 bytes. -/

namespace Lachesis.Cast
open Front Flow Pipeline Exec Protocol text

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {name : E → Name (Thread ℓ) Loc}

/-- The payments of a stage: a thread's arrival, and the copy (`none`), whose bytes thread 0 expects. -/
def batch (n : Nat) : Batch (Option (Fin n)) where
  due := Finset.univ
  weight i := if i.isSome then 1 else 0
  bytes | some τ => if τ.val = 0 then 8192 else 0 | none => -8192

theorem balanced {n : Nat} (hn : n = 128) : (batch n).Balanced (.mbar parties) 0 := by
  subst hn
  have w : (batch 128).arrivals (batch 128).due = 128 := by
    change ∑ i : Option (Fin 128), _ = _
    rw [Fintype.sum_option]; simp [batch]
  have b : (batch 128).balance (batch 128).due = 0 := by
    change ∑ i : Option (Fin 128), _ = _
    rw [Fintype.sum_option,Finset.sum_eq_single (0 : Fin 128)] <;> simp [batch]
  refine ⟨by omega,?_,b,?_,w⟩
  · rintro (_|τ) - <;> simp [batch]
  · rintro (_|τ) - pos
    · simp [batch] at pos
    · have zero : τ = 0 := by by_contra ne; simp [batch,ne] at pos
      subst zero
      refine ⟨by simp [batch],?_⟩
      rintro (_|σ) - ne
      · simp [batch]
      · have : σ ≠ 0 := fun e => ne (congrArg some e)
        simp [batch,this]

/-- Party `i`'s payment at stage `q`'s mbarrier of block `u`. -/
def Pays (S : Story ℓ program runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (name : E → Name (Thread ℓ) Loc) (u : Fin ℓ.nctas) (q : Nat) :
    Option (Fin ℓ.nthreads) → E → Prop
  | some τ, e => ∃ v, S.Own G name (u,τ) (payLine τ q) 0 (.acc ⟨gate u q,.rmw (.strong (.relaxed,.release) .cta)
      (.mb 1 (if τ.val = 0 then 8192 else 0)) (some .ret) v⟩) e
  | none, e => ∃ τ f w, τ.val = 0 ∧ S.Own G name (u,τ) (fillLine q) 0 (.issue .bulkMb) f ∧
      G.ev e = .unit f (.signal (gate u q) (.mb 0 (-8192)) w)

def Asks (S : Story ℓ program runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (name : E → Name (Thread ℓ) Loc) (u : Fin ℓ.nctas) (q : Nat) (e : E) : Prop :=
  ∃ τ v, S.Own G name (u,τ) (awaitLine q) 1 (.acc ⟨gate u q,.read (.strong .acquire .cta) (.wait (.parity false)) v⟩) e

def Drops (S : Story ℓ program runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (name : E → Name (Thread ℓ) Loc) (u : Fin ℓ.nctas) (q : Nat) (e : E) : Prop :=
  ∃ τ v, τ.val = 0 ∧ S.Own G name (u,τ) (1106+2*q) 0 (.acc ⟨gate u q,.rmw .weak .inval none v⟩) e

/-! ## The accesses of a shared byte -/

theorem Own.ev {S : Story ℓ program runs} {t p k x} {e : E} (o : S.Own G name t p k x e) : ∃ i, G.ev e = .own t (t,i) k x := by
  obtain ⟨i,_,_,_,-,-,-,he⟩ := o; exact ⟨i,he⟩

theorem unit_fp {e f : E} {fp : List Loc} {op : Op E .unit} (he : G.ev e = .unit f ⟨fp,op⟩) : G.fp e = fp := by rw [Exec.fp,he]
theorem own_fp {S : Story ℓ program runs} {t p k fp op} {e : E} (o : S.Own G name t p k (.acc ⟨fp,op⟩) e) : G.fp e = fp := by
  obtain ⟨_,he⟩ := Own.ev o; rw [Exec.fp,he]; rfl
theorem own_acc {S : Story ℓ program runs} {t p k fp op} {e : E} (o : S.Own G name t p k (.acc ⟨fp,op⟩) e) : G.acc? e = some ⟨.thread,op.mapR Empty.elim⟩ := by
  obtain ⟨_,he⟩ := Own.ev o; simp [Exec.acc?,he]
theorem own_writes {S : Story ℓ program runs} {t p k fp op} {e : E} (o : S.Own G name t p k (.acc ⟨fp,op⟩) e) : G.Writes e ↔ op.writes = true := by
  obtain ⟨_,he⟩ := Own.ev o; simp only [Exec.Writes,Exec.acc?,he]; cases op <;> exact Iff.rfl
theorem own_reads {S : Story ℓ program runs} {t p k fp op} {e : E} (o : S.Own G name t p k (.acc ⟨fp,op⟩) e) : G.Reads e ↔ op.reads = true := by
  obtain ⟨_,he⟩ := Own.ev o; simp only [Exec.Reads,Exec.acc?,he]; cases op <;> exact Iff.rfl
theorem unit_writes {e f : E} {fp : List Loc} {op : Op E .unit} (he : G.ev e = .unit f ⟨fp,op⟩) : G.Writes e ↔ op.writes = true := by
  simp only [Exec.Writes,Exec.acc?,he]; cases op <;> exact Iff.rfl
theorem unit_reads {e f : E} {fp : List Loc} {op : Op E .unit} (he : G.ev e = .unit f ⟨fp,op⟩) : G.Reads e ↔ op.reads = true := by
  simp only [Exec.Reads,Exec.acc?,he]; cases op <;> exact Iff.rfl
theorem own_real {S : Story ℓ program runs} {t p k x} {e : E} (o : S.Own G name t p k x e) : ¬G.IsInit e := by
  obtain ⟨_,he⟩ := Own.ev o; rintro ⟨_,_,h⟩; rw [he] at h; cases h

theorem in_unit {e f : E} {fp : List Loc} {op : Op E .unit} (he : G.ev e = .unit f ⟨fp,op⟩) {l : Loc} : G.In e l ↔ l ∈ fp := by
  rw [Exec.In,Exec.fp,he]

theorem in_own {e : E} {S : Story ℓ program runs} {t p k fp op} (o : S.Own G name t p k (.acc ⟨fp,op⟩) e) {l : Loc} : G.In e l ↔ l ∈ fp := by
  obtain ⟨_,he⟩ := Own.ev o; rw [Exec.In,Exec.fp,he]; rfl

theorem num_wv {e : E} {n : Nat} {S : Story ℓ program runs} {t p k fp} (o : S.Own G name t p k (st fp n) e) : G.wv e = .num n := by
  obtain ⟨_,he⟩ := Own.ev o; simp [Exec.wv,Exec.acc?,he,Op.mapR]

theorem gate_far {l : Loc} {u q : Nat} (hl : l ∈ gate u q) : ∃ b, 25600 + 8*q ≤ b ∧ b < 25608 + 8*q ∧ l = sh u b := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  have := List.mem_range.mp hj
  exact ⟨_,by omega,by omega,rfl⟩

theorem sh_form {u a : Nat} (h : 1024 ≤ a ∧ a < 25648) : ∃ n b, sh u a = .byte n (some (u,none)) b := by
  have := locate_sh (u := u) (t := 0) h
  obtain ⟨v,hv,this⟩ := List.exists_of_findSome?_eq_some this
  split at this <;> [skip; cases this]
  have sp : v.space = .shared := by simpa using (List.mem_filter.mp hv).2
  rw [sp] at this
  exact ⟨_,_,(Option.some.inj this).symm⟩

theorem gl_form (a : Nat) : ∃ k b, gl ℓ a = .heap k b := by
  unfold gl
  cases hl : ℓ.allocLoc 1 a with
  | none => exact ⟨_,_,rfl⟩
  | some l => obtain ⟨_,_,_,_,_,rfl⟩ := allocLoc_byte hl; exact ⟨_,_,rfl⟩

theorem param_form {t : Thread ℓ} {al k a : Nat} {fp : List Loc} (hb : ((ℓ.prog program).env t).bytes (.sp .param) al k a = some fp)
    {l : Loc} (hl : l ∈ fp) : ∃ n b, l = .byte n none b := by
  obtain ⟨j,-,h⟩ := bytes_mem hb hl
  have h : ((program.vars ℓ.dyn).locate t.1 t.2 .param 1 (a+j)) = some l := h
  obtain ⟨v,hv,h⟩ := List.exists_of_findSome?_eq_some h
  split at h <;> [skip; cases h]
  have sp : v.space = .param := by simpa using (List.mem_filter.mp hv).2
  rw [sp] at h
  exact ⟨_,_,(Option.some.inj h).symm⟩

theorem shs_at {u v a b k : Nat} (hb : 1024 ≤ b ∧ b < 25648) (ha : 1024 ≤ a) (hk : a + k ≤ 25648) (hm : sh v b ∈ shs u a k) :
    u = v ∧ a ≤ b ∧ b < a + k := by
  obtain ⟨e,lo,hi⟩ := (mem_shs ⟨ha,hk⟩ hb).mp hm
  exact ⟨e.symm,lo,hi⟩

/-- The accesses of a byte of `in_sh`, by turn: a stage's copy, then its readers. -/
inductive InUse (S : Story ℓ program runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (name : E → Name (Thread ℓ) Loc)
    (u : Fin ℓ.nctas) (b : Nat) : Nat → E → Prop
  | fill {τ : Fin ℓ.nthreads} {q f r v e} : τ.val = 0 → q < 4 → 1024 + 8192*(q%2) ≤ b ∧ b < 1024 + 8192*(q%2) + 8192 →
      S.Own G name (u,τ) (fillLine q) 0 (.issue .bulkMb) f → G.ev e = .unit f ⟨shs u (1024 + 8192*(q%2)) 8192,.copy r⟩ →
      G.ev r = .unit f ⟨gls ℓ (input ℓ + 32768*u + 8192*q) 8192,.read .weak (.feed .src) v⟩ → InUse S G name u b (2*(q/2)) e
  | fetch {τ : Fin ℓ.nthreads} {q i v e} : q < 4 → i < 32 → inAt τ q i ≤ b ∧ b < inAt τ q i + 2 →
      S.Own G name (u,τ) (fetch q i) 0 (ld (shs u (inAt τ q i) 2) v) e → InUse S G name u b (2*(q/2) + 1) e

/-- Of a byte of `out_sh`: a stage's store, then its copy out. -/
inductive OutUse (S : Story ℓ program runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (name : E → Name (Thread ℓ) Loc)
    (u : Fin ℓ.nctas) (b : Nat) : Nat → E → Prop
  | keep {τ : Fin ℓ.nthreads} {q i e} : q < 4 → i < 32 → b = outAt τ q i →
      S.Own G name (u,τ) (keep q i) 0 (st (shs u (outAt τ q i) 1) (S.ρ (u,τ) (round q i) % 2^8)) e → OutUse S G name u b (2*(q/2)) e
  | ship {τ : Fin ℓ.nthreads} {q f v e} : τ.val = 0 → q < 4 → 17408 + 4096*(q%2) ≤ b ∧ b < 17408 + 4096*(q%2) + 4096 →
      S.Own G name (u,τ) (shipLine q) 0 (.issue .bulkGroup) f →
      G.ev e = .unit f ⟨shs u (17408 + 4096*(q%2)) 4096,.read .weak (.feed .src) v⟩ → OutUse S G name u b (2*(q/2) + 1) e

/-- Of a byte of `staging`: a warp's store, then its reader. -/
inductive StageUse (S : Story ℓ program runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (name : E → Name (Thread ℓ) Loc)
    (u : Fin ℓ.nctas) (b : Nat) : Nat → E → Prop
  | save {τ : Fin ℓ.nthreads} {e} : τ.val % 32 = 0 → 25632 + 4*(τ/32) ≤ b ∧ b < 25632 + 4*(τ/32) + 4 →
      S.Own G name (u,τ) 1073 0 (st (shs u (25632 + 4*(τ/32)) 4) (S.ρ (u,τ) 1066 % 2^32)) e → StageUse S G name u b 0 e
  | peek {τ : Fin ℓ.nthreads} {v e} : τ.val ≤ 3 → 25632 + 4*τ ≤ b ∧ b < 25632 + 4*τ + 4 →
      S.Own G name (u,τ) 1084 0 (ld (shs u (25632 + 4*τ) 4) v) e → StageUse S G name u b 1 e

/-- An access of stage `q`'s mbarrier. -/
inductive AtGate (S : Story ℓ program runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (name : E → Name (Thread ℓ) Loc)
    (u : Fin ℓ.nctas) (q : Nat) (e : E) : Prop
  | make {τ : Fin ℓ.nthreads} : τ.val = 0 → S.Own G name (u,τ) (24+2*q) 0 (.acc ⟨gate u q,.fresh parties⟩) e → AtGate S G name u q e
  | drop : Drops S G name u q e → AtGate S G name u q e
  | pay {i} : Pays S G name u q i e → AtGate S G name u q e
  | test {τ : Fin ℓ.nthreads} {v} : S.Own G name (u,τ) (awaitLine q) 0 (.acc ⟨gate u q,.read (.strong .relaxed .cta) (.test (.parity false)) v⟩) e →
      AtGate S G name u q e
  | await : Asks S G name u q e → AtGate S G name u q e

/-- An access of byte `b` of block `u`'s shared memory, by the buffer the byte is in. -/
inductive At (S : Story ℓ program runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (name : E → Name (Thread ℓ) Loc)
    (u : Fin ℓ.nctas) (b : Nat) (e : E) : Prop
  | input {n} : b < 17408 → InUse S G name u b n e → At S G name u b e
  | output {n} : 17408 ≤ b ∧ b < 25600 → OutUse S G name u b n e → At S G name u b e
  | gate {q} : q < 4 → 25600 + 8*q ≤ b ∧ b < 25600 + 8*q + 8 → AtGate S G name u q e → At S G name u b e
  | staging {n} : amax ℓ ≠ 0 → 25632 ≤ b → StageUse S G name u b n e → At S G name u b e

variable {h : Host ℓ} {inputs : Warp.Inputs ℓ program runs} {tape : ∀ t, Tape ((ℓ.prog program).env t) (runs t)}
  (sc : Scene h inputs tape G name) {u : Fin ℓ.nctas} {b : Nat} {e : E}

/-- What the shared bytes, the global ones and the arguments look like. -/
theorem shs_form {u a k : Nat} {l : Loc} (hi : 1024 ≤ a ∧ a + k ≤ 25648) (hl : l ∈ shs u a k) : ∃ n b, l = .byte n (some (u,none)) b := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  have := List.mem_range.mp hj
  exact sh_form (by omega)
theorem shs_far {u a k : Nat} (hi : 1024 ≤ a ∧ a + k ≤ 25648) : ∀ c w m, Loc.meet c w full m ∉ shs u a k := fun _ _ _ hm => by
  obtain ⟨_,_,f⟩ := shs_form hi hm; cases f
theorem gls_form {a k : Nat} {l : Loc} (hl : l ∈ gls ℓ a k) : ∃ i b, l = .heap i b := by
  obtain ⟨j,-,rfl⟩ := List.mem_map.mp hl; exact gl_form _

include sc in
theorem Scene.shared (hb : 1024 ≤ b ∧ b < 25648) (real : ¬G.IsInit e) (hl : G.In e (sh u b)) : At (story h inputs tape) G name u b e := by
  obtain ⟨n,m,form⟩ := sh_form (u := u) hb
  have own {t : Thread ℓ} {p k : Nat} {fp : List Loc} {op} (o : (story h inputs tape).Own G name t p k (.acc ⟨fp,op⟩) e) : sh u b ∈ fp := (in_own o).mp hl
  have here {v : Fin ℓ.nctas} {a k : Nat} (hm : sh u b ∈ shs v a k) (hi : 1024 ≤ a ∧ a + k ≤ 25648) : v = u ∧ a ≤ b ∧ b < a + k :=
    (shs_at hb hi.1 hi.2 hm).imp_left Fin.ext
  have heap {a k : Nat} (hm : sh u b ∈ gls ℓ a k) : False := by obtain ⟨_,_,f⟩ := gls_form hm; rw [form] at f; cases f
  rcases sc.seen real (.inl (List.ne_nil_of_mem hl)) with ⟨l,hf,obj⟩|s
  · have : sh u b = l := by simpa [Exec.In,hf] using hl
    rw [form] at this; subst this
    rcases obj with ⟨_,_,_,h⟩|⟨_,h⟩ <;> cases h
  cases s with
  | arg _ hp o => obtain ⟨_,_,f⟩ := param_form hp (own o); rw [form] at f; cases f
  | flag _ o | factor _ o | raise _ _ o | publish _ _ o => exact (heap (own o)).elim
  | @make t q lead hq o => obtain ⟨u',τ⟩ := t; obtain ⟨rfl,at_⟩ := here (own o) (by omega); exact .gate hq at_ (.make lead o)
  | @drop t q _ lead hq o => obtain ⟨u',τ⟩ := t; obtain ⟨rfl,at_⟩ := here (own o) (by omega); exact .gate hq at_ (.drop ⟨τ,_,lead,o⟩)
  | @pay t q _ hq o => obtain ⟨u',τ⟩ := t; obtain ⟨rfl,at_⟩ := here (own o) (by omega); exact .gate hq at_ (.pay (i := some τ) ⟨_,o⟩)
  | @test t q _ hq o => obtain ⟨u',τ⟩ := t; obtain ⟨rfl,at_⟩ := here (own o) (by omega); exact .gate hq at_ (.test o)
  | @await t q _ hq o => obtain ⟨u',τ⟩ := t; obtain ⟨rfl,at_⟩ := here (own o) (by omega); exact .gate hq at_ (.await ⟨τ,_,o⟩)
  | @fill t q f lead hq o s =>
    obtain ⟨u',τ⟩ := t
    cases s with
    | read _ he => exact (heap ((in_unit he).mp hl)).elim
    | write _ _ he hr => obtain ⟨rfl,at_⟩ := here ((in_unit he).mp hl) (by omega); exact .input (by omega) (.fill lead hq at_ o he hr)
    | signal w he => obtain ⟨rfl,at_⟩ := here ((in_unit he).mp hl) (by omega); exact .gate hq at_ (.pay (i := none) ⟨τ,f,w,lead,o,he⟩)
  | @fetch t q i _ hq hi o =>
    obtain ⟨u',τ⟩ := t; have := h.tid (u',τ); dsimp only at this
    obtain ⟨rfl,at_⟩ := here (own o) (by unfold inAt; dsimp only; omega); exact .input (by unfold inAt at at_; dsimp only at at_; omega) (.fetch hq hi at_ o)
  | @keep t q i hq hi o =>
    obtain ⟨u',τ⟩ := t; have := h.tid (u',τ); dsimp only at this
    obtain ⟨rfl,at_⟩ := here (own o) (by unfold outAt; dsimp only; omega); exact .output (by unfold outAt at at_; dsimp only at at_; omega) (.keep hq hi (by dsimp only at at_; omega) o)
  | @ship t q f lead hq o s =>
    obtain ⟨u',τ⟩ := t
    cases s with
    | read _ he => obtain ⟨rfl,at_⟩ := here ((in_unit he).mp hl) (by omega); exact .output (by omega) (.ship lead hq at_ o he)
    | write _ _ he => exact (heap ((in_unit he).mp hl)).elim
  | @save t am hd o =>
    obtain ⟨u',τ⟩ := t; have := h.tid (u',τ); dsimp only at this
    obtain ⟨rfl,at_⟩ := here (own o) (by dsimp only; omega); exact .staging am (by omega) (.save hd at_ o)
  | @peek t _ am hf o =>
    obtain ⟨u',τ⟩ := t; obtain ⟨rfl,at_⟩ := here (own o) (by omega); exact .staging am (by omega) (.peek hf at_ o)

/-! ## One gate -/

section Gate
variable {q p k : Nat} {x : Ev Loc} {τ : Fin ℓ.nthreads} (hq : q < 4)
include sc hq

theorem Scene.at_gate (real : ¬G.IsInit e) {l : Loc} (hl : l ∈ gate u q) (he : G.In e l) : AtGate (story h inputs tape) G name u q e := by
  obtain ⟨b,lo,hi,rfl⟩ := gate_far hl
  cases sc.shared (by omega) real he with
  | @gate q' hq' at_ a => obtain rfl : q' = q := by omega
                          exact a
  | input | output | staging => omega

omit sc hq in
theorem pays_act {S : Story ℓ program runs} {i} {a : E} (ha : Pays S G name u q i a) : G.fp a = Cast.gate u q ∧ G.upd? a = some (.mb ((batch ℓ.nthreads).weight i) ((batch ℓ.nthreads).bytes i)) := by
  cases i with
  | none => obtain ⟨τ,f,w,-,-,he⟩ := ha; exact ⟨by simp [Exec.fp,he,Access.signal],by simp [Exec.upd?,Exec.acc?,he,Access.signal,batch]⟩
  | some τ => obtain ⟨v,o⟩ := ha; obtain ⟨_,he⟩ := Own.ev o; exact ⟨by simp [Exec.fp,he,Ev.fp],by simp [Exec.upd?,Exec.acc?,he,Op.mapR,batch]⟩

omit sc in
/-- A payment, or the issue of the copy that makes it, comes after thread 0's bar. -/
theorem pays_late {S : Story ℓ program runs} {i} {a : E} (ha : Pays S G name u q i a) : ∃ (τ : Fin ℓ.nthreads) (p k : Nat) (x : Ev Loc) (f : E), 35 < p ∧ S.Own G name (u,τ) p k x f ∧
    (f = a ∨ ∃ w, G.ev a = .unit f (.signal (gate u q) (.mb 0 (-8192)) w)) := by
  cases i with
  | none => obtain ⟨τ,f,w,lead,o,he⟩ := ha; exact ⟨τ,_,_,_,f,by interval_cases q <;> decide,o,.inr ⟨w,he⟩⟩
  | some τ =>
    obtain ⟨v,o⟩ := ha
    refine ⟨τ,_,_,_,a,?_,o,.inl rfl⟩
    unfold payLine
    interval_cases q <;> split <;> decide

omit sc in
/-- What touches the mbarrier touches all of it, and does so after thread 0's bar. -/
theorem AtGate.late (a : AtGate (story h inputs tape) G name u q e) : G.fp e = gate u q ∧
    ((∃ τ : Fin ℓ.nthreads, τ.val = 0 ∧ (story h inputs tape).Own G name (u,τ) (24+2*q) 0 (.acc ⟨gate u q,.fresh parties⟩) e) ∨
      ∃ (τ : Fin ℓ.nthreads) (p k : Nat) (x : Ev Loc) (f : E), 35 < p ∧ (story h inputs tape).Own G name (u,τ) p k x f ∧
        (f = e ∨ ∃ w, G.ev e = .unit f (.signal (gate u q) (.mb 0 (-8192)) w))) := by
  have aw : 35 < awaitLine q := by interval_cases q <;> decide
  cases a with
  | make lead o => exact ⟨own_fp o,.inl ⟨_,lead,o⟩⟩
  | drop o => obtain ⟨τ,v,-,o⟩ := o; exact ⟨own_fp o,.inr ⟨τ,_,_,_,e,by omega,o,.inl rfl⟩⟩
  | pay o => exact ⟨(pays_act o).1,.inr (pays_late hq o)⟩
  | test o => exact ⟨own_fp o,.inr ⟨_,_,_,_,e,aw,o,.inl rfl⟩⟩
  | await o => obtain ⟨τ,v,o⟩ := o; exact ⟨own_fp o,.inr ⟨τ,_,_,_,e,aw,o,.inl rfl⟩⟩

/-- Past the first bar, thread 0 has made the mbarrier. -/
theorem Scene.maker (whole : (story h inputs tape).Whole G name) (o : (story h inputs tape).Own G name (u,τ) p k x e) (late : 35 < p) :
    ∃ (τ : Fin ℓ.nthreads) (z : E), τ.val = 0 ∧ (story h inputs tape).Own G name (u,τ) (24+2*q) 0 (.acc ⟨gate u q,.fresh parties⟩) z := by
  let τ₀ : Fin ℓ.nthreads := ⟨0,by rw [h.threads]; decide⟩
  obtain ⟨i,r,x,a,bar,oa,ho,hr⟩ := (sc.meets u).reached sc.part (sc.keeps _) sc.ad (t := (u,τ₀)) o rfl rfl (β := 35) (by simp [meetsAt,bars]) late
  obtain ⟨j,-,r',row⟩ := bar.ran (has_make (sc.go (u,τ₀)) hq (Scene.lead_kind rfl)) (by omega)
  have shape := row.record
  obtain ⟨fp,c,hb,hc,rfl⟩ := shape
  obtain ⟨z,oz⟩ := whole.prior oa ho hr row (k' := 0) (j := 0) (.inl (by omega)) rfl
  obtain rfl := h.bytes_shared hb (by change 25600 + 8*q + 8 ≤ _; omega)
  obtain rfl : c = parties := by cases hc; rfl
  exact ⟨τ₀,z,rfl,oz⟩

omit sc in
theorem gate_off {op : Op Empty .thread} : ∀ c w m, Loc.meet c w full m ∉ (Ev.acc ⟨Cast.gate u q,op⟩ : Ev Loc).fp := by
  intro c w m hm
  obtain ⟨b,_,_,eq⟩ := gate_far hm
  obtain ⟨_,_,f⟩ := sh_form (u := u) (a := b) (by omega)
  rw [f] at eq; cases eq

/-- Each party pays once. -/
theorem Scene.pays_eq {i} {a a' : E} (ha : Pays (story h inputs tape) G name u q i a) (ha' : Pays (story h inputs tape) G name u q i a') : a = a' := by
  cases i with
  | some τ => obtain ⟨v,o⟩ := ha; obtain ⟨v',o'⟩ := ha'; exact (o.eq sc.part o' (gate_off hq)).1
  | none =>
    obtain ⟨τ,f,w,z,o,he⟩ := ha; obtain ⟨τ',f',w',z',o',he'⟩ := ha'
    obtain rfl := Fin.ext (z.trans z'.symm)
    obtain rfl := (o.eq sc.part o' (by simp [Ev.fp])).1
    exact (story h inputs tape).unit_eq sc.part he he' rfl

omit sc hq in
theorem _root_.Lachesis.Pipeline.Story.Own.proxy {S : Story ℓ program runs} {t : Thread ℓ}
    (o : S.Own G name t p k x e) : G.proxy e = .generic := by
  obtain ⟨_,_,a,r,row,hx,_,he⟩ := o
  refine proxy_own he ?_
  rintro fp v rfl
  obtain ⟨st,hs,mem⟩ := Option.bind_eq_some_iff.mp hx
  have bad : Ev.acc ⟨fp,.nc v⟩ ∈ r.own.flatten :=
    List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hs,List.mem_of_getElem? mem⟩
  have act := row.record
  cases a <;> simp only [Act.map,Act.Record] at act
  all_goals
    try cases_type* And Exists
    subst_vars
    simp [syncEvs,meetEv,barEvs,tileRec,storeRec] at bad

/-- What else touches the mbarrier comes after its making. -/
theorem Scene.made {z a : E} (hz : (story h inputs tape).Own G name (u,τ) (24+2*q) 0 (.acc ⟨Cast.gate u q,.fresh parties⟩) z)
    (at_ : AtGate (story h inputs tape) G name u q a) : (∃ τ : Fin ℓ.nthreads, τ.val = 0 ∧ (story h inputs tape).Own G name (u,τ) (24+2*q) 0
      (.acc ⟨Cast.gate u q,.fresh parties⟩) a) ∨ G.Cause z a := by
  classical
  obtain ⟨fa,m|⟨τ',p,k,x,f,lt,o,e⟩⟩ := at_.late hq
  · exact .inl m
  have path : G.BasePath z f := sc.path hz o rfl (.inr ⟨35,by simp [meetsAt,bars],by omega,lt⟩)
  obtain ⟨_,_,_,_,-,-,-,vz⟩ := id hz
  rcases e with rfl|⟨w,he⟩
  · exact .inr (sc.ad.base_cause path (proxy_own vz) o.proxy)
  · exact .inr (Copy.init_signal vz he rfl path)

/-- **The gate of a stage**, in an execution that holds no end of the mbarrier. -/
theorem Scene.gate (clean : ∀ e, ¬Drops (story h inputs tape) G name u q e) {z : E} (lead : τ.val = 0)
    (hz : (story h inputs tape).Own G name (u,τ) (24+2*q) 0 (.acc ⟨gate u q,.fresh parties⟩) z) :
    Gate G (batch ℓ.nthreads) parties (gate u q) z (Pays (story h inputs tape) G name u q) (Asks (story h inputs tape) G name u q) := by
  classical
  refine ⟨rfl,balanced h.threads,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨_,he⟩ := Own.ev hz; exact ⟨_,_,_,he⟩
  · simp [Cast.gate,shs]
  · exact pays_act
  · exact fun ha ha' => sc.pays_eq hq ha ha'
  · intro i j a hi hj
    cases i with
    | none =>
      obtain ⟨_,_,_,-,-,he⟩ := hi
      cases j with
      | none => rfl
      | some _ => obtain ⟨_,o⟩ := hj; obtain ⟨_,he'⟩ := Own.ev o; rw [he] at he'; cases he'
    | some _ =>
      obtain ⟨_,o⟩ := hi
      cases j with
      | none => obtain ⟨_,_,_,-,-,he⟩ := hj; obtain ⟨_,he'⟩ := Own.ev o; rw [he] at he'; cases he'
      | some _ => obtain ⟨_,o'⟩ := hj; exact congrArg some (Prod.mk.inj (o.thread o').1).2
  · rintro q ⟨τ,v,o⟩
    obtain ⟨_,he⟩ := Own.ev o; exact ⟨_,_,_,_,_,he⟩
  · intro a wr real ⟨l,hl,ha⟩
    cases sc.at_gate hq real hl ha with
    | make lead' o =>
      obtain rfl := Fin.ext (lead.trans lead'.symm)
      exact .inl (o.eq sc.part hz (gate_off hq)).1
    | drop o => exact (clean _ o).elim
    | pay o => exact .inr ⟨_,o⟩
    | test o => cases (own_writes o).mp wr
    | await o => obtain ⟨_,_,o⟩ := o; cases (own_writes o).mp wr
  · intro a ho ⟨l,hl,ha⟩
    have real : ¬G.IsInit a := by rintro ⟨_,_,he⟩; simp [Exec.obj,Exec.acc?,he] at ho
    rcases sc.made hq hz (sc.at_gate hq real hl ha) with ⟨_,-,o⟩|c
    · obtain ⟨_,he⟩ := Own.ev o; simp [Exec.obj,Exec.acc?,he,Op.mapR,Op.obj] at ho
    · exact c
  · have : {e | Asks (story h inputs tape) G name u q e} = ⋃ τ, {e | ∃ v, (story h inputs tape).Own G name (u,τ) (awaitLine q) 1
        (.acc ⟨Cast.gate u q,.read (.strong .acquire .cta) (.wait (.parity false)) v⟩) e} := by ext; simp [Asks]
    rw [this]
    exact Set.finite_iUnion fun τ => Set.Subsingleton.finite fun e ⟨_,o⟩ e' ⟨_,o'⟩ => (o.eq sc.part o' (gate_off hq)).1

/-! ## What a wait has seen -/

omit sc hq in
theorem pays_restrict {S : Story ℓ program runs} {D : E → Prop} {H : Exec (ids (Thread ℓ) Nat Nat Loc) {e // D e}} (hp : G.RestrictsTo D H)
    {i} {a : {e // D e}} : Pays S H (fun e => name e.1) u q i a ↔ Pays S G name u q i a.1 := by
  cases i with
  | some τ => simp only [Pays,Story.Own.restrict hp]
  | none =>
    have ev := hp.1 a
    constructor
    · rintro ⟨τ,f,w,z,o,he⟩
      exact ⟨τ,f.1,w,z,(Story.Own.restrict hp).mp o,by rw [← ev,he]; rfl⟩
    · rintro ⟨τ,f,w,z,o,he⟩
      rw [he] at ev
      cases h : H.ev a with
      | init | own => rw [h] at ev; cases ev
      | unit f' b =>
        rw [h] at ev
        obtain ⟨fp,op⟩ := b
        cases op <;> simp only [Event.mapE,Op.mapR,Access.signal,Event.unit.injEq,Access.mk.injEq,reduceCtorEq,and_false] at ev
        obtain ⟨rfl,rfl,h1,h2,h3,h4⟩ := ev
        refine ⟨τ,f',w,z,(Story.Own.restrict hp).mpr o,?_⟩
        rw [h]; simp_all [Access.signal]

/-- **A returned wait has seen the stage's copy and every arrival, and each of them found the phase open**, the end of the
mbarrier notwithstanding. -/
theorem Scene.paid (whole : (story h inputs tape).Whole G name) (cov : ∀ n, ((ℓ.prog program).evAt runs n).isSome → ∃ e, name e = n)
    (some_ : (story h inputs tape).Own G name (u,τ) p k x e) (late : 35 < p) :
    (∀ x, Asks (story h inputs tape) G name u q x → ∀ i, ∃ a, Pays (story h inputs tape) G name u q i a ∧ Carries G a x) ∧
      ∀ i a, Pays (story h inputs tape) G name u q i a → ∃ s : MbState, G.rv a = .mbar s ∧ s.phase = 0 ∧
        ((Upd.mb ((batch ℓ.nthreads).weight i) ((batch ℓ.nthreads).bytes i)).eval (G.rv a)).isSome := by
  have aw : 35 < awaitLine q ∧ awaitLine q < 1053 := by interval_cases q <;> decide
  have full {l e} (at_ : AtGate (story h inputs tape) G name u q e) (hl : G.In e l) : l ∈ Cast.gate u q := by
    rw [← (at_.late hq).1]; exact hl
  -- only the word itself can hold what the end left
  have stain {e} (se : Gate.Stained G (Drops (story h inputs tape) G name u q) e) : AtGate (story h inputs tape) G name u q e := by
    obtain ⟨v,hv,path⟩ := se
    induction path with
    | refl => exact .drop hv
    | tail _ st ih =>
      obtain ⟨l,hf⟩ := st
      obtain ⟨-,hr,hl,hl'⟩ := sc.ad.wf.rf_wf _ _ _ hf
      exact sc.at_gate hq hr.not_init (full ih hl) hl'
  refine Gate.ended sc.ad (b := batch ℓ.nthreads) (c := parties) (fp := Cast.gate u q) (V := Drops (story h inputs tape) G name u q)
    ?_ ?_ (fun D H cl hd clean hold => ?_) ?_ ?_ ?_ ?_ ?_ fun i a a' => sc.pays_eq hq
  · rintro v w ⟨τ,_,z,o⟩ ⟨τ',_,z',o'⟩
    obtain rfl := Fin.ext (z.trans z'.symm)
    exact (o.eq sc.part o' (gate_off hq)).1
  · rintro x ⟨_,_,o⟩ ⟨_,_,_,o'⟩
    cases (o.thread o').2
  · obtain ⟨τ₀,z,lead,oz⟩ := sc.maker hq whole some_ late
    obtain ⟨_,vz⟩ := Own.ev oz
    have dz : D z := hold z fun ⟨v,hv,path⟩ => by
      rcases Relation.ReflTransGen.cases_tail path with rfl|⟨w,-,l,hf⟩
      · obtain ⟨_,_,_,o⟩ := hv; cases (oz.thread o).2
      · have := (sc.ad.wf.rf_wf _ _ _ hf).2.1
        simp [Exec.Reads,Exec.acc?,vz,Op.mapR,Op.reads] at this
    have scene : Scene h inputs tape H (fun e => name e.1) := ⟨sc.part.restrict cl.res,hd,fun u' => (sc.keeps u').restrict sc.part cl.res
      fun t p k x e o ⟨c,hc⟩ => hold e fun se => by
        have := congrArg List.length ((stain se).late hq).1
        obtain ⟨_,he⟩ := Own.ev o
        simp [Exec.fp,he,hc,shs] at this,sc.casts,sc.go,sc.meets⟩
    have g := scene.gate hq (fun e ⟨τ,v,l,o⟩ => clean e.1 e.2 ⟨τ,v,l,(Story.Own.restrict cl.res).mp o⟩) lead (z := ⟨z,dz⟩) ((Story.Own.restrict cl.res).mpr oz)
    refine ⟨⟨z,dz⟩,?_⟩
    have e1 : Pays (story h inputs tape) H (fun e => name e.1) u q = fun i a => Pays (story h inputs tape) G name u q i a.1 := by
      funext i a; exact propext (pays_restrict cl.res)
    have e2 : Asks (story h inputs tape) H (fun e => name e.1) u q = fun a => Asks (story h inputs tape) G name u q a.1 := by
      funext a; simp only [Asks,Story.Own.restrict cl.res]
    rwa [e1,e2] at g
  · intro e i b si he
    obtain ⟨t,p,_,_,_,-,⟨_,_,_,_,_,_,_,-,o,-⟩|⟨_,_,_,_,_,-,o,-⟩⟩ := (story h inputs tape).unit_shape sc.part he <;>
    · obtain ⟨_,vi⟩ := Own.ev o
      have := ((stain si).late hq).1
      simp [Exec.fp,vi,Ev.fp,Cast.gate,shs] at this
  · intro e i f s ss he
    obtain ⟨g,vs⟩ : ∃ g v ls, G.ev s = .unit g ⟨ls,.read .weak (.feed .src) v⟩ := by
      obtain ⟨t,p,_,_,_,-,⟨_,_,_,_,_,_,_,-,o,-,-,-,w⟩|⟨_,_,_,_,_,-,o,-,-,w⟩⟩ := (story h inputs tape).unit_shape sc.part he <;>
        cases w <;> rename_i h1 <;> try (rw [he] at h1; cases h1)
      all_goals (rename_i h2; rw [he] at h2; cases h2; exact ⟨_,_,_,h1⟩)
    obtain ⟨v,ls,vs⟩ := vs
    cases stain ss with
    | make _ o => obtain ⟨_,h'⟩ := Own.ev o; rw [vs] at h'; cases h'
    | drop o => obtain ⟨_,_,_,o⟩ := o; obtain ⟨_,h'⟩ := Own.ev o; rw [vs] at h'; cases h'
    | @pay i o =>
      cases i with
      | none => obtain ⟨_,_,_,_,_,h'⟩ := o; rw [vs] at h'; cases h'
      | some _ => obtain ⟨_,o⟩ := o; obtain ⟨_,h'⟩ := Own.ev o; rw [vs] at h'; cases h'
    | test o => obtain ⟨_,h'⟩ := Own.ev o; rw [vs] at h'; cases h'
    | await o => obtain ⟨_,_,o⟩ := o; obtain ⟨_,h'⟩ := Own.ev o; rw [vs] at h'; cases h'
  · rintro v ⟨τ,_,z,o⟩
    obtain ⟨j,_,_,_,row,-,-,-⟩ := id o
    obtain ⟨j',lt,r,row'⟩ := row.ran (has_await (sc.go (u,τ)) hq) (by omega)
    obtain ⟨fp,v,w,hb,rfl⟩ := row'.record
    obtain ⟨x,hn⟩ := cov (.own (u,τ) j' 1 0) (by simp [Prog.evAt,ownAt,row'.row])
    have ox := row'.own sc.part (k := 1) (j := 0) rfl hn
    obtain rfl := h.bytes_shared hb (by change 25600 + 8*q + 8 ≤ _; omega)
    obtain ⟨_,vx⟩ := Own.ev ox
    refine ⟨x,⟨τ,_,ox⟩,.single (.inl (.inl ⟨.inl (by simp [Exec.blocks,Exec.acc?,vx,Op.mapR,Op.blocks]),ox.po sc.part o (.inl (by omega)),
      .inl (by simp [Exec.acq,Exec.acc?,vx,Op.mapR,Op.acq])⟩))⟩
  · rintro v x l ⟨τ,_,_,o⟩ ⟨τ',_,o'⟩ hf
    obtain ⟨_,hv⟩ := Own.ev o
    obtain ⟨_,hx⟩ := Own.ev o'
    exact sc.ad.not_cause_rf hf
      (sc.ad.base_cause (sc.path o' o rfl (.inr ⟨1053,by simp [meetsAt,bars],aw.2,by omega⟩)) (proxy_own hx) (proxy_own hv))
  · rintro x w l ⟨τ,_,o⟩ hf
    obtain ⟨_,vx⟩ := Own.ev o
    obtain ⟨hw,-,hl,hl'⟩ := sc.ad.wf.rf_wf _ _ _ hf
    have hl' : l ∈ Cast.gate u q := by simpa [Exec.In,Exec.fp,vx,Ev.fp] using hl'
    by_cases real : G.IsInit w
    · obtain ⟨_,_,he⟩ := real
      exact .inr (.inr (by simp [Exec.Reads,Exec.acc?,he]))
    cases sc.at_gate hq real hl' hl with
    | make _ o => obtain ⟨_,he⟩ := Own.ev o; exact .inr (.inr (by simp [Exec.Reads,Exec.acc?,he,Op.mapR,Op.reads]))
    | drop o => exact .inl o
    | pay o => exact .inr (.inl ⟨_,o⟩)
    | test o => cases (own_writes o).mp hw
    | await o => obtain ⟨_,_,o⟩ := o; cases (own_writes o).mp hw

end Gate

end Lachesis.Cast
