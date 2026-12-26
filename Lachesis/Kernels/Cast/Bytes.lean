import Kernels.Cast.Specification
import Kernels.Cast.Orders

/-! # What each read returns

A byte's accesses come in the turns of `Exec.InTurns`, two a stage, so a read returns the write of the turn
before it: a thread's element is the copy's, the copy out takes what the thread stored, one of the first four threads
reads what a warp's first stored. -/

namespace Lachesis.Cast
open Front Flow Pipeline Exec Protocol text

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {name : E → Name (Thread ℓ) Loc}
  {h : Host ℓ} {inputs : Warp.Inputs ℓ program runs} {tape : ∀ t, Tape ((ℓ.prog program).env t) (runs t)}

/-! ## Global bytes -/

theorem gl_inj {a b : Nat} (ha : (ℓ.allocLoc 1 a).isSome) (hb : (ℓ.allocLoc 1 b).isSome) (same : gl ℓ a = gl ℓ b) : a = b := by
  obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp hb
  rw [gl,gl,hl,hm] at same
  cases same
  exact allocLoc_inj hl hm

theorem gl_loc {a : Nat} (ha : (ℓ.allocLoc 1 a).isSome) : ℓ.allocLoc 1 a = some (gl ℓ a) := by
  obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp ha; rw [gl,hl]; rfl

theorem gls_at {a k : Nat} {l : Loc} (hl : l ∈ gls ℓ a k) : ∃ j < k, l = gl ℓ (a+j) := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl; exact ⟨j,List.mem_range.mp hj,rfl⟩

/-- A buffer that holds values starts with numbers. -/
theorem held_num {p : Nat × Nat} (held : Held ℓ program p) {j : Nat} (hj : j < p.2) :
    (ℓ.allocLoc 1 (p.1+j)).isSome ∧ ∃ n, ℓ.init program (gl ℓ (p.1+j)) = .num n := by
  obtain ⟨l,hl,ne⟩ := Option.any_eq_true .. |>.mp (held j hj)
  refine ⟨by rw [hl]; rfl,?_⟩
  obtain ⟨k,A,hA,-,-,rfl⟩ := allocLoc_byte hl
  rw [gl,hl,Option.getD_some]
  simp only [KLaunch.init,Loc.init,hA,Option.bind_some] at ne ⊢
  split at ne <;> simp_all

/-- A write of a global byte: the copy out, the atomic maximum, or the store of the inverse scale. -/
inductive GlobalWrite (S : Story ℓ program runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (name : E → Name (Thread ℓ) Loc) (a : Nat) (e : E) : Prop
  | out {t q f r v} : t.2.val = 0 → q < 4 → output ℓ + 16384*t.1 + 4096*q ≤ a ∧ a < output ℓ + 16384*t.1 + 4096*q + 4096 →
      S.Own G name t (shipLine q) 0 (.issue .bulkGroup) f → G.ev e = .unit f ⟨gls ℓ (output ℓ + 16384*t.1 + 4096*q) 4096,.copy r⟩ →
      G.ev r = .unit f ⟨shs t.1 (17408 + 4096*(q%2)) 4096,.read .weak (.feed .src) v⟩ → GlobalWrite S G name a e
  | raise {t v} : t.2.val = 0 → amax ℓ ≠ 0 → amax ℓ ≤ a ∧ a < amax ℓ + 4 → S.Own G name t 1093 0 (.acc ⟨gls ℓ (amax ℓ) 4,
      .rmw (.strong (.relaxed,.relaxed) .gpu) (.atom (.alu (.max 32 true)) [S.ρ t 1088 % 2^32] 4) (some .ret) v⟩) e → GlobalWrite S G name a e
  | publish {t} : t.2.val = 0 → t.1.val = 0 → scaleInv ℓ ≤ a ∧ a < scaleInv ℓ + 4 →
      S.Own G name t 1102 0 (st (gls ℓ (scaleInv ℓ) 4) (S.ρ t 1100 % 2^32)) e → GlobalWrite S G name a e

theorem Host.out_some (h : Host ℓ) (t : Thread ℓ) {q j : Nat} (hq : q < 4) (hj : j < 4096) :
    (ℓ.allocLoc 1 (output ℓ + 16384*t.1 + 4096*q + j)).isSome := by
  rw [Nat.add_assoc]; exact h.target t (by omega)
theorem Host.amax_some (h : Host ℓ) (some_ : amax ℓ ≠ 0) {j : Nat} (hj : j < 4) : (ℓ.allocLoc 1 (amax ℓ + j)).isSome :=
  h.room (amax ℓ,4) (by simp [written,float?,some_]) j hj
theorem Host.inv_some (h : Host ℓ) {j : Nat} (hj : j < 4) : (ℓ.allocLoc 1 (scaleInv ℓ + j)).isSome :=
  h.room (scaleInv ℓ,4) (by simp [written]) j hj

/-- The buffers the kernel only reads. -/
abbrev readOnly (ℓ : KLaunch) : List (Nat × Nat) := (input ℓ,2 * N ℓ) :: float? (scale ℓ) ++ float? (noop ℓ)

/-- Where an event's bytes are: an argument, its own block's shared memory, a buffer only read, or one written. -/
inductive Place (S : Story ℓ program runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (name : E → Name (Thread ℓ) Loc) (e : E) : Prop
  | word {l} : G.fp e = [l] → ((∃ c w m, l = .meet c w full m) ∨ ∃ c, l = .bar c 0) → Place S G name e
  | param {t i fp v} : ((ℓ.prog program).env t).bytes (.sp .param) 8 8 (slot i) = some fp → S.Own G name t i 0 (ld fp v) e → Place S G name e
  | shared {u : Fin ℓ.nctas} {a k} : 1024 ≤ a ∧ a + k ≤ 25648 → G.fp e = shs u a k → G.originCta e = u.val → Place S G name e
  | input {p : Nat × Nat} {i k} : p ∈ readOnly ℓ → i + k ≤ p.2 → G.fp e = gls ℓ (p.1+i) k → G.Data e → ¬G.Writes e → Place S G name e
  | output {a k} : G.fp e = gls ℓ a k → (∀ j < k, (ℓ.allocLoc 1 (a+j)).isSome) → (∀ b, a ≤ b ∧ b < a + k → GlobalWrite S G name b e) → Place S G name e

theorem place {h : Host ℓ} {inputs : Warp.Inputs ℓ program runs} {tape : ∀ t, Tape ((ℓ.prog program).env t) (runs t)}
    (go : ∀ t, (kindOf ℓ t (value (tape t) 9)).noop ≠ .skip → ¬Skipped ℓ program) (P : Part program runs G name) {e : E}
    (real : ¬G.IsInit e) {l : Loc} (hl : G.In e l) : Place (story h inputs tape) G name e := by
  have own {t p k x} (o : (story h inputs tape).Own G name t p k x e) : G.originCta e = t.1.val := by
    obtain ⟨_,he⟩ := Own.ev o; rw [Exec.originCta,he]; exact o.cta P
  have unit {t p x f} {a : Access Loc E .unit} (o : (story h inputs tape).Own G name t p 0 x f) (he : G.ev e = .unit f a) : G.originCta e = t.1.val := by
    rw [Exec.originCta,he]; exact o.cta P
  rcases seen go P real (.inl (List.ne_nil_of_mem hl)) with ⟨l,hf,obj⟩|s
  · exact .word hf obj
  cases s with
  | arg _ hp o => exact .param hp o
  | flag pass o => obtain ⟨_,he⟩ := Own.ev o; exact .input (p := (noop ℓ,4)) (i := 0) (by simp [readOnly,float?,pass]) le_rfl (own_fp o) (.read he) (nomatch (own_writes o).mp ·)
  | factor pass o => obtain ⟨_,he⟩ := Own.ev o; exact .input (p := (scale ℓ,4)) (i := 0) (by simp [readOnly,float?,pass]) le_rfl (own_fp o) (.read he) (nomatch (own_writes o).mp ·)
  | make _ _ o | drop _ _ o | pay _ o | test _ o | await _ o | peek _ _ o => exact .shared (by omega) (own_fp o) (own o)
  | @fill t q _ _ hq o s =>
    cases s with
    | read _ he =>
      have := h.cta t
      exact .input (p := (input ℓ,2 * N ℓ)) (i := 32768*t.1 + 8192*q) (k := 8192) (.head _) (by dsimp only; omega)
        (by rw [unit_fp he,← Nat.add_assoc]) (.unit_read he)
        (nomatch (unit_writes he).mp ·)
    | write _ _ he | signal _ he => exact .shared (by omega) (unit_fp he) (unit o he)
  | @fetch t q i _ _ _ o => have := h.tid t; exact .shared (by unfold inAt; omega) (own_fp o) (own o)
  | @keep t q i _ _ o => have := h.tid t; exact .shared (by unfold outAt; omega) (own_fp o) (own o)
  | @save t _ _ o => have := h.tid t; exact .shared (by omega) (own_fp o) (own o)
  | @ship t q _ lead hq o s =>
    cases s with
    | read _ he => exact .shared (by omega) (unit_fp he) (unit o he)
    | write _ _ he hr => exact .output (unit_fp he) (fun j hj => h.out_some t hq hj) fun _ at_ => .out lead hq at_ o he hr
  | raise lead some_ o => exact .output (own_fp o) (fun j hj => h.amax_some some_ hj) fun _ at_ => .raise lead some_ at_ o
  | publish lead home o => exact .output (own_fp o) (fun j hj => h.inv_some hj) fun _ at_ => .publish lead home at_ o

theorem Scene.place (sc : Scene h inputs tape G name) {e : E} (real : ¬G.IsInit e) {l : Loc} (hl : G.In e l) : Place (story h inputs tape) G name e :=
  Cast.place (fun _ _ => sc.casts) sc.part real hl

/-- An access of a global byte writes it, or reads a buffer that is only read. -/
theorem Scene.global_use (sc : Scene h inputs tape G name) {e : E} (real : ¬G.IsInit e) {a : Nat} (ha : (ℓ.allocLoc 1 a).isSome) (hl : G.In e (gl ℓ a)) :
    (∃ p ∈ readOnly ℓ, G.Data e ∧ ¬G.Writes e ∧ ∀ l ∈ G.fp e, ∃ i < p.2, l = gl ℓ (p.1 + i)) ∨ GlobalWrite (story h inputs tape) G name a e := by
  obtain ⟨n,m,form⟩ := gl_form (ℓ := ℓ) a
  cases sc.place real hl with
  | word fe obj =>
    rw [Exec.In,fe,List.mem_singleton,form] at hl
    rcases obj with ⟨_,_,_,h⟩|⟨_,h⟩ <;> rw [h] at hl <;> cases hl
  | param hp o => obtain ⟨_,_,f⟩ := param_form hp ((in_own o).mp hl); rw [form] at f; cases f
  | shared hi fe _ => rw [Exec.In,fe] at hl; obtain ⟨_,_,f⟩ := shs_form hi hl; rw [form] at f; cases f
  | @input p i k hp hi fe hd hw =>
    exact .inl ⟨_,hp,hd,hw,fun l hl => by obtain ⟨j,hj,rfl⟩ := gls_at (fe ▸ hl); exact ⟨i+j,by omega,by rw [Nat.add_assoc]⟩⟩
  | output fe all w =>
    rw [Exec.In,fe] at hl; obtain ⟨j,hj,eq⟩ := gls_at hl
    obtain rfl := gl_inj ha (all j hj) eq
    exact .inr (w _ (by omega))

theorem Scene.global_write (sc : Scene h inputs tape G name) {e : E} (real : ¬G.IsInit e) (wr : G.Writes e) {a : Nat}
    (ha : (ℓ.allocLoc 1 a).isSome) (hl : G.In e (gl ℓ a)) : GlobalWrite (story h inputs tape) G name a e :=
  (sc.global_use real ha hl).resolve_left fun ⟨_,_,_,no,_⟩ => no wr

/-- **Nothing writes what the kernel only reads.** -/
theorem Scene.quiet (sc : Scene h inputs tape G name) {p : Nat × Nat} (hp : p ∈ readOnly ℓ)
    {j : Nat} (hj : j < p.2) (ha : (ℓ.allocLoc 1 (p.1+j)).isSome) {e : E} (hl : G.In e (gl ℓ (p.1+j))) (wr : G.Writes e) : G.IsInit e := by
  by_contra real
  have clear {b : Nat × Nat} (hb : b ∈ written ℓ) (lo : b.1 ≤ p.1+j) (hi : p.1+j < b.1+b.2) : False := by
    have := h.clear b hb p hp
    unfold Apart Front.Apart at this; omega
  cases sc.global_write real wr ha hl with
  | @out t q _ _ _ _ hq at_ =>
    have := h.cta t
    exact clear (b := (output ℓ,N ℓ)) (by simp [written]) (by dsimp only; omega) (by dsimp only; omega)
  | raise _ some_ at_ => exact clear (b := (amax ℓ,4)) (by simp [written,float?,some_]) at_.1 at_.2
  | publish _ _ at_ => exact clear (b := (scaleInv ℓ,4)) (by simp [written]) at_.1 at_.2

/-! ## Shared bytes in turns -/

theorem await_mono : ∀ q < 4, ∀ q' < 4, q ≤ q' → awaitLine q ≤ awaitLine q' := by decide

section Uses
variable (pl : Play h inputs tape G name) {u : Fin ℓ.nctas} {τ : Fin ℓ.nthreads} {q i b : Nat} {e f r w : E} {l : Loc}

include pl

/-- The number a copy in reads of `input`. -/
theorem Play.input_num (hq : q < 4) {t : Thread ℓ} {v : Val} (hr : G.ev r = .unit f ⟨gls ℓ (input ℓ + 32768*t.1 + 8192*q) 8192,.read .weak (.feed .src) v⟩) :
    (∀ w l, G.rf w l r → G.IsInit w) ∧ ∃ n, G.rv r = .num n := by
  have all : ∀ w l, G.rf w l r → G.IsInit w ∧ ∃ n, G.wv w = .num n := by
    intro w l hf
    obtain ⟨hw,-,hl,hl'⟩ := pl.ad.wf.rf_wf _ _ _ hf
    have hl' : l ∈ gls ℓ (input ℓ + 32768*t.1 + 8192*q) 8192 := by simpa [Exec.In,Exec.fp,hr] using hl'
    obtain ⟨j,hj,rfl⟩ := gls_at hl'
    have := h.cta t
    have at_ : input ℓ + 32768*t.1 + 8192*q + j = input ℓ + (32768*t.1 + 8192*q + j) := by omega
    rw [at_] at hl
    obtain ⟨some_,num⟩ := held_num (h.held pl.casts (input ℓ,2 * N ℓ) (.head _)) (j := 32768*t.1 + 8192*q + j) (by dsimp only; omega)
    have init := pl.quiet (p := (input ℓ,2 * N ℓ)) (.head _) (by dsimp only; omega) some_ hl hw
    exact ⟨init,by rw [pl.part.init init hl]; exact num⟩
  exact ⟨fun w l hf => (all w l hf).1,number pl.ad ((unit_reads hr).mpr rfl) fun w l hf => (all w l hf).2⟩

/-- A thread past stage `q`'s wait finds the stage's copy. -/
theorem Play.filled (hq : q < 4) {p k : Nat} {x : Ev Loc} (o : (story h inputs tape).Own G name (u,τ) p k x e) (lt : awaitLine q < p) :
    ∃ (τ₀ : Fin ℓ.nthreads) (f r : E) (v : Val) (y : E), τ₀.val = 0 ∧ (story h inputs tape).Own G name (u,τ₀) (fillLine q) 0 (.issue .bulkMb) f ∧
      G.ev y = .unit f ⟨shs u (1024 + 8192*(q%2)) 8192,.copy r⟩ ∧
      G.ev r = .unit f ⟨gls ℓ (input ℓ + 32768*u + 8192*q) 8192,.read .weak (.feed .src) v⟩ := by
  obtain ⟨v,w,ow⟩ := pl.waited hq o lt
  have := stage_lines q hq
  obtain ⟨s,⟨τ₀,f,_,lead,of_,-⟩,-⟩ := (pl.paid hq pl.whole pl.cov ow (by omega)).1 w ⟨τ,v,ow⟩ none
  obtain ⟨i,_,a,r,row,-,-,-⟩ := id of_
  obtain rfl := Story.act_eq row.act (has_fill (pl.go (u,τ₀)) hq (Scene.lead_kind (tape := tape) (t := (u,τ₀)) lead))
  obtain ⟨ls,ld,f',rd,cp,h1,h2,o',⟨v,hr⟩,hw⟩ := row.fills pl.part pl.cov
  have e1 := (Host.bytes_global h1).1
  have e2 := h.bytes_shared h2 (by change 1024 + 8192*(q%2) + 8192 ≤ _; omega)
  rw [show Term.eval ((story h inputs tape).ρ (u,τ₀)) (past SRC (8192*q)) = _ from src_eval h (tape (u,τ₀)) pl.casts (by omega)] at e1
  exact ⟨τ₀,f',rd,v,cp,lead,o',by rw [hw,e2]; rfl,by rw [hr,e1]; rfl⟩

theorem Play.turns_in (hb : 1024 ≤ b ∧ b < 17408) : G.InTurns (sh u b) (InUse (story h inputs tape) G name u b) := by
  have in_at {τ : Fin ℓ.nthreads} {q i} (hi : i < 32) (at_ : inAt τ q i ≤ b ∧ b < inAt τ q i + 2) : 1024 ≤ inAt τ q i ∧ inAt τ q i + 2 ≤ 25648 ∧
      1024 + 8192*(q%2) ≤ b ∧ b < 1024 + 8192*(q%2) + 8192 := by
    have := h.tid (u,τ); unfold inAt at at_ ⊢; dsimp only at this; omega
  refine ⟨fun real _ hl => by cases pl.shared (by omega) real hl with | input _ s => exact ⟨_,s⟩ | _ => omega,?_,?_,?_,?_⟩
  · intro n e t
    cases t with
    | @fill τ _ _ _ _ _ lead hq at_ o he hr =>
      refine ⟨(in_unit he).mpr ((mem_shs (by omega) (by omega)).mpr ⟨rfl,at_⟩),.copy he,(by rintro ⟨_,_,h'⟩; rw [he] at h'; cases h'),fun _ => ?_⟩
      obtain ⟨n,hn⟩ := (pl.input_num (t := (u,τ)) hq hr).2
      exact ⟨n,by simp [Exec.wv,Exec.acc?,he,hn]⟩
    | fetch hq hi at_ o =>
      obtain ⟨_,he⟩ := Own.ev o; have := in_at hi at_
      exact ⟨(in_own o).mpr ((mem_shs (by omega) (by omega)).mpr ⟨rfl,at_⟩),.read he,own_real o,(nomatch (own_writes o).mp ·)⟩
  · intro m n e x te tx lt wr
    cases te with
    | @fill τ q f r v _ lead hq at_ o he hr =>
      cases tx with
      | @fill τ' q' f' r' v' _ lead' hq' at' o' he' hr' =>
        obtain ⟨small,rfl⟩ := two_apart hq hq' (by omega) (by omega)
        have := half_lines q small; have := stage_lines q hq
        exact pl.fill_fill hq lead o (by omega) (by omega) (by omega) (by omega) he o' he' (by omega) fun e => by
          subst e
          obtain rfl := (Event.unit.inj (he.symm.trans he')).1
          have := o.line.symm.trans o'.line; omega
      | @fetch τ' q' i' v' _ hq' hi' at' o' =>
        have := in_at hi' at'
        have := await_mono q hq q' hq' (by omega); have := fetch_lines q' hq' i' hi'
        exact pl.fill_own hq lead o (by omega) he o' (by omega)
    | @fetch τ q i v _ hq hi at_ o =>
      cases tx with
      | @fill τ' q' f' r' v' _ lead' hq' at' o' he' hr' =>
        have := in_at hi at_
        obtain ⟨small,rfl⟩ := two_apart hq hq' (by omega) (by omega)
        exact pl.own_unit hq o (fetch_lines q hq i hi).2 o' (half_lines q small).1 rfl he' rfl (pl.space (by omega))
      | fetch _ _ _ o' => rcases wr with wr|wr <;> [cases (own_writes o).mp wr; cases (own_writes o').mp wr]
  · intro m n e x te tx eq wr
    cases te with
    | fetch _ _ _ o => cases (own_writes o).mp wr
    | @fill τ q f r v _ lead hq at_ o he hr =>
      cases tx with
      | @fill τ' q' f' r' v' _ lead' hq' at' o' he' hr' =>
        obtain rfl : q = q' := by omega
        obtain rfl := Fin.ext (lead.trans lead'.symm)
        obtain rfl := (o.eq pl.part o' (by simp [Ev.fp])).1
        exact (story h inputs tape).unit_eq pl.part he he' rfl
      | fetch => omega
  · intro n e te rd
    cases te with
    | fill _ _ _ _ he => cases (unit_reads he).mp rd
    | @fetch τ q i v _ hq hi at_ o =>
      obtain ⟨τ₀,f,r,v,x,lead,of_,hx,hr⟩ := pl.filled hq o (fetch_lines q hq i hi).1
      exact ⟨_,x,rfl,.fill lead hq (in_at hi at_).2.2 of_ hx hr,(unit_writes hx).mpr rfl,(nomatch (unit_reads hx).mp ·)⟩

/-- A thread past a stage's bar finds what every thread of the block stored. -/
theorem Play.kept (hq : q < 4) (hi : i < 32) {τ' : Fin ℓ.nthreads} {p k : Nat} {x : Ev Loc} (o : (story h inputs tape).Own G name (u,τ') p k x e)
    (lt : meetLine q < p) (τ : Fin ℓ.nthreads) : ∃ y, (story h inputs tape).Own G name (u,τ) (keep q i) 0
      (st (shs u (outAt τ q i) 1) ((story h inputs tape).ρ (u,τ) (round q i) % 2^8)) y := by
  have := stage_lines q hq; have := keep_lines q hq i hi
  obtain ⟨_,r,row⟩ := pl.ran o (has_cast (pl.go (u,τ)) hq hi (z := (keep q i,_)) (by simp only [cast,List.mem_cons]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inr ⟨_,meet_mem _ q hq,by omega,lt⟩)
  obtain ⟨fp,hb,rfl⟩ := row.record
  obtain ⟨y,oy⟩ := pl.event row (k := 0) (j := 0) rfl
  rw [show Term.eval ((story h inputs tape).ρ (u,τ)) _ = _ from out_eval h (tape (u,τ)) (n := 4096*(q%2) + 128*i) (by omega)] at hb
  obtain rfl := h.bytes_shared hb (by have := h.tid (u,τ); dsimp only at this ⊢; omega)
  exact ⟨y,oy⟩

theorem Play.turns_out (hb : 17408 ≤ b ∧ b < 25600) : G.InTurns (sh u b) (OutUse (story h inputs tape) G name u b) := by
  have out_at {τ : Fin ℓ.nthreads} {q i} (hi : i < 32) (at_ : b = outAt τ q i) : 17408 + 4096*(q%2) ≤ b ∧ b < 17408 + 4096*(q%2) + 4096 := by
    have := h.tid (u,τ); unfold outAt at at_; dsimp only at this; omega
  have order_keep : ∀ q < 4, ∀ q' < 4, q < q' → ∀ i < 32, keep q i < meetLine q ∧ meetLine q < awaitLine q' := by decide
  have ship_mono : ∀ q < 4, ∀ q' < 4, q ≤ q' → meetLine q < shipLine q' := by decide
  refine ⟨fun real _ hl => by cases pl.shared (by omega) real hl with | output _ s => exact ⟨_,s⟩ | _ => omega,?_,?_,?_,?_⟩
  · intro n e t
    cases t with
    | ship lead hq at_ o he =>
      exact ⟨(in_unit he).mpr ((mem_shs (by omega) (by omega)).mpr ⟨rfl,at_⟩),.unit_read he,(by rintro ⟨_,_,h'⟩; rw [he] at h'; cases h'),
        (nomatch (unit_writes he).mp ·)⟩
    | keep hq hi at_ o =>
      obtain ⟨_,he⟩ := Own.ev o
      exact ⟨(in_own o).mpr ((mem_shs (by omega) (by omega)).mpr ⟨rfl,by omega⟩),.write he,own_real o,fun _ => ⟨_,num_wv o⟩⟩
  · intro m n e x te tx lt wr
    cases te with
    | @keep τ q i _ hq hi at_ o =>
      have := out_at hi at_
      have k1 := keep_lines q hq i hi
      cases tx with
      | @keep τ' q' i' _ hq' hi' at' o' =>
        obtain ⟨_,he⟩ := Own.ev o; obtain ⟨_,he'⟩ := Own.ev o'
        have := out_at hi' at'
        have := order_keep q hq q' hq' (by omega) i hi; have := keep_lines q' hq' i' hi'
        exact pl.ad.base_cause (pl.path o o' rfl (.inr ⟨_,meet_mem _ q hq,by omega,by omega⟩)) (proxy_own he) (proxy_own he')
      | @ship τ' q' f' v' _ lead' hq' at' o' hx =>
        exact pl.own_unit hq o k1.2 o' (ship_mono q hq q' hq' (by omega)) rfl hx rfl (pl.space (by omega))
    | @ship τ q f v _ lead hq at_ o he =>
      cases tx with
      | @keep τ' q' i' _ hq' hi' at' o' =>
        have := out_at hi' at'
        obtain ⟨small,rfl⟩ := two_apart hq hq' (by omega) (by omega)
        exact pl.ship_own small lead o (by omega) he o' (keep_lines _ hq' i' hi').1
      | ship _ _ _ _ hx => rcases wr with wr|wr <;> [cases (unit_writes he).mp wr; cases (unit_writes hx).mp wr]
  · intro m n e x te tx eq wr
    cases te with
    | ship _ _ _ _ he => cases (unit_writes he).mp wr
    | @keep τ q i _ hq hi at_ o =>
      have := out_at hi at_
      cases tx with
      | @keep τ' q' i' _ hq' hi' at' o' =>
        have := out_at hi' at'
        obtain rfl : q = q' := by omega
        have t1 := h.tid (u,τ); have t2 := h.tid (u,τ')
        obtain ⟨rfl,same⟩ : i = i' ∧ τ.val = τ'.val := by unfold outAt at at_ at'; dsimp only at t1 t2; omega
        obtain rfl := Fin.ext same
        exact (o.eq pl.part o' (shs_far (by omega))).1
      | ship => omega
  · intro n e te rd
    cases te with
    | keep _ _ _ o => cases (own_reads o).mp rd
    | @ship τ q f v _ lead hq at_ o he =>
      have hi : (b - (17408 + 4096*(q%2)))/128 < 32 := by omega
      obtain ⟨y,oy⟩ := pl.kept hq hi o (stage_lines q hq).2.2.2.1 ⟨(b - (17408 + 4096*(q%2)))%128,by rw [h.threads]; omega⟩
      exact ⟨_,y,rfl,.keep hq hi (by unfold outAt; dsimp only; omega) oy,(own_writes oy).mpr rfl,(nomatch (own_reads oy).mp ·)⟩

/-! ## What the threads' loads return -/

theorem Play.shared_bits {a n : Nat} (hi : 1024 ≤ a ∧ a + n ≤ 25648) : ∀ l ∈ shs u a n, (G.space l).bits = 8 := fun l hl => by
  rw [(pl.space hi l hl).1]; rfl

/-- **A thread's load brings it its element**: element `i` of stage `q` of thread `τ` is element
`16384·u + 4096·q + 128·i + τ` of `input`. -/
theorem Play.fetched (hq : q < 4) (hi : i < 32) {v : Val} (o : (story h inputs tape).Own G name (u,τ) (fetch q i) 0 (ld (shs u (inAt τ q i) 2) v) e)
    (lo : Loaded 2 v ((story h inputs tape).ρ (u,τ) (fetch q i))) :
    Fetched ℓ G (16384*u + 4096*q + 128*i + τ) e ∧ G.rv e = .num ((story h inputs tape).ρ (u,τ) (fetch q i)) := by
  have tid := h.tid (u,τ)
  have cta := h.cta (u,τ)
  dsimp only at tid cta
  obtain ⟨_,he⟩ := Own.ev o
  have fe : G.fp e = shs u (inAt τ q i) 2 := by simp [Exec.fp,he,Ev.fp]
  have range : 1024 ≤ inAt τ q i ∧ inAt τ q i + 2 ≤ 17408 := by unfold inAt; omega
  have rd : G.Reads e := by simp [Exec.Reads,Exec.acc?,he,Op.mapR,Op.reads]
  have turns (t : Nat) (ht : t < 2) := pl.turns_in (u := u) (b := inAt τ q i + t) (by omega)
  constructor
  · refine ⟨by rw [fe]; simp [shs],fun t ht => ?_⟩
    obtain ⟨w,hf⟩ := pl.ad.wf.rf_total e (sh u (inAt τ q i + t)) rd ((in_own o).mpr (List.mem_map.mpr ⟨t,List.mem_range.mpr ht,rfl⟩))
    obtain ⟨m,eq,tw,ww⟩ := (turns t ht).source pl.ad (.fetch hq hi (by omega) o) hf
    cases tw with
    | fetch _ _ _ o' => cases (own_writes o').mp ww
    | @fill τ₀ q' f r v' _ lead hq' at_ of_ hw hr =>
      obtain ⟨inits,-⟩ := pl.input_num (t := (u,τ₀)) hq' hr
      obtain rfl : q = q' := by unfold inAt at at_; omega
      -- the copy put there the byte as far into its source as this one is into the stage's half
      let n := 256*i + 2*τ + t
      have hn : n < 8192 := by dsimp only [n]; omega
      have src : (G.fp r)[n]? = some (gl ℓ (input ℓ + 32768*u + 8192*q + n)) := by
        simp only [Exec.fp,hr,gls,List.getElem?_map,List.getElem?_range hn]; rfl
      obtain ⟨s,hs⟩ := pl.ad.wf.rf_total r _ ((unit_reads hr).mpr rfl) (List.mem_of_getElem? src)
      refine ⟨s,_,w,_,inits s _ hs,?_,⟨r,n,f,_,hw,src,?_,hs⟩,?_,hf⟩
      · have at_ : input ℓ + 2*(16384*u + 4096*q + 128*i + τ) + t = input ℓ + 32768*u + 8192*q + n := by dsimp only [n]; omega
        rw [at_]
        exact gl_loc (by rw [show input ℓ + 32768*u + 8192*q + n = input ℓ + 32768*(u,τ).1 + (8192*q + n) by dsimp only; omega]; exact h.source pl.casts (u,τ) (by omega))
      · simp only [shs,List.getElem?_map,List.getElem?_range hn,Option.map_some]
        congr 2; unfold inAt; dsimp only [n]; omega
      · rw [fe]; simp only [shs,List.getElem?_map,List.getElem?_range ht,Option.map_some]
  · obtain ⟨n,hn,lt⟩ := number_lt pl.ad rd (fun w l hf => by
      have hl := (pl.ad.wf.rf_wf _ _ _ hf).2.2.2
      rw [Exec.In,fe] at hl
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hl
      exact (turns t (List.mem_range.mp ht)).source_num pl.ad hf) (by rw [fe]; exact pl.shared_bits (by omega))
    have : v = .num n := by simpa [Exec.rv,Exec.acc?,he,Op.mapR,Op.rv?] using hn
    subst this
    rw [hn]
    have lo : (story h inputs tape).ρ (u,τ) (fetch q i) = n % 2^16 := lo
    rw [lo,Nat.mod_eq_of_lt (by rw [fe] at lt; simpa [shs] using lt)]

/-! ## `staging` -/

/-- A thread that reads `staging` finds what the warp's first thread stored. -/
theorem Play.saved {τ' : Fin ℓ.nthreads} {p k : Nat} {x : Ev Loc} (o : (story h inputs tape).Own G name (u,τ') p k x e) (lt : 1074 < p)
    (some_ : amax ℓ ≠ 0) (hd : τ.val % 32 = 0) : ∃ y, (story h inputs tape).Own G name (u,τ) 1073 0
      (st (shs u (25632 + 4*(τ/32)) 4) ((story h inputs tape).ρ (u,τ) 1066 % 2^32)) y := by
  have am : (kindOf ℓ (u,τ) (value (tape (u,τ)) 9)).amax = true := by simp [kindOf,some_]
  have hd' : (kindOf ℓ (u,τ) (value (tape (u,τ)) 9)).head = true := by simp [kindOf,hd]
  obtain ⟨_,r,row⟩ := pl.ran o (has_save (pl.go (u,τ)) am hd') (.inr ⟨1074,by simp [meetsAt,bars,some_],by omega,lt⟩)
  obtain ⟨fp,hb,rfl⟩ := row.record
  obtain ⟨y,oy⟩ := pl.event row (k := 0) (j := 0) rfl
  rw [show Term.eval ((story h inputs tape).ρ (u,τ)) _ = _ from save_eval h (tape (u,τ))] at hb
  obtain rfl := h.bytes_shared hb (by have := h.tid (u,τ); dsimp only at this ⊢; omega)
  exact ⟨y,oy⟩

theorem Play.turns_staging (some_ : amax ℓ ≠ 0) (hb : 25632 ≤ b ∧ b < 25648) : G.InTurns (sh u b) (StageUse (story h inputs tape) G name u b) := by
  refine ⟨fun real _ hl => by cases pl.shared (by omega) real hl with | staging _ _ s => exact ⟨_,s⟩ | _ => omega,?_,?_,?_,?_⟩
  · intro n e t
    cases t with
    | save hd at_ o =>
      obtain ⟨_,he⟩ := Own.ev o
      exact ⟨(in_own o).mpr ((mem_shs (by omega) (by omega)).mpr ⟨rfl,at_⟩),.write he,own_real o,fun _ => ⟨_,num_wv o⟩⟩
    | peek hf at_ o =>
      obtain ⟨_,he⟩ := Own.ev o
      exact ⟨(in_own o).mpr ((mem_shs (by omega) (by omega)).mpr ⟨rfl,at_⟩),.read he,own_real o,(nomatch (own_writes o).mp ·)⟩
  · intro m n e x te tx lt wr
    cases te <;> cases tx <;> try omega
    rename_i o _ _ _ _ o'
    obtain ⟨_,he⟩ := Own.ev o; obtain ⟨_,he'⟩ := Own.ev o'
    exact pl.ad.base_cause (pl.path o o' rfl (.inr ⟨1074,by simp [meetsAt,bars,some_],by omega,by omega⟩)) (proxy_own he) (proxy_own he')
  · intro m n e x te tx eq wr
    cases te with
    | peek _ _ o => cases (own_writes o).mp wr
    | @save τ _ hd at_ o =>
      cases tx with
      | @save τ' _ hd' at' o' =>
        obtain rfl : τ = τ' := Fin.ext (by omega)
        exact (o.eq pl.part o' (shs_far (by omega))).1
      | peek => omega
  · intro n e te rd
    cases te with
    | save _ _ o => cases (own_reads o).mp rd
    | @peek τ v _ hf at_ o =>
      obtain ⟨y,oy⟩ := pl.saved (τ := ⟨32*τ,by have := h.threads; omega⟩) o (by omega) some_ (by dsimp only; omega)
      exact ⟨0,y,rfl,.save (by dsimp only; omega) (by dsimp only; omega) oy,(own_writes oy).mpr rfl,(nomatch (own_reads oy).mp ·)⟩

/-- What a read of whole shared buffers returns is a number, for its bytes come in turns. -/
theorem Play.shared_num {a k : Nat} (hi : 1024 ≤ a ∧ a + k ≤ 25600 ∨ amax ℓ ≠ 0 ∧ 25632 ≤ a ∧ a + k ≤ 25648) (fr : G.fp r = shs u a k) (rd : G.Reads r) :
    ∃ n, G.rv r = .num n := by
  refine number pl.ad rd fun w l hf => ?_
  have hl : l ∈ G.fp r := (pl.ad.wf.rf_wf _ _ _ hf).2.2.2
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (fr ▸ hl)
  have := List.mem_range.mp hj
  rcases hi with hi|⟨some_,hi⟩
  · rcases Nat.lt_or_ge (a+j) 17408 with lt|ge
    · exact (pl.turns_in (u := u) (b := a+j) (by omega)).source_num pl.ad hf
    · exact (pl.turns_out (u := u) (b := a+j) (by omega)).source_num pl.ad hf
  · exact (pl.turns_staging (u := u) some_ (b := a+j) (by omega)).source_num pl.ad hf

/-- **One of the block's first four threads reads what a warp's first stored.** -/
theorem Play.peeked (some_ : amax ℓ ≠ 0) (hf : τ.val ≤ 3) {v : Val} (o : (story h inputs tape).Own G name (u,τ) 1084 0 (ld (shs u (25632 + 4*τ) 4) v) e)
    (lo : Loaded 4 v ((story h inputs tape).ρ (u,τ) 1084)) :
    ∃ (σ : Fin ℓ.nthreads) (s : E), σ.val = 32*τ ∧ (story h inputs tape).Own G name (u,σ) 1073 0
      (st (shs u (25632 + 4*τ) 4) ((story h inputs tape).ρ (u,σ) 1066 % 2^32)) s ∧ From G s e ∧
      G.rv e = .num ((story h inputs tape).ρ (u,σ) 1066 % 2^32) ∧ (story h inputs tape).ρ (u,τ) 1084 = (story h inputs tape).ρ (u,σ) 1066 % 2^32 := by
  let σ : Fin ℓ.nthreads := ⟨32*τ,by have := h.threads; omega⟩
  obtain ⟨s,os⟩ := pl.saved (τ := σ) o (by omega) some_ (by dsimp only [σ]; omega)
  rw [show 25632 + 4*(σ/32) = 25632 + 4*τ.val by dsimp only [σ]; omega] at os
  obtain ⟨_,he⟩ := Own.ev o
  have fe : G.fp e = shs u (25632 + 4*τ) 4 := by simp [Exec.fp,he,Ev.fp]
  have rd : G.Reads e := by simp [Exec.Reads,Exec.acc?,he,Op.mapR,Op.reads]
  have from_ : From G s e := by
    intro l hl
    obtain ⟨w,hf'⟩ := pl.ad.wf.rf_total e l rd hl
    rw [Exec.In,fe] at hl
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hl
    have ht := List.mem_range.mp ht
    obtain ⟨_,-,tw,ww⟩ := (pl.turns_staging (u := u) some_ (b := 25632 + 4*τ + t) (by omega)).source pl.ad (.peek hf (by omega) o) hf'
    cases tw with
    | peek _ _ o' => cases (own_writes o').mp ww
    | @save τ' _ hd at_ o' =>
      obtain rfl : τ' = σ := Fin.ext (by dsimp only [σ]; omega)
      rw [show 25632 + 4*(σ/32) = 25632 + 4*τ.val by dsimp only [σ]; omega] at o'
      rwa [(o'.eq pl.part os (shs_far (by omega))).1] at hf'
  obtain ⟨_,hs⟩ := Own.ev os
  have rv : G.rv e = .num ((story h inputs tape).ρ (u,σ) 1066 % 2^32) := by
    rw [← num_wv os]
    refine pl.ad.rv_eq rd (from_ · ·) (by simp [Exec.fp,hs,he,Ev.fp]) (.inr ⟨_,8,num_wv os,by rw [fe]; exact pl.shared_bits (by omega),?_⟩)
    rw [fe]
    exact (Nat.mod_lt _ (by decide)).trans_le (by simp [shs])
  refine ⟨σ,s,rfl,os,from_,rv,?_⟩
  have : v = .num ((story h inputs tape).ρ (u,σ) 1066 % 2^32) := by simpa [Exec.rv,Exec.acc?,he,Op.mapR,Op.rv?] using rv
  subst this
  exact Eq.trans (show _ = _ % 2^32 from lo) (Nat.mod_mod _ _)

end Uses

end Lachesis.Cast
