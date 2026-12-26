import Kernels.Cast.Bytes
import Kernels.Cast.Defined
import Kernels.Cast.Pipeline.Reduce
import Proofs.Kit.AluTotal

/-! # What a block computes

A thread's 128 numbers, each cast, and their largest magnitude; the largest of a warp's by five shuffles, and of the
block's by two more in warp 0. -/

namespace Lachesis.Cast
set_option maxRecDepth 16384
open Front Flow Pipeline Exec text

/-! ## The arithmetic -/

theorem Larger.lt {a b v : Nat} (h : Larger a b v) : v < 2^32 := h.elim AluOp.gives_f32_lt AluOp.gives_f32_lt

/-- A number rounded to FP8 has 8 bits: a two-lane result holds it beside a NaN. -/
private theorem e4m3_lt {x r : Nat} (h : Float.e4m3.round .rn false true (Float.f32.ex false x) = some r) : r < 2^8 := by
  obtain ⟨n,hn⟩ := AluOp.exists_result narrow (by decide +kernel) [2143289344,x]
  have nan : Float.e4m3.round .rn false true (Float.f32.ex false 2143289344) = none := by decide +kernel
  simp [AluOp.gives,AluOp.unspec,AluOp.lanes,narrow,CvtSrc.ex,cvtFtz,h,nan] at hn
  exact hn.2.1 ▸ Nat.mod_lt _ (by decide)

/-- The low lane of `narrow` rounds its number as one lane does. -/
theorem narrow_low {x y : Nat} (h : narrow.gives [0,x] y) :
    (AluOp.fcvt (.flt Float.f32) Float.e4m3 1 1 .rn false false true).gives [x] (y % 2^8) := by
  have zero : Float.e4m3.round .rn false true (Float.f32.ex false 0) = some 0 := by decide +kernel
  cases hr : Float.e4m3.round .rn false true (Float.f32.ex false x) with
  | none =>
    simp [AluOp.gives,AluOp.unspec,AluOp.lanes,narrow,CvtSrc.ex,cvtFtz,zero,hr,bits,show Float.e4m3.bits = 8 from rfl] at h ⊢
    exact ⟨Nat.mod_lt _ (by decide),h.2.1⟩
  | some r =>
    have := e4m3_lt hr
    simp [AluOp.gives,AluOp.unspec,AluOp.apply,AluOp.lanes,narrow,CvtSrc.ex,cvtFtz,zero,hr] at h ⊢
    omega

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {name : E → Name (Thread ℓ) Loc}

namespace Largest
variable {A B : Set Nat} {a b v : Nat}

theorem zero : Largest ℓ G ∅ 0 := fun _ z _ _ => z
theorem take {i r x m} (l : Largest ℓ G A a) (f : Fetched ℓ G i r) (rv : G.rv r = .num x) (g : Magnitude x m) (h : Larger a m v) :
    Largest ℓ G (insert i A) v := fun P z t j => t (l P z t j) f rv g h
theorem join (l : Largest ℓ G A a) (l' : Largest ℓ G B b) (h : Larger a b v) : Largest ℓ G (A ∪ B) v :=
  fun P z t j => j (l P z t j) (l' P z t j) h
theorem lt (l : Largest ℓ G A v) : v < 2^32 := l (fun _ v => v < 2^32) (by decide) (fun _ _ _ _ h => h.lt) fun _ _ h => h.lt
end Largest

/-- The same elements have the same maximum. -/
theorem Largest.of {A B : Set Nat} {v : Nat} (l : Largest ℓ G A v) (h : ∀ i, i ∈ B ↔ i ∈ A) : Largest ℓ G B v := Set.ext h ▸ l

/-! ## The lines -/

set_option maxRecDepth 100000 in
private theorem short : (kinds.all fun k => (script k).all (·.1 < 1115)) = true := by decide +kernel

/-- **In a complete execution every thread runs its whole script.** -/
theorem ended (h : Host ℓ) (inputs : Warp.Inputs ℓ program runs) (clean : ∀ t, ∀ r ∈ runs t, r.fails = false) (full : (ℓ.prog program).Complete runs) :
    ∃ tape, ∀ t p a, (p,a) ∈ (story h inputs tape).w t → ∃ i r, (story h inputs tape).Row t i p a r := by
  choose s run gone using full.run (full.not_cancels (no_cancel ℓ))
  choose tape last using fun t => of_run (run t)
  refine ⟨tape,fun t p a mem => (story h inputs tape).complete (clean t) (by change Exited _ ((tape t).st _); rw [last]; exact gone t) mem ?_⟩
  rw [lines]
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp short _ (kind_mem ℓ t _)) _ mem)

/-! ## The numbers -/

namespace Play
variable {h : Host ℓ} {inputs : Warp.Inputs ℓ program runs} {tape : ∀ t, Tape ((ℓ.prog program).env t) (runs t)}
variable (pl : Play h inputs tape G name) (done : ∀ (t : Thread ℓ) p a, (p,a) ∈ (story h inputs tape).w t → ∃ i r, (story h inputs tape).Row t i p a r)
  {u : Fin ℓ.nctas} {τ : Fin ℓ.nthreads} {q i : Nat}
include pl done

theorem cast_row (t : Thread ℓ) (hq : q < 4) (hi : i < 32) {z : Nat × Act Term} (hz : z ∈ cast q i) : ∃ i r, (story h inputs tape).Row t i z.1 z.2 r := by
  have := has_cast (pl.go t) hq hi hz
  exact done t z.1 z.2 this

/-- **A thread casts each number it loads.** -/
theorem cast_value (t : Thread ℓ) (hq : q < 4) (hi : i < 32) :
    Converts ((story h inputs tape).ρ t (fetch q i)) ((story h inputs tape).ρ t SCALE) ((story h inputs tape).ρ t (round q i) % 2^8) := by
  have val {p : Nat} {o : AluOp} {xs : List Term} (mem : (p,.alu o xs) ∈ cast q i) : o.gives (xs.map (Term.eval ((story h inputs tape).ρ t))) ((story h inputs tape).ρ t p) := by
    obtain ⟨_,_,row⟩ := pl.cast_row done t hq hi mem
    exact row.record.2
  exact ⟨_,_,val (p := fetch q i + 1) (xs := [.var (fetch q i)]) (by simp [cast,widen,times]),
    val (p := fetch q i + 4) (xs := [.var SCALE,.var (fetch q i + 1)]) (by simp [cast,widen,times]),
    narrow_low (val (xs := [.lit 0,.var (fetch q i + 4)]) (by simp [cast]))⟩

/-- **A thread's running maximum** past its last number. -/
theorem thread_max : Largest ℓ G {i | i / 16384 = u ∧ i % 128 = τ} ((story h inputs tape).ρ (u,τ) 1038) := by
  have hτ : τ.val < 128 := h.tid (u,τ)
  have go : ∀ n ≤ 128, Largest ℓ G {i | i / 16384 = u ∧ i % 128 = τ ∧ i % 16384 / 128 < n}
      (if n = 0 then 0 else (story h inputs tape).ρ (u,τ) (fetch ((n-1)/32) ((n-1)%32) + 3)) := by
    intro n hn
    induction n with
    | zero => simpa using Largest.zero
    | succ n ih =>
      have hq : n/32 < 4 := by omega
      have hi : n%32 < 32 := by omega
      have row {z} := pl.cast_row done (u,τ) hq hi (z := z)
      obtain ⟨_,_,r0⟩ := row (.head _)
      obtain ⟨_,_,r1⟩ := row (.tail _ (.head _))
      obtain ⟨_,_,r2⟩ := row (.tail _ (.tail _ (.head _)))
      obtain ⟨_,_,r3⟩ := row (.tail _ (.tail _ (.tail _ (.head _))))
      obtain ⟨fp,v,hb,hv,rfl⟩ := r0.record
      obtain ⟨e,own⟩ := pl.event r0 (k := 0) (j := 0) rfl
      rw [show Term.eval ((story h inputs tape).ρ (u,τ)) _ = _ from in_eval h (tape (u,τ)) (by omega)] at hb
      obtain rfl := h.bytes_shared hb (by dsimp only; omega)
      obtain ⟨F,rv⟩ := pl.fetched hq hi own hv
      have := (ih (by omega)).take F rv ⟨_,r1.record.2,r2.record.2⟩ (v := (story h inputs tape).ρ (u,τ) (fetch (n/32) (n%32) + 3)) (by
        have top := r3.record.2
        rcases Nat.eq_zero_or_pos n with rfl|pos
        · exact .inr top
        rw [ite_eq_right pos.ne']
        by_cases first : n%32 = 0
        · rw [show (n-1)/32 = n/32-1 by omega,show (n-1)%32 = 31 by omega]
          rw [ite_eq_left first,ite_eq_right (show n/32 ≠ 0 by omega)] at top
          exact .inl top
        · rw [show (n-1)/32 = n/32 by omega,show (n-1)%32 = n%32-1 by omega]
          rw [ite_eq_right first] at top
          exact .inl top)
      simpa using this.of fun i => by simp only [Set.mem_ofPred_eq,Set.mem_insert_iff]; omega
  exact (go 128 le_rfl).of fun i => by simp only [Set.mem_ofPred_eq]; omega

variable (T : Told ℓ runs) (met : (ℓ.prog program).Met runs)
include T met

omit pl in
/-- **A step of a reduction**: lanes below `n` take in the maxima of the `n` above them. -/
theorem gathered {p n k : Nat} {v : Term} {A : Nat → Set Nat} (B : Nat → Set Nat) (hn : 2*n ≤ 32)
    (low : ∀ τ : Fin ℓ.nthreads, τ.val/32 = k → τ.val%32 < 2*n →
      Largest ℓ G (A τ) (v.eval ((story h inputs tape).ρ (u,τ))) ∧ ∀ z ∈ gather p n v, z ∈ (story h inputs tape).w (u,τ))
    (both : ∀ τ, τ/32 = k → τ%32 < n → B τ = A τ ∪ A (τ+n)) (τ : Fin ℓ.nthreads) (hk : τ.val/32 = k) (hτ : τ.val%32 < n) :
    Largest ℓ G (B τ) ((story h inputs tape).ρ (u,τ) (p+1)) := by
  have := h.tid (u,τ)
  let σ : Fin ℓ.nthreads := ⟨τ+n,by have := h.threads; omega⟩
  obtain ⟨a,la⟩ := low τ hk (by omega)
  obtain ⟨b,lb⟩ := low σ (by change (τ.val+n)/32 = k; omega) (by change (τ.val+n)%32 < _; omega)
  obtain ⟨_,_,r0⟩ := done _ _ _ (la _ (.head _))
  obtain ⟨_,_,r1⟩ := done _ _ _ (la _ (.tail _ (.head _)))
  obtain ⟨_,_,r2⟩ := done _ _ _ (lb _ (.head _))
  have got := r0.shuffled met (T.crew h tape (u,τ) (u,σ) (by change τ.val/32 = (τ.val+n)/32; omega)) rfl rfl (by change τ.val%32 + n < 32; omega) r2
  rw [Nat.mod_eq_of_lt b.lt] at got
  rw [both _ hk hτ]
  exact a.join b (.inl (by rw [← got]; exact r1.record.2))

variable (am : amax ℓ ≠ 0)
include am

omit done T met in
/-- The maximum's lines are in a thread's script, where the host passes `amax`. -/
theorem has (z : Nat × Act Term) (hz : z ∈ combine (kindOf ℓ (u,τ) (value (tape (u,τ)) 9))) : z ∈ (story h inputs tape).w (u,τ) :=
  have : (kindOf ℓ (u,τ) (value (tape (u,τ)) 9)).amax = true := by simpa [kindOf] using am
  List.mem_flatMap.mpr ⟨endLeg (kindOf ℓ (u,τ) (value (tape (u,τ)) 9)),by simp [legs,pl.go],by simp [endLeg,conclude,this,hz]⟩

/-- **A warp's first lane holds the warp's largest magnitude** past five shuffles. -/
theorem warp_max (hτ : τ.val % 32 = 0) : Largest ℓ G {i | i / 16384 = u ∧ i % 128 / 32 = τ.val / 32} ((story h inputs tape).ρ (u,τ) 1066) := by
  let B (n τ : Nat) : Set Nat := {i | i / 16384 = u ∧ i % 128 / 32 = τ / 32 ∧ i % n = τ % n}
  have step (p n v : Nat) (line : (p,n,v) ∈ [(1057,16,1038),(1059,8,1058),(1061,4,1060),(1063,2,1062),(1065,1,1064)])
      (low : ∀ σ : Fin ℓ.nthreads, σ.val/32 = τ.val/32 → σ.val%32 < 2*n → Largest ℓ G (B (2*n) σ) ((story h inputs tape).ρ (u,σ) v)) :
      ∀ σ : Fin ℓ.nthreads, σ.val/32 = τ.val/32 → σ.val%32 < n → Largest ℓ G (B n σ) ((story h inputs tape).ρ (u,σ) (p+1)) := by
    simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at line
    rcases line with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      exact gathered done T met (v := .var _) (B _) (by decide)
        (fun σ hk hσ => ⟨low σ hk hσ,fun z hz => pl.has am z (by simp only [combine,List.mem_append]; tauto)⟩)
        fun σ hk hσ => by ext i; simp only [B,Set.mem_ofPred_eq,Set.mem_union]; omega
  have := step 1065 1 1064 (by simp) (step 1063 2 1062 (by simp) (step 1061 4 1060 (by simp) (step 1059 8 1058 (by simp)
    (step 1057 16 1038 (by simp) fun σ hk _ => (pl.thread_max done).of fun i => by
      have : σ.val < 128 := h.tid (u,σ); simp only [B,Set.mem_ofPred_eq]; omega)))) τ rfl (by omega)
  exact this.of fun i => by simp only [B,Set.mem_ofPred_eq]; omega

/-- **One of the first four threads reads a warp's largest magnitude** where the warp's first stored it. -/
theorem peek_max (hτ : τ.val ≤ 3) : Largest ℓ G {i | i / 16384 = u ∧ i % 128 / 32 = τ} ((story h inputs tape).ρ (u,τ) 1084) ∧
    ∃ s r, G.IsThread s ∧ G.wv s = .num ((story h inputs tape).ρ (u,τ) 1084) ∧ G.ctaOf r = u ∧ (G.fp r).length = 4 ∧ From G s r := by
  obtain ⟨_,_,row⟩ := done (u,τ) _ _ (pl.has am (1084,.load (.sp .shared) 4 (.disp (.binary (.add 32) (.lit 25632) (.binary (.shl 32) (.var TID) (.lit 2))) 32 0))
    (by simp [combine,kindOf,hτ,show τ.val < 32 by omega]))
  obtain ⟨fp,v,hb,hv,rfl⟩ := row.record
  obtain ⟨e,own⟩ := pl.event row (k := 0) (j := 0) rfl
  rw [show Term.eval ((story h inputs tape).ρ (u,τ)) _ = _ from peek_eval h (tape (u,τ))] at hb
  obtain rfl := h.bytes_shared hb (by dsimp only; omega)
  obtain ⟨σ,s,hσ,store,from_,-,eq⟩ := pl.peeked am hτ own hv
  have most := pl.warp_max done T met am (u := u) (τ := σ) (by omega)
  rw [Nat.mod_eq_of_lt most.lt] at eq store
  obtain ⟨_,hs⟩ := Own.ev store
  obtain ⟨_,he⟩ := Own.ev own
  rw [eq]
  refine ⟨by rwa [show σ.val/32 = τ by omega] at most,s,e,⟨_,_,_,_,hs⟩,by simp [Exec.wv,Exec.acc?,hs,Op.mapR],own.cta pl.part,
    by simp [Exec.fp,he,Ev.fp],from_⟩

/-- **What a block raises `amax` with** is its largest magnitude, joined from its warps'. -/
theorem block_max (hτ : τ.val = 0) : BlockMax ℓ G u ((story h inputs tape).ρ (u,τ) 1088 % 2^32) := by
  have peek (σ : Fin ℓ.nthreads) (hσ : σ.val ≤ 3) := pl.peek_max done T met am (u := u) hσ
  let A (n τ : Nat) : Set Nat := {i | i / 16384 = u ∧ i % 128 / 32 % n = τ}
  have two := gathered done T met (u := u) (p := 1085) (n := 2) (k := 0) (v := .var 1084) (A := A 4) (A 2) (by decide)
    (fun σ hk hσ => ⟨(peek σ (by omega)).1.of fun i => by simp only [A,Set.mem_ofPred_eq]; omega,fun z hz => pl.has am z (by
      simp only [combine,kindOf,show σ.val ≤ 3 by omega,show σ.val < 32 by omega,decide_true,ite_true,List.mem_append]; tauto)⟩)
    (fun σ hk hσ => by ext i; simp only [A,Set.mem_ofPred_eq,Set.mem_union]; omega)
  have most := gathered done T met (p := 1087) (n := 1) (v := .var 1086) (fun _ => {i | i / 16384 = u}) (by decide)
    (fun σ hk hσ => ⟨two σ hk hσ,fun z hz => pl.has am z (by
      simp only [combine,kindOf,show σ.val < 32 by omega,decide_true,ite_true,List.mem_append]; tauto)⟩)
    (fun σ hk hσ => by ext i; simp only [A,Set.mem_ofPred_eq,Set.mem_union]; omega) τ (by omega) (by omega)
  rw [Nat.mod_eq_of_lt most.lt]
  refine ⟨most,fun k hk => ?_⟩
  obtain ⟨m,s,r,hs⟩ := peek ⟨k,by have := h.threads; omega⟩ (by dsimp only; omega)
  exact ⟨_,s,r,m,hs⟩

#print axioms cast_value
#print axioms block_max
#print axioms ended
end Play
end Lachesis.Cast
