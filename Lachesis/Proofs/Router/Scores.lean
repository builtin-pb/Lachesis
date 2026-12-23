import Proofs.Router.Bias

/-!
# The two score arrays, PCs 96–127

All 256 lanes load a logit. The approximation may produce any word,
including a NaN. The two addresses depend only on thread and block.
-/

namespace Lachesis.Router

open Front Flow

variable {ℓ : KLaunch} {d : KDecoded} {y : Challenge ℓ d} {bias : Nat}

def routeRegs (y : Challenge ℓ d) (flag : Nat) : Regs :=
  [(5,262144),(6,524288),(8,y.t.2.val%32),(10,y.t.2.val/32),(13,y.t.2.val),
   (14,8),(17,1),(19,y.t.1.val),(20,256),(76,flag)]

/-- The three arrays start at offsets 0, 256, and 512 words from
the start of the sigmoid array in the shared window. -/
theorem shared_address {p base : Nat} (hp : base + p < 520) :
    ofInt 32 ((AluOp.apply (.add 32)
      [1024+4*base, AluOp.apply (.shl 32) [p,2]] : Nat) + (0 : Int)) =
      1024+4*(base+p) := by
  change ofInt 32 (((1024 + 4*base + (p <<< 2)%2^32)%2^32 : Nat) + (0 : Int)) = _
  rw [Nat.shiftLeft_eq,Int.add_zero,ofInt_natCast]
  omega

def SharedRead (y : Challenge ℓ d) (p v : Nat) : Prop :=
  ∃ (i : Nat) (w : Val), y.rs[i]? = some ⟨[[.acc ⟨sharedWord y.t.1 p,.read .weak .ret w⟩]],[]⟩ ∧ Loaded 4 w v

private theorem logit_address (y : Challenge ℓ d) :
    ofInt 64 ((AluOp.apply (.add 64) [ptr ℓ .logits,AluOp.apply (.shl 64)
      [AluOp.apply (.madLo 64) [AluOp.apply (.cvt 64 32 true) [256],
        AluOp.apply (.cvt 64 32 false) [y.t.1.val],
        AluOp.apply (.cvt 64 32 false) [y.t.2.val]],2]] : Nat) + (0 : Int)) =
      ptr ℓ .logits + 4 * (256*y.t.1.val + y.t.2.val) := by
  have he := y.hc.end_address y.hc.scores
  simp only [bytes,width,elements] at he
  have ht := y.threads
  have hc := y.cta
  have hg := y.hc.admits.1.1
  rw [cvt_s (by decide)]
  simp only [AluOp.apply,Bool.false_eq_true,↓reduceIte,Nat.shiftLeft_eq,
    show Nat.min (2%2^32) 64 = 2 by rfl,Int.add_zero,ofInt_natCast]
  omega

private theorem logit (h : Point y 96 1 3 12 (beforeCount y bias)) :
    ∃ x, HostRead y .logits (4*(256*y.t.1.val + y.t.2.val)) 4 x ∧
      Point y 112 1 3 12 ((88,x)::(76,(ℓ.arg 0).field 0 1)::beforeCount y bias) := by
  have h := h.arg rfl rfl (by decide) (by decide) 0 rfl
    (by decide) (by decide) (by decide) (by decide)
  router_alu h 1
  have h := h.branch (q := 99) (ε := 12) rfl rfl (by decide) (by decide)
    (by split <;> rfl) (by decide)
  have h := h.arg rfl rfl (by decide) (by decide) 88 rfl
    (by decide) (by decide) (by decide) (by decide)
  router_alu h 1
  have h := h.pin ((ptr_null ℓ .logits).trans (ite_eq_right y.hc.scores))
  have h := h.branch (q := 102) (ε := 12) rfl rfl (by decide) (by decide) rfl (by decide)
  router_alu h 1
  have h := h.branch (q := 104) (ε := 12) rfl rfl (by decide) (by decide) rfl (by decide)
  router_alu h 7
  obtain ⟨fp,hf,hi⟩ := global_bytes y.decoded y.hc y.t .logits
    (off := 4*(256*y.t.1.val + y.t.2.val)) (k := 4) y.hc.scores
    (by decide) (by simp [width]) (Nat.mul_mod_right _ _)
    (by have := y.threads; have := y.cta; simp only [bytes,width,elements]; omega)
  obtain ⟨x,hx,h⟩ := h.hostLoad rfl (by exact congrArg some (logit_address y))
    (by decide) (by decide) hf rfl (by decide) hi
  exact ⟨x,hx,
    h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

/-- For input logit `x` with BF16 correction `bias`, `v` is the
unbiased score and `s` is the score used in comparisons. The `tanh`
of half the logit gives a 32-bit `z`, within PTX's error of tanh. -/
def Score (x bias v s : Nat) : Prop :=
  ∃ a z m b, (AluOp.flt .mul Float.f32 1 .rn true false).gives [x,1056964608] a ∧
    z < 2^32 ∧
    (AluOp.flt .mul Float.f32 1 .rn true false).gives [z,1056964608] m ∧
    (AluOp.flt .add Float.f32 1 .rn true false).gives [m,1056964608] v ∧
    (AluOp.fcvt (.flt Float.bf16) Float.f32 1 1 .rn false false false).gives [bias] b ∧
    (AluOp.flt .add Float.f32 1 .rn true false).gives [v,b] s

theorem scores_exact (h : Point y 96 1 3 12 (beforeCount y bias)) :
    ∃ x v s, HostRead y .logits (4*(256*y.t.1.val + y.t.2.val)) 4 x ∧
      Score x bias v s ∧ v < 2^32 ∧ s < 2^32 ∧
      Stored y.rs y.rs.length (sharedWord y.t.1 y.t.2) v ∧
      Stored y.rs y.rs.length (sharedWord y.t.1 (256+y.t.2.val)) s ∧
      Point y 128 1 5 12 ((96,s)::routeRegs y ((ℓ.arg 0).field 0 1)) := by
  obtain ⟨x,hx,h⟩ := logit h
  have ht := y.threads
  obtain ⟨a,ha,h⟩ := h.alu rfl rfl rfl (AluOp.gives_total _ (by decide) _) (by decide) (by decide)
  obtain ⟨z,hz,h⟩ := h.tanh rfl (by decide)
  obtain ⟨m,hmul,h⟩ := h.alu rfl rfl rfl (AluOp.gives_total _ (by decide) _) (by decide) (by decide)
  obtain ⟨v,hhalf,h⟩ := h.alu rfl rfl rfl (AluOp.gives_total _ (by decide) _) (by decide) (by decide)
  have h := h.branch (q := 117) (ε := 12) rfl rfl (by decide) (by decide) rfl (by decide)
  router_alu h 3
  obtain ⟨hv,h⟩ := h.storeWith rfl (by
      have e := shared_address (base := 0) (p := y.t.2.val) (by omega)
      rw [Nat.zero_add] at e; exact congrArg some e)
    rfl (by decide) (by decide) (shared_bytes y.decoded y.hc.cluster y.t (p := y.t.2.val) (by omega))
    (.shared .score)
  obtain ⟨b,hb,h⟩ := h.alu rfl rfl rfl (AluOp.gives_total _ (by decide) _) (by decide) (by decide)
  obtain ⟨s,hadd,h⟩ := h.alu rfl rfl rfl (AluOp.gives_total _ (by decide) _) (by decide) (by decide)
  have h := h.branch (q := 124) (ε := 12) rfl rfl (by decide) (by decide) rfl (by decide)
  router_alu h 3
  obtain ⟨hs,h⟩ := h.storeWith rfl (by
      exact congrArg some (shared_address (base := 256) (p := y.t.2.val) (by omega)))
    rfl (by decide) (by decide) (shared_bytes y.decoded y.hc.cluster y.t (p := 256+y.t.2.val) (by omega))
    (.shared .bias)
  have hvl := AluOp.gives_f32_lt hhalf
  have hsl := AluOp.gives_f32_lt hadd
  rw [Nat.mod_eq_of_lt hvl] at hv
  rw [Nat.mod_eq_of_lt hsl] at hs
  exact ⟨x,v,s,hx,⟨a,z,m,b,ha,hz,hmul,hhalf,hb,hadd⟩,hvl,hsl,hv,hs,
    h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

#print axioms scores_exact

end Lachesis.Router
