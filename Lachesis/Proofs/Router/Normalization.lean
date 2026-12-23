import Proofs.Router.Scores
import Proofs.Router.Outputs
import Proofs.Kit.ApproxTotal

/-!
# Warp zero's normalization, PCs 615–630

Each lane adds its partner's value at distances 16, 8, 4, 2 and 1.
The sums remain lane-specific because PTX can leave NaN payloads open.
The final division has the model's approximation bound.
-/

namespace Lachesis.Router
open Front Flow

variable {ℓ : KLaunch} {d : KDecoded} {y : Challenge ℓ d} {flag id v : Nat}

private theorem bf16_round_lt {x : Float.Ex} {r : Nat}
    (h : Float.bf16.round .rn false false x = some r) : r < 2^16 := by
  have hs : ∀ s, Float.bf16.sign s ≤ 2^15 := by intro s; cases s <;> decide
  have hi : ∀ s, Float.bf16.inf s = some (Float.bf16.sign s + 0x7f80) := by
    intro s; cases s <;> rfl
  have hl : Float.bf16.low = 0 := rfl
  cases x with
  | nan c => cases c <;> simp [Float.Fmt.round,hl] at h; rw [← h]; decide
  | inf s => simp [Float.Fmt.round,hi,hl] at h; have := hs s; omega
  | num s n d q =>
    have := hs s
    simp only [Float.Fmt.round,hi,show Float.bf16.maxFin = 0x7f7f from rfl,hl,pow_zero,mul_one,Option.map_id'] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> omega

/-- Even when the result is an unspecified NaN, the conversion writes
a 16-bit BF16 representation. -/
theorem bf16_lt {a w : Nat}
    (h : AluOp.gives (.fcvt (.flt Float.f32) Float.bf16 1 1 .rn false false false) [a] w) :
    w < 2^16 := by
  simp only [AluOp.gives,AluOp.unspec,AluOp.apply,AluOp.lanes,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    show List.range 1 = [0] by rfl,List.map_cons,List.map_nil] at h
  generalize hr : Float.Fmt.round _ _ _ _ _ = r at h
  cases r with
  | none => simp at h; exact h.1
  | some r => simp at h; rw [h]; exact bf16_round_lt hr

private theorem division {b : Regs} {a c : Nat}
    (h : Point y 629 36 14 91 b) (ha : b.lookup 494 = some a) (hc : b.lookup 495 = some c) :
    ∃ r, Float.Holds (.div false) true [a,c] r ∧ Point y 630 36 14 91 ((496,r)::b) := by
  obtain ⟨s,hs,hr⟩ := h
  have hl : y.env.code[629]? = some (none,.approx (.div false) true 496 [.reg 494,.reg 495]) :=
    y.fetch (by decide) rfl
  rw [← hs.place] at hl
  obtain ⟨n,hn⟩ := Float.holds_total (.div false) true [a,c]
  have can : Can y.env s (.approx (.div false) true 496 [.reg 494,.reg 495]) := by
    refine ⟨⟨([a,c],n),hn⟩,⟨[],[]⟩,(s.set 496 n).adv,?_⟩
    simp [Instr.step,TState.val,hr ha,hr hc,guard,Float.Fn.arity,Float.stepApprox]
  obtain ⟨z,hz,r,hg,hb⟩ := hs.silent (p := 630) (ε := 91)
    (P := fun z => ∃ r, Float.Holds (.div false) true [a,c] r ∧ Knows z ((496,r)::b))
    (by decide) (by decide) (can.valid hl rfl hs.clear) (by
      intro r z hstep
      obtain ⟨ch,he⟩ := took hl rfl hs.clear hstep
      simp [Instr.step,TState.val,hr ha,hr hc,guard,Float.Fn.arity,Option.bind_eq_some_iff] at he
      obtain ⟨v,hv,rfl,rfl⟩ := he
      unfold Float.stepApprox at hv
      split at hv
      · rename_i hargs
        cases hv
        exact ⟨rfl,congrArg Nat.succ hs.place,hs.clear,_,by rw [hargs]; exact ch.2,hr.add _ _⟩
      · contradiction)
  exact ⟨r,hg,z,hz,hb⟩

/-- The partner of this lane in a full-warp butterfly. -/
def partner (q : Fin 32) (distance : Nat) : Fin 32 :=
  ⟨(shflSrc .bfly q distance 31).1%32,Nat.mod_lt _ (by decide)⟩

/-- One peer exchange and its dependent floating-point addition. -/
def Exchange (u : Nat → Offers) (q : Fin 32) (m distance a b : Nat) : Prop :=
  u m q = some ⟨meetingPc m,a % 2^32⟩ ∧
  ∃ x, u m (partner q distance) = some ⟨meetingPc m,x⟩ ∧
    AluOp.gives (.flt .add Float.f32 1 .rn true false) [a,x] b

/-- The source's score times mRouteScale divided by the reduction plus
mSumEpsilon. All three operations use FTZ. The division feeds a single
round-to-nearest BF16 conversion. -/
def Scaled (ℓ : KLaunch) (v total weight : Nat) : Prop :=
  ∃ num den r,
    AluOp.gives (.flt .mul Float.f32 1 .rn true false) [v,(ℓ.arg 0).field 216 4] num ∧
    AluOp.gives (.flt .add Float.f32 1 .rn true false) [total,(ℓ.arg 0).field 220 4] den ∧
    Float.Holds (.div false) true [num,den] r ∧
    AluOp.gives (.fcvt (.flt Float.f32) Float.bf16 1 1 .rn false false false) [r] weight

/-- Warp zero's last five meetings as observed by lane q. -/
def Normalization (ℓ : KLaunch) (u : Nat → Offers) (q : Fin 32) (v weight : Nat) : Prop :=
  ∃ a b c d total, Exchange u q 31 16 v a ∧ Exchange u q 32 8 a b ∧
    Exchange u q 33 4 b c ∧ Exchange u q 34 2 c d ∧ Exchange u q 35 1 d total ∧
    Scaled ℓ v total weight

private theorem exchange {pc m a x p t distance : Nat} {b : Regs}
    (h : Point y pc m 14 91 b) (hw : y.t.2.val/32 = 0)
    (shuffle : instruction pc = (none,.shfl .bfly x p (.reg a) (.imm distance) (.imm 31) (.imm full)))
    (add : instruction (pc+1) =
      (none,.alu (.flt .add Float.f32 1 .rn true false) t [.reg a,.reg x]))
    (free : (a == x) = false ∧ (a == p) = false ∧ (x == p) = false)
    (hv : b.lookup a = some v)
    (site : pc = meetingPc m) (hm : 31 ≤ m ∧ m < 36) (hp : pc < 691) :
    let pair := shflSrc .bfly y.env.lane distance 31
    ∃ n r, Exchange y.u y.env.lane m distance v n ∧
      Point y (pc+2) (m+1) 14 91 ((t,n)::(p,if pair.2 then 1 else 0)::(x,r)::b) := by
  obtain ⟨sent,gathered,o,reply,h⟩ := h.shuffle shuffle (x := v) hv (by omega) (by omega)
    (by simpa [rounds,hw] using hm.2) (by omega)
    (by
      refine ⟨site,Nat.mod_lt _ (Nat.two_pow_pos _),by omega,by omega,by omega,?_,?_⟩
      · unfold groupLow; omega
      · unfold expertLow; omega)
  obtain ⟨n,hadd,h⟩ := h.alu add (ns := [v,o.arg]) (by
      simp [operand,TState.val,List.lookup_cons,hv,free.1,free.2.1,free.2.2]) rfl
    (AluOp.gives_total _ (by decide) _) (by omega) (by omega)
  refine ⟨n,o.arg,⟨by rw [site] at sent; exact sent,o.arg,?_,hadd⟩,h⟩
  rw [← (gathered.sent reply).site]
  exact reply

/-- All 32 lanes normalize, even those that will skip the routed stores.
The output predicate at PC 615 is retained for those stores. -/
theorem normalize
    (h : Point y 615 31 14 91 ((472,v)::(398,id)::(251,8)::routeRegs y flag))
    (hw : y.t.2.val/32 = 0) :
    ∃ weight, Normalization ℓ y.u y.env.lane v weight ∧ weight < 2^16 ∧
      Point y 631 36 14 91 (outputRegs y flag id weight) := by
  router_alu h 1
  have h := h.pin (show AluOp.apply (.setp .ge 32 true) [y.t.2.val%32,8] =
      (if 8 ≤ y.t.2.val%32 then 1 else 0) by
    rw [setp_s32 (by omega) (by decide)]
    simp only [Cmp.test,decide_eq_true_eq,Int.ofNat_le])
  obtain ⟨a,_,ha,h⟩ := exchange h hw rfl rfl (by decide) rfl rfl (by decide) (by decide)
  obtain ⟨b,_,hb,h⟩ := exchange h hw rfl rfl (by decide) rfl rfl (by decide) (by decide)
  obtain ⟨c,_,hc,h⟩ := exchange h hw rfl rfl (by decide) rfl rfl (by decide) (by decide)
  obtain ⟨d,_,hd,h⟩ := exchange h hw rfl rfl (by decide) rfl rfl (by decide) (by decide)
  obtain ⟨total,_,ht,h⟩ := exchange h hw rfl rfl (by decide) rfl rfl (by decide) (by decide)
  have h := h.arg2 rfl rfl (by decide) (by decide) 216 rfl rfl (by decide)
  obtain ⟨num,hn,h⟩ := h.alu rfl rfl rfl (AluOp.gives_total _ (by decide) _) (by decide) (by decide)
  obtain ⟨den,he,h⟩ := h.alu rfl rfl rfl (AluOp.gives_total _ (by decide) _) (by decide) (by decide)
  obtain ⟨r,hr,h⟩ := division h rfl rfl
  obtain ⟨w,hg,h⟩ := h.alu rfl rfl rfl (bf16_gives _ _) (by decide) (by decide)
  exact ⟨w,⟨a,b,c,d,total,ha,hb,hc,hd,ht,num,den,r,hn,he,hr,hg⟩,bf16_lt hg,
    h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

/-- A warp-wide stage of the floating-point reduction. -/
def Butterfly (distance : Nat) (a b : Fin 32 → Nat) : Prop :=
  ∀ q, AluOp.gives (.flt .add Float.f32 1 .rn true false) [a q,a (partner q distance)] (b q)

/-- The weight formula on the lane values alone. The order and the
rounding of the five sums are those of the compiled reduction. -/
def WarpWeights (ℓ : KLaunch) (v w : Fin 32 → Nat) : Prop :=
  ∃ a b c d total, Butterfly 16 v a ∧ Butterfly 8 a b ∧ Butterfly 4 b c ∧
    Butterfly 2 c d ∧ Butterfly 1 d total ∧ ∀ q, Scaled ℓ (v q) (total q) (w q)

private theorem butterfly {u : Nat → Offers} {a b : Fin 32 → Nat} {m distance : Nat}
    (h : ∀ q, Exchange u q m distance (a q) (b q)) : Butterfly distance a b := by
  intro q
  obtain ⟨x,reply,add⟩ := (h q).2
  rw [(h (partner q distance)).1,Option.some.injEq] at reply
  cases reply
  simpa only [AluOp.gives,AluOp.unspec,AluOp.apply,AluOp.lanes_flt_one,
    List.map_cons,Float.f32_ex_mod] using add

/-- Each reply is the word its partner sent at this same meeting.
This identifies all 160 additions without choosing a NaN payload. -/
theorem warp_weights {u : Nat → Offers} {v w : Fin 32 → Nat}
    (h : ∀ q, Normalization ℓ u q (v q) (w q)) : WarpWeights ℓ v w := by
  unfold Normalization at h
  choose a b c d total h using h
  exact ⟨a,b,c,d,total,butterfly (fun q => (h q).1),butterfly (fun q => (h q).2.1),
    butterfly (fun q => (h q).2.2.1),butterfly (fun q => (h q).2.2.2.1),
    butterfly (fun q => (h q).2.2.2.2.1),fun q => (h q).2.2.2.2.2⟩

#print axioms bf16_lt
#print axioms normalize
#print axioms warp_weights

end Lachesis.Router
