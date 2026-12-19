import Proofs.Router.Launch
import Proofs.Router.Count

/-!
# The optional count pass, PCs 42–95

A zero pointer skips the pass. Otherwise the signed comparison at PC 53
tests each lane's first index. Active lanes write at most three words
at the grid stride. Each back edge to PC 72 costs six extra steps, and
the test at PC 78 skips the unrolled loop.
-/

namespace Lachesis.Router

open Front

variable {ℓ : KLaunch} {d : KDecoded} {y : Challenge ℓ d} {bias : Nat}

namespace Count

def word (y : Challenge ℓ d) (j : Nat) :=
  256*y.t.1.val + y.t.2.val + j*(256*ℓ.grid.1)

/-- Every in-bounds word assigned to this thread is zeroed. -/
def Cleared (y : Challenge ℓ d) : Prop :=
  ptr ℓ .counts ≠ 0 → ∀ j, word y j < elements ℓ .counts →
    OutputStore y .counts 4 (4*word y j) 0

private theorem word_next (y : Challenge ℓ d) (j : Nat) :
    word y (j+1) = word y j + 256*ℓ.grid.1 := by
  unfold word
  rw [Nat.succ_mul j]; omega

private theorem fits {j : Nat} (hp : ptr ℓ .counts ≠ 0) (hj : word y j < elements ℓ .counts) :
    ptr ℓ .counts + 4 * word y j < 2^64 := by
  obtain ⟨_,A,hA,_,ha⟩ := y.hc.buffers .counts hp
  have hb := y.hc.admits.2.2.2.2.1 A hA
  change ptr ℓ .counts + 4*elements ℓ .counts ≤ _ at ha
  omega

private def iteration (y : Challenge ℓ d) (bias n j : Nat) : Regs :=
  (40,word y j)::(42,256*ℓ.grid.1)::(55,n)::(59,ptr ℓ .counts+4*word y j)::
  (60,4*(256*ℓ.grid.1))::(63,2^32-(n+1-j))::beforeCount y bias

private theorem finish {j δ : Nat} (hj : j ≤ 3) (hd : δ ≤ 12)
    (h : Point y 96 1 j δ (beforeCount y bias)) : Point y 96 1 3 12 (beforeCount y bias) :=
  (h.relax hd).skip hj (by intro m _ hm; simp only [Needed]; omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem scalar (hc : Contract ℓ d) {n j : Nat} (hp : ptr ℓ .counts ≠ 0)
    (hn : n ≤ 2) (hbound : word y n < elements ℓ .counts) (hj : j ≤ n)
    (h : Point y 72 1 j (6*j) (iteration y bias n j)) :
    (∀ q, j ≤ q → q ≤ n → OutputStore y .counts 4 (4*word y q) 0) ∧
    Point y 96 1 3 12 (beforeCount y bias) := by
  have hword {q : Nat} (hq : q ≤ n) : word y q < elements ℓ .counts :=
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ hq) _) hbound
  have hbase := hword hj
  obtain ⟨fp,he,hi⟩ := global_bytes y.decoded y.hc y.t .counts (off := 4*word y j) (k := 4)
    hp (by decide) (by simp [width]) (by omega) (by change _ ≤ 4*elements ℓ .counts; omega)
  have ha : operand y (iteration y bias n j) (.disp 59 64 0) =
      some (ptr ℓ .counts+4*word y j) := by
    change some (ofInt 64 (↑(ptr ℓ .counts+4*word y j) + 0)) = _
    rw [Int.add_zero,ofInt_natCast,Nat.mod_eq_of_lt (fits hp hbase)]
  obtain ⟨hs,h⟩ := h.storeWith rfl ha rfl (by decide) (by omega) he (.output (.count j (by omega)) hi)
  have hz : OutputStore y .counts 4 (4*word y j) 0 :=
    ⟨fp,global_order y.decoded y.hc y.t he hi,hs⟩
  router_alu h 4
  have h := h.pin (loop hn hj)
  rcases hj.eq_or_lt with heq | hj
  · have h := h.branch (q := 78) (ε := 6*j) rfl rfl (by decide) (by omega)
      (by simp [heq]) (by omega)
    router_alu h 1
    have h := (h.pin (leave hn)).branch (q := 96) (ε := 6*j) rfl rfl (by decide) (by omega)
      rfl (by omega)
    refine ⟨fun q hq hn => (show j = q by omega) ▸ hz,?_⟩
    refine finish (j := j+1) (δ := 6*j) (by omega) (by omega) ?_
    exact h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · have h := h.branch (q := 72) (ε := 6*(j+1)) rfl rfl (by decide) (by omega)
      (by simp [hj]) (by omega)
    have hnext := hword (q := j+1) hj
    have hw := hc.stride hp
    have h40 : AluOp.apply (.add 32) [word y j,256*ℓ.grid.1] = word y (j+1) := by
      rw [AluOp.apply,← word_next,Nat.mod_eq_of_lt (by omega)]
    have h59 : AluOp.apply (.add 64) [ptr ℓ .counts+4*word y j,4*(256*ℓ.grid.1)] =
        ptr ℓ .counts+4*word y (j+1) := by
      rw [AluOp.apply,show ptr ℓ .counts+4*word y j+4*(256*ℓ.grid.1) =
        ptr ℓ .counts+4*word y (j+1) by rw [word_next]; omega,Nat.mod_eq_of_lt (fits hp hnext)]
    have h63 := (increment hn hj.le).trans (ite_eq_left hj)
    obtain ⟨hz',res⟩ := scalar hc (j := j+1) hp hn hbound hj
      (h.keep ⟨congrArg some h40,rfl,rfl,congrArg some h59,rfl,congrArg some h63,
        rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
    refine ⟨?_,res⟩
    intro q hq hn
    rcases hq.eq_or_lt with rfl|hq
    · exact hz
    exact hz' q hq hn
termination_by n-j
decreasing_by omega

private def limits (y : Challenge ℓ d) (bias : Nat) : Regs :=
  (40,word y 0)::(42,256*ℓ.grid.1)::(45,elements ℓ .counts)::(46,ptr ℓ .counts)::
  beforeCount y bias

private theorem size (y : Challenge ℓ d) : 512 ≤ elements ℓ .counts ∧ elements ℓ .counts ≤ 560 := by
  have h := y.hc.limit
  change 512 ≤ 2*(256+fused ℓ) ∧ 2*(256+fused ℓ) ≤ 560
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem prepare (hc : Contract ℓ d) (hp : ptr ℓ .counts ≠ 0) (hg : word y 0 < elements ℓ .counts)
    (h : Point y 55 1 0 0 (limits y bias)) :
    Cleared y ∧ Point y 96 1 3 12 (beforeCount y bias) := by
  have hgrid := y.hc.admits.x_pos.1
  have hs : 256 ≤ 256*ℓ.grid.1 := by omega
  have hw := hc.stride hp
  have hsize := size y
  have hsw : 256*ℓ.grid.1 < 2^31 := by omega
  let n := last (word y 0) (256*ℓ.grid.1) (elements ℓ .counts)
  obtain ⟨hn,hb⟩ := bounds hg hs hsize.2 hw
  have hbound : word y n < elements ℓ .counts := by
    change word y 0 + n * (256*ℓ.grid.1) < _ at hb
    simpa only [word,Nat.zero_mul,Nat.add_zero] using hb
  router_alu h 6
  have hdiv (x : Nat) : (AluOp.div 32 false).gives [x,256*ℓ.grid.1]
      (AluOp.apply (.div 32 false) [x,256*ℓ.grid.1]) := by
    simp only [AluOp.gives,div_unspec x hs (by omega),beq_self_eq_true]
  obtain ⟨v,hv,h⟩ := h.alu rfl rfl rfl ⟨_,hdiv _⟩ (by decide) (by decide)
  simp only [List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append,
    AluOp.gives,div_unspec _ hs (by omega),beq_iff_eq] at hv
  have h := h.pin hv
  router_alu h 1
  have h : Point y 63 1 0 0 ((55,n)::limits y bias) :=
    h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  router_alu h 2
  have h := (h.pin (enter hn)).branch (q := 66) (ε := 0) rfl rfl (by decide) (by decide)
    rfl (by decide)
  router_alu h 6
  have h59 : AluOp.apply (.add 64) [ptr ℓ .counts,AluOp.apply (.mulWide 32 true) [word y 0,4]] =
      ptr ℓ .counts+4*word y 0 := by
    rw [mulWide32 true (by omega) (by decide),Nat.mul_comm (word y 0),AluOp.apply,
      Nat.mod_eq_of_lt (fits hp hg)]
  have h60 : AluOp.apply (.mulWide 32 true) [256*ℓ.grid.1,4] = 4*(256*ℓ.grid.1) :=
    (mulWide32 true hsw (by decide)).trans (Nat.mul_comm _ _)
  obtain ⟨hz,res⟩ := scalar hc (j := 0) hp hn hbound (Nat.zero_le _)
    (h.keep ⟨rfl,rfl,rfl,congrArg some h59,congrArg some h60,congrArg some (neg hn),
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  refine ⟨fun _ j hj => hz j (Nat.zero_le _) ?_,res⟩
  rw [last_eq hg hs hw,Nat.le_div_iff_mul_le (by omega)]
  simp only [word,Nat.zero_mul,Nat.add_zero] at hj ⊢
  omega

private theorem length_test (y : Challenge ℓ d) :
    AluOp.apply (.shl 32) [AluOp.apply (.add 32) [fused ℓ,256],1] = elements ℓ .counts := by
  have h := y.hc.limit
  change (((fused ℓ+256)%2^32) <<< 1)%2^32 = 2*(256+fused ℓ)
  rw [Nat.shiftLeft_eq]
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem present (hc : Contract ℓ d) (hp : ptr ℓ .counts ≠ 0)
    (h : Point y 45 1 0 0 ((37,ptr ℓ .counts)::beforeCount y bias)) :
    Cleared y ∧ Point y 96 1 3 12 (beforeCount y bias) := by
  have hw := hc.stride hp
  have hsize := size y
  have hg : word y 0 < 256*ℓ.grid.1 := by
    have hc := y.cta
    have ht := y.threads
    simp only [word,Nat.zero_mul,Nat.add_zero]
    omega
  have h40 : AluOp.apply (.madLo 32) [y.t.1.val,256,y.t.2.val] = word y 0 := by
    rw [AluOp.apply,Nat.mul_comm y.t.1.val]
    simp only [word,Nat.zero_mul,Nat.add_zero] at hg ⊢
    exact Nat.mod_eq_of_lt (by omega)
  have h42 : AluOp.apply (.mulLo 32) [ℓ.grid.1,256] = 256*ℓ.grid.1 := by
    rw [AluOp.apply,Nat.mul_comm ℓ.grid.1,Nat.mod_eq_of_lt (by omega)]
  router_alu h 2
  have h := h.pin h40
  router_alu h 2
  have h := h.pin h42
  have h := h.arg rfl rfl (by decide) (by decide) 124 rfl
    (by decide) (by decide) (by decide) (by decide)
  router_alu h 2
  have h := h.pin (length_test y)
  router_alu h 1
  have h : Point y 53 1 0 0 (limits y bias) :=
    h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  router_alu h 1
  have h47 : AluOp.apply (.setp .ge 32 true) [word y 0,elements ℓ .counts] =
      if word y 0 < elements ℓ .counts then 0 else 1 := by
    rw [setp_s32 (by omega) (by omega)]
    simp only [Cmp.test,decide_eq_true_eq,Int.ofNat_le]
    split_ifs <;> omega
  have h := h.pin h47
  by_cases hb : word y 0 < elements ℓ .counts
  · have h := h.branch (q := 55) (ε := 0) rfl rfl (by decide) (by decide)
      (by simp [hb]) (by decide)
    apply prepare hc hp hb
    exact h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · have h := h.branch (q := 96) (ε := 0) rfl rfl (by decide) (by decide)
      (by simp [hb]) (by decide)
    refine ⟨?_,?_⟩
    · intro _ j hj
      simp only [word,Nat.zero_mul,Nat.add_zero] at hj hb
      omega
    refine finish (j := 0) (δ := 0) (by decide) (by decide) ?_
    exact h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Count

/-- With or without the histogram buffer, execution resumes at PC 96 with
the same live registers and at most two traversals of the six-line back edge. -/
theorem histogram (hc : Contract ℓ d) (h : Point y 42 1 0 0 (beforeCount y bias)) :
    Count.Cleared y ∧ Point y 96 1 3 12 (beforeCount y bias) := by
  have h := h.arg rfl rfl (by decide) (by decide) 8 rfl
    (by decide) (by decide) (by decide) (by decide)
  router_alu h 1
  have h38 : AluOp.apply (.setp .eq 64 false) [ptr ℓ .counts,0] =
      if ptr ℓ .counts = 0 then 1 else 0 := by
    have hptr : ptr ℓ .counts < 2^64 := Nat.mod_lt _ (by decide : 0 < 256^8)
    simp only [AluOp.apply,Cmp.on,Cmp.test,Bool.false_eq_true,↓reduceIte,Nat.mod_eq_of_lt hptr,
      Nat.zero_mod,beq_iff_eq,Int.ofNat_inj]
  have h := h.pin h38
  by_cases hp : ptr ℓ .counts = 0
  · have h := h.branch (q := 96) (ε := 0) rfl rfl (by decide) (by decide)
      (by simp [hp]) (by decide)
    refine ⟨fun hn => (hn hp).elim,?_⟩
    refine Count.finish (j := 0) (δ := 0) (by decide) (by decide) ?_
    exact h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · have h := h.branch (q := 45) (ε := 0) rfl rfl (by decide) (by decide)
      (by simp [hp]) (by decide)
    apply Count.present hc hp
    exact h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

#print axioms histogram

end Lachesis.Router
