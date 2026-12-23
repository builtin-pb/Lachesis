import Proofs.Router.Scores

/-!
# Four expert candidates per lane, PCs 237–288

Each selected group contributes the expert at this lane's offset. The
PTX checks each group before reading shared memory. For a padding group
it keeps the literal negative infinity. The associated index is still
computed, so the index bound includes the 32 candidates of group eight.
-/

namespace Lachesis.Router

open Front

variable {ℓ : KLaunch} {d : KDecoded} {y : Challenge ℓ d}
  {flag g g0 g1 g2 g3 : Nat}

/-- Registers after selecting the four groups. Only the first index
has already been complemented back to the ordinary group number. -/
def gatheredRegs (y : Challenge ℓ d) (flag a b c e : Nat) : Regs :=
  (167,a)::(181,65535-b)::(195,65535-c)::(205,65535-e)::routeRegs y flag

def expertId (y : Challenge ℓ d) (g : Nat) : Nat := 32*g + y.t.2.val%32

def CandidateScore (y : Challenge ℓ d) (g v : Nat) : Prop :=
  if g < 8 then SharedRead y (256 + expertId y g) v else v = 4286578688

theorem expertId_le (y : Challenge ℓ d) (hg : g ≤ 8) : expertId y g ≤ 287 := by
  unfold expertId
  omega

private theorem recover (hg : g ≤ 8) :
    AluOp.apply (.xor 32) [65535-g,65535] = g := by
  rw [Key.xor_index (by omega)]
  omega

private theorem expertId_eq (y : Challenge ℓ d) (hg : g ≤ 8) :
    AluOp.apply (.madLo 32) [32,g,y.t.2.val%32] = expertId y g :=
  Nat.mod_eq_of_lt ((expertId_le y hg).trans_lt (by decide))

private theorem skip_if_padding (hg : g ≤ 8) :
    AluOp.apply (.not 1) [AluOp.apply (.and 1) [1,AluOp.apply (.and 1)
      [1,AluOp.apply (.setp .lt 32 true) [g,8]]]] = if g < 8 then 0 else 1 := by
  rw [setp_s32 (by omega) (by decide)]
  simp only [Cmp.test,decide_eq_true_eq,Int.ofNat_lt]
  split <;> rfl

private theorem readScore {pc x : Nat} {b : Regs} {a : Src Reg}
    (h : Point y pc 15 6 12 b) (hg : g < 8)
    (hc : instruction pc = (none,.ld .weak (.sp .shared) 4 [x] a))
    (ha : operand y b a = some (ofInt 32 ((AluOp.apply (.add 32)
      [2048,AluOp.apply (.shl 32) [expertId y g,2]] : Nat) + (0 : Int)))) (hp : pc < 692) :
    ∃ v, CandidateScore y g v ∧ Point y (pc+1) 15 6 12 ((x,v)::b) := by
  have hn : 256 + expertId y g < 520 := by unfold expertId; omega
  have had := shared_address hn
  change ofInt 32 (↑(AluOp.apply (.add 32) [2048,
    AluOp.apply (.shl 32) [expertId y g,2]]) + 0) = _ at had
  rw [had] at ha
  apply h.loadWith hc ha hp (by omega) (shared_bytes y.decoded y.hc.cluster y.t hn)
  intro i w v _ _ hw _ _ hi hv
  rw [CandidateScore,ite_eq_left hg]
  exact ⟨.shared hn (hw (by decide)),i,w,hi,hv⟩

/-- Candidate IDs and score words consumed by the compare-and-swap network. -/
def candidateRegs (y : Challenge ℓ d) (flag g0 g1 g2 g3 a b c e : Nat) : Regs :=
  (208,expertId y g0)::(213,a)::(219,expertId y g1)::(224,b)::
  (230,expertId y g2)::(235,c)::(241,expertId y g3)::(246,e)::routeRegs y flag

/-- Prove the four copies of the same compare, branch and conditional load. -/
local macro "read_candidate " h:ident y:ident g:ident hg:ident loadPc:num stopPc:num : tactic =>
  `(tactic| (
    router_alu $h 1
    have $h := Point.pin $h (expertId_eq $y $hg)
    router_alu $h 6
    have $h := Point.pin $h (skip_if_padding $hg)
    by_cases realGroup : $g < 8
    · have $h := Point.branch $h (q := $loadPc) (ε := 12) rfl rfl (by decide) (by decide)
        (by simp [realGroup]) (by decide)
      router_alu $h 3
      obtain ⟨v,hv,$h⟩ := readScore $h realGroup rfl rfl (by decide)
      exact ⟨v,hv,Point.keep $h (by repeat' first | exact True.intro | refine And.intro rfl ?_)⟩
    · have $h := Point.branch $h (q := $stopPc) (ε := 12) rfl rfl (by decide) (by decide)
        (by simp [realGroup]) (by decide)
      exact ⟨4286578688,by simp [CandidateScore,realGroup],
        Point.keep $h (by repeat' first | exact True.intro | refine And.intro rfl ?_)⟩))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem gather (h : Point y 237 15 6 12 (gatheredRegs y flag g0 g1 g2 g3))
    (h0 : g0 ≤ 8) (h1 : g1 ≤ 8) (h2 : g2 ≤ 8) (h3 : g3 ≤ 8) :
    ∃ a b c e, CandidateScore y g0 a ∧ CandidateScore y g1 b ∧
      CandidateScore y g2 c ∧ CandidateScore y g3 e ∧
      Point y 289 15 6 12 (candidateRegs y flag g0 g1 g2 g3 a b c e) := by
  have h := h.arg2 rfl rfl (by decide) (by decide) 192 rfl (by decide) (by decide)
  rw [y.hc.perGroup,show 192+4 = 196 from rfl,y.hc.shortlist] at h
  let base := (206,32)::(207,4)::gatheredRegs y flag g0 g1 g2 g3
  obtain ⟨a,ha,h⟩ : ∃ a, CandidateScore y g0 a ∧
      Point y 250 15 6 12 ((208,expertId y g0)::(213,a)::base) := by
    read_candidate h y g0 h0 246 250
  router_alu h 1
  have h := h.pin (recover h1)
  let first := (208,expertId y g0)::(213,a)::base
  obtain ⟨b,hb,h⟩ : ∃ b, CandidateScore y g1 b ∧
      Point y 263 15 6 12 ((219,expertId y g1)::(224,b)::first) := by
    read_candidate h y g1 h1 259 263
  router_alu h 1
  have h := h.pin (recover h2)
  let second := (219,expertId y g1)::(224,b)::first
  obtain ⟨c,hc,h⟩ : ∃ c, CandidateScore y g2 c ∧
      Point y 276 15 6 12 ((230,expertId y g2)::(235,c)::second) := by
    read_candidate h y g2 h2 272 276
  router_alu h 1
  have h := h.pin (recover h3)
  obtain ⟨e,he,h⟩ : ∃ e, CandidateScore y g3 e ∧
      Point y 289 15 6 12 (candidateRegs y flag g0 g1 g2 g3 a b c e) := by
    read_candidate h y g3 h3 285 289
  exact ⟨a,b,c,e,ha,hb,hc,he,h⟩

#print axioms gather

end Lachesis.Router
